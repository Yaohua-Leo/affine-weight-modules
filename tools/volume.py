"""Assemble and check the reader's edition. Requires PyMuPDF 1.27.2.2.
No network, private reports, substitution of source PDFs, or external PDF tools.
By default builds a fresh, linked volume. Pass --check to inspect an existing one.
"""
from pathlib import Path
from collections import Counter
import argparse, hashlib, json, re, unicodedata
import fitz

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / 'reader'
def pdf_path(code,name):
    folder = OUT if code == 'I' else ROOT / 'papers' / code[0]
    return folder / (name + '.pdf')
EDITION = 'Affine-classification-2026-12-18'
GUIDE = 'Reading-guide-zh'
TITLE = '仿射单权模的支撑、同构与增长'
def require(truth, info):
    if not truth:
        raise ValueError(info)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return path.read_text(encoding='utf-8-sig')

def catalog():
    groups, papers = {}, {}
    for line in read(HERE / 'catalog.psv').splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        if line.startswith('['):
            g, title = line[1:].split('] ',1)
            groups[g]=title
        else:
            code, name, topic=line.split('|')
            require(code[0]==g and code not in papers and re.fullmatch('[A-Z][0-9]{2}',code),line)
            papers[code]=(name,topic)
    return groups,papers

def normalize(s):
    s=unicodedata.normalize('NFKD',s).lower().replace('slie','sl')
    s=re.sub(r'\\(?:mathfrak|mathbb|mathrm|text|emph)\b','',s)
    return re.sub('[^a-z0-9]','',s)

def bibitems(tex,titles):
    """Resolve internal articles by title. BibTeX keys are local to each paper."""
    pattern=r'\\bibitem(?:\[([^\]]*)\])?\{([^}]+)\}(.+?)(?=\\bibitem|\\end\{thebibliography\})'
    for label,key,body in re.findall(pattern,tex,flags=re.S):
        if not re.search('manuscript',body,re.I):
            continue
        b=normalize(body)
        matches=[k for k,v in titles.items() if b.startswith(normalize(v)[:32])]
        require(len(matches)==1,('unmatched internal reference',key,body,matches))
        yield label or key,key,matches[0]

def named_target(src,entry,off):
    # XeTeX stores destination points in native (bottom-up) PDF coordinates.
    n=entry['page']
    require(0<=n<len(src),('destination',entry))
    xy=fitz.Point(entry['to'])*src[n].transformation_matrix
    require(0<=xy.x<=src[n].rect.width and 0<=xy.y<=src[n].rect.height,('point',xy))
    return n+off,xy

def article_links(src,tex,titles):
    names=src.resolve_names()
    for label,key,code in bibitems(tex,titles):
        target=names['cite.'+key]
        n,xy=named_target(src,target,0)
        words=[w for w in src[n].get_text('words') if 0<w[1]-xy.y<14]
        require(words and words[0][4]=='['+label+']',('bibliography',n,key,words[:2]))
        # The full first line of the entry, including the printed label, is active.
        rect=fitz.Rect(words[0][:4])
        for w in words[1:]:
            if abs(w[1]-words[0][1])<3:
                rect.include_rect(fitz.Rect(w[:4]))
        yield n,rect,code,key

def positions(papers):
    result,off={},0
    for key,(file,topic) in papers.items():
        p=pdf_path(key,file)
        with fitz.open(p) as doc:
            # A few metadata entries shorten the title printed on page 1.
            title={'E05':'Restricted horizontal weight modules without the derivation',
                   'E04':'Full-support restricted simple weight modules for affine sl2 at every level',
                   'F02':'Simple weight modules for two factors of type A2 at fixed support and primitive ideal'
                   }.get(key,(doc.metadata.get('title') or '').strip())
            require(title,('metadata',file))
            result[key]=dict(code=key,name=file,title=title,topic=topic,start=1+off,
                end=off+len(doc),pages=len(doc),pdf_sha256=digest(p),tex_sha256=digest(p.with_suffix('.tex')))
            off+=len(doc)
    return result

def nav(items,groups,with_guide):
    """Expected links and outline in document page order."""
    toc, links, relations = [],[],[]
    anchor=fitz.Point(0,0)
    titles={k:v['title'] for k,v in items.items() if k!='I'}
    dest={k:v['start']-1 for k,v in items.items()}
    counts=Counter()
    def link(pg,r,kind,target,xy=anchor):
        if kind=='uri':
            data=dict(kind=fitz.LINK_URI,uri=target)
        else:
            data=dict(kind=fitz.LINK_GOTO,page=target,to=xy,zoom=0)
        data['from']=fitz.Rect(r)
        links.append((pg,data))
        counts[kind]+=1
    def mark(level,title,page,xy=anchor):
        toc.append([level,title,page+1,dict(kind=fitz.LINK_GOTO,page=page,to=xy,zoom=0)])
    active=''
    guide_refs=set()
    for code,row in items.items():
        page0=dest[code]
        if code=='I':
            mark(1,'导读　'+TITLE,page0)
            lvl=1
        else:
            if active!=code[0]:
                active=code[0]
                mark(1,active+'　'+groups[active],page0)
            mark(2,code+'　'+row['topic'],page0)
            lvl=2
        srcpath=pdf_path(code,row['name'])
        internal=[]
        with fitz.open(srcpath) as src:
            for rank,title,pg,detail in src.get_toc(False):
                require(detail['kind']==fitz.LINK_NAMED,('bookmark',code,title,detail))
                n,xy=named_target(src,detail,page0)
                require(n-page0+1==pg,('bookmark-page',code,title,pg))
                mark(lvl+rank,title,n,xy)
            for p in src:
                require(not p.rotation and not (p.rect.tl.x or p.rect.tl.y),('rotated',code,p.number))
                cur=page0+p.number
                for a in p.get_links():
                    if a['kind']==fitz.LINK_URI:
                        link(cur,a['from'],'uri',a['uri'])
                    else:
                        require(a['kind']==fitz.LINK_NAMED,('link',code,a))
                        n,xy=named_target(src,a,page0)
                        link(cur,a['from'],'internal',n,xy)
                if code=='I':
                    for k in titles:
                        for box in p.search_for(k):
                            link(cur,box,'guide',dest[k])
                            guide_refs.add(k)
            if code!='I':
                for n,rect,k,key in article_links(src,read(srcpath.with_suffix('.tex')),titles):
                    require(k!=code,('self reference',k,key))
                    link(page0+n,rect,'companion',dest[k])
                    internal.append(dict(bibkey=key,target=k,from_page=page0+n+1))
        row['internal_bibliography']=internal
    if with_guide:
        require(guide_refs==set(titles),('missing index',set(titles)-guide_refs))
    return toc,links,dict(counts)

def build(items,path,toc,links):
    with fitz.open() as doc:
        for code,row in items.items():
            with fitz.open(pdf_path(code,row['name'])) as src:
                doc.insert_pdf(src,links=False,annots=False,widgets=False)
        doc.set_metadata(dict(title=TITLE,subject='复数域上的普通仿射 Kac–Moody 代数与相关流代数',creator='XeLaTeX and PyMuPDF'))
        doc.set_page_labels([dict(startpage=row['start']-1,prefix=('Guide' if k=='I' else k)+'-',style='D',firstpagenum=1) for k,row in items.items()])
        doc.set_toc(toc,collapse=1)
        doc.xref_set_key(doc.pdf_catalog(),'PageMode','/UseOutlines')
        for page,data in sorted(links,key=lambda x:x[0]):
            doc[page].insert_link(data)
        doc.save(path,garbage=3,deflate=True,no_new_id=True)

def check_volume(path,items,toc,links,check_pixels):
    expected={}
    for pg,l in links:
        expected.setdefault(pg,[]).append(l)
    def match(a,b):
        if a['kind']!=b['kind']:
            return False
        if a['kind']==fitz.LINK_URI:
            return a['uri']==b['uri']
        return a['page']==b['page'] and abs(a['to']-b['to'])<0.15
    pages=sum(v['pages'] for v in items.values())
    hashes=[]
    with fitz.open(path) as doc:
        require(len(doc)==pages and doc.metadata['title']==TITLE,'page count / title')
        require(not doc.is_repaired and not doc.needs_pass,'PDF container')
        actual=doc.get_toc(False)
        require(len(actual)==len(toc),'outline size')
        for obs,ref in zip(actual,toc):
            require(obs[:3]==ref[:3] and match(obs[3],ref[3]),('outline mismatch',obs,ref))
        for k,row in items.items():
            with fitz.open(pdf_path(k,row['name'])) as src:
                for q in src:
                    i=row['start']-1+q.number
                    p=doc[i]
                    require(q.rect==p.rect and p.get_label()==('Guide' if k=='I' else k)+'-'+str(q.number+1),('page label',k,i,p.get_label()))
                    require(all(8<w[0]<w[2]<p.rect.width-8 and 8<w[1]<w[3]<p.rect.height-8 for w in p.get_text('words')),('margins',k,i))
                    if check_pixels:
                        z=p.get_pixmap(dpi=144,alpha=False).samples
                        require(z==q.get_pixmap(dpi=144,alpha=False).samples,('render',k,i))
                        hashes.append(hashlib.sha256(z).hexdigest())
                    wanted=expected.get(i,[])
                    actual=p.get_links()
                    require(len(wanted)==len(actual),('link count',k,i,len(wanted),len(actual)))
                    for a,b in zip(actual,wanted):
                        require(max(abs(v-w) for v,w in zip(a['from'],b['from']))<0.15 and match(a,b),('link mismatch',k,i,a,b))
        fonts={f[0] for page in doc for f in page.get_fonts()}
        require(all(doc.extract_font(x)[3] for x in fonts),'embedded fonts')
    return dict(pages=pages,bookmarks=len(toc),annotations=len(links),embedded_fonts=len(fonts),
                visual_dpi=144 if check_pixels else None,page_rgb_sha256=hashes,
                checked='Original pages, page labels, margins, font files, link rectangles, exact targets and outline')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,default=OUT/(EDITION+'.pdf'))
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--index',action='store_true')
    parser.add_argument('--draft',action='store_true',help='For layout tests only. Omit missing chapters and raster comparison.')
    parser.add_argument('--report',type=Path)
    args=parser.parse_args()
    groups,papers=catalog()
    papers={'I':(GUIDE,'中文导读与篇目索引'),**papers}
    if args.draft:
        papers={k:v for k,v in papers.items() if pdf_path(k,v[0]).exists()}
        require(args.out.resolve()!=(OUT/(EDITION+'.pdf')).resolve() or args.index,'use an explicit scratch path for drafts')
    items=positions(papers)
    if args.index:
        for k,r in items.items():
            print(k,r['start'],r['end'],r['pages'],r['topic'])
        return
    toc,links,counts=nav(items,groups,'I' in papers)
    if not args.check:
        require(not args.out.exists(),('refusing to replace',args.out))
        build(items,args.out,toc,links)
    result=check_volume(args.out,items,toc,links,not args.draft)
    result.update(link_counts=counts,volume_sha256=digest(args.out),engine=fitz.VersionBind,draft=args.draft)
    print(json.dumps({k:v for k,v in result.items() if k!='page_rgb_sha256'},ensure_ascii=False))
    result['catalog']=list(items.values())
    if args.report:
        require(not args.report.exists(),('refusing to replace',args.report))
        args.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8',newline='\n')

if __name__=='__main__':
    main()
