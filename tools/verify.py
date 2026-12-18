"""Offline integrity checks for the public edition. Run with Python 3.10+."""
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
READER = ROOT / 'reader'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def main():
    files = {}
    for line in (ROOT / 'SHA256SUMS').read_text(encoding='utf8').splitlines():
        expected, name = line.split('  ', 1)
        file = (ROOT / name).resolve()
        check(file.is_relative_to(ROOT) and file.is_file(), f'Missing file {name}')
        check(file not in files, f'Duplicate entry {name}')
        check(digest(file) == expected, f'Checksum mismatch {name}')
        files[file] = expected

    data = json.loads((READER / 'volume.json').read_text(encoding='utf8'))
    check(digest(READER / 'Affine-classification-2026-12-18.pdf') == data['volume_sha256'],
          'Collected edition differs from the volume report')
    entries = [row.split('|') for row in (ROOT / 'tools/catalog.psv').read_text(
        encoding='utf8').splitlines() if row and not row.startswith(('[', '#'))]
    check(entries == [[r['code'], r['name'], r['topic']] for r in data['catalog'][1:]],
          'Paper index differs from the volume report')
    check(len(entries) == len({r[0] for r in entries}) == 42, 'Unexpected paper count')
    page = 1
    for item in data['catalog']:
        code = item['code']
        folder = READER if code == 'I' else ROOT / 'papers' / code[0]
        for ext in ['tex', 'pdf']:
            file = folder / (item['name'] + '.' + ext)
            check(files.get(file) == item[ext + '_sha256'], f'Edition mismatch {file}')
        check(item['start'] == page and item['end'] == page + item['pages'] - 1,
              f'Page range mismatch {code}')
        page += item['pages']
    check(page - 1 == data['pages'] == len(data['page_rgb_sha256']), 'Volume page count')
    links = 0
    for doc in files:
        if doc.suffix != '.md':
            continue
        for raw in re.findall(r'\]\(([^)]+)\)', doc.read_text(encoding='utf8')):
            ref = urlsplit(raw)
            if ref.scheme in ('http', 'https'):
                continue
            f = (doc.parent / unquote(ref.path)).resolve()
            check(f in files, f'Broken local link {doc.name} -> {raw}')
            if ref.fragment.startswith('L'):
                span = re.fullmatch(r'L(\d+)-L(\d+)', ref.fragment)
                check(span and 1 <= int(span[1]) <= int(span[2]) <= len(
                    f.read_text(encoding='utf-8-sig').splitlines()), f'Invalid span {raw}')
            links += 1
    print(f"{len(files)} files verified, {len(entries)} papers, {page - 1} pages, {links} local links")


if __name__ == '__main__':
    main()
