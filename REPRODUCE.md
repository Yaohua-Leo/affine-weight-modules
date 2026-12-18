# 复现与核对 · Reproduction

所有示例命令均从仓库根目录开始。Windows 下可用 PowerShell，macOS 和 Linux 可按环境将 python 换成 python3。

## 核对文件与有限例子

~~~sh
python -B -X utf8 tools/verify.py
python -B -X utf8 tools/examples.py
~~~

这两条命令只用 Python 标准库。第一条核对散列、目录、卷内数据与本地文档链接。第二条计算有限例子，涉及交换子、置换、配对、折叠与环路括号。有限例子不能证明一般定理。

## 单篇编译

论文的参考文献内嵌在各自的 TeX 中。使用 TeX Live 2025、XeLaTeX 与 latexmk。例如在根目录执行

~~~sh
latexmk -xelatex -latexoption=-no-shell-escape -halt-on-error -interaction=nonstopmode -outdir=build papers/A/Periodic-supports.tex
~~~

中文导读和中文讲义用 ctex 与 Fandol。205 页基础笔记使用 Windows 中文字体。编译多文件讲义时须先进入对应子目录，再编译主文件。

~~~sh
cd notes/lectures
latexmk -xelatex -latexoption=-no-shell-escape -halt-on-error -outdir=build main.tex
~~~

## 合订本

Python 3.14 和 PyMuPDF 1.27.2.2 是本版使用的环境。在虚拟环境中安装该依赖后，可以分别检查合订本、打印目录和另存一份新合订本。

~~~sh
python -m pip install PyMuPDF==1.27.2.2
python -B -X utf8 tools/volume.py --check
python -B -X utf8 tools/volume.py --index
python -B -X utf8 tools/volume.py --out reader-copy.pdf
~~~

脚本读取现有 PDF 和 TeX，按 [catalog.psv](tools/catalog.psv) 的顺序合订。它将各篇独立的同名目标转换成全卷实际页码，检查书签、链接、页签、边界、嵌入字体，并用 144 dpi 将合订页与独立 PDF 比对。参考结果见 [volume.json](reader/volume.json)。不同的引擎、字体、元数据及库版本可能导致字节差异。

The basic check uses the Python standard library. The optional volume check needs PyMuPDF. It compares the collected edition with the standalone PDFs and validates navigation. To rebuild a paper from source, use XeLaTeX as above. See the [Lean build instructions](lean/README.md) for the two separate Lean projects.

## 验证的范围

本版 40 篇专题稿均有独立上下文的模型审读，并核对稿件版本和所用来源。前期论文及教学材料另列。读者可通过[证明索引](papers/PROOFS.md)和各篇书目核对论证。这里提供的脚本验证文件、排版或指定计算。它们无法判定论文的数学正确性或文献优先权。
