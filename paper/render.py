"""Build the paper. Run with Python 3.11+, Pandoc 3 and a full TeX Live."""
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import json, re, subprocess
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parent
meta = json.loads((root.parent / "metadata/results.json").read_text())
title = meta["title"]
source = (root / "paper.md").read_text().strip()
assert source.startswith("# " + title)
source = source.replace("**Joshua Nunley** · Research preprint · 19 December 2026 · v0.2.0\n", "", 1)
def tex(text):
    return subprocess.check_output(
        ["pandoc", "-f", "markdown+tex_math_dollars-smart-implicit_figures",
         "-t", "latex", "--shift-heading-level-by=-1", "--wrap=none"], input=text, text=True).strip()

def typeset(md):
    blocks = []
    for para in md.strip().split("\n\n"):
        if para.startswith("## ") and not para.startswith("## 1. "):
            blocks.append(r"\clearpage" + "\n" + tex(para))
        elif para == r"\clearpage":
            blocks.append(para)
        elif para.startswith("| "):
            rows = [row.strip().strip('|').split(" | ") for row in para.splitlines()]
            n = len(rows[0])
            assert all(len(row)==n for row in rows if row is not rows[1])
            spec = 'l' + 'c'*(n-2) + r'>{\raggedright\arraybackslash}X'
            blocks.append(r"\begin{center}\small\begin{tabularx}{\linewidth}{@{}"+spec+r"@{}}\toprule")
            for i,row in enumerate(rows):
                if i == 1:
                    blocks.append(r"\midrule")
                    continue
                cells = [tex(cell.strip()) for cell in row]
                if i == 0:
                    cells = [r"\textbf{"+cell+"}" for cell in cells]
                blocks.append(" & ".join(cells)+r" \\")
            blocks.append(r"\bottomrule\end{tabularx}\end{center}")
        elif para.startswith("**Figure 1.**"):
            blocks.append(r"""\begin{center}
\begin{tikzpicture}[x=32cm,y=6.15cm]
\foreach \x in {0,.05,.10,.15,.20,.25,.30}{
  \draw[ink!13] (\x,.50)--(\x,1);
  \node[below,font=\scriptsize\sffamily,text=ink] at (\x,.50){\pgfmathprintnumber[fixed,precision=2]{\x}};
}
\foreach \y in {.5,.6,.7,.8,.9,1}{
  \draw[ink!15] (0,\y)--(.30,\y);
  \node[left,font=\scriptsize\sffamily,text=ink] at (0,\y){\pgfmathprintnumber[fixed,precision=1]{\y}};
}
\draw[ink!60] (0,1)--(0,.5)--(.30,.5);
\draw[densely dashed,line width=.95pt,color=ink!80] plot[domain=0:.295,samples=80]
  ({\x*\x},{min(1,(1/sqrt(2)+\x)^2)}) --(.3,1);
\draw[line width=1.55pt,color=accent] plot[domain=0:.5,samples=100]
  ({\x*\x},{.5+\x*sqrt(2*(1-2*\x*\x))}) --(.30,1);
\draw[accent!80,dotted] (.05,.50)--(.05,.8)--(0,.8);
\fill[accent] (.05,.8) circle[radius=2.6pt];
\node[anchor=west,text=accent,font=\small\sffamily] at (.057,.762) {$(0.05,0.8)$};
\node[anchor=west,text=ink,font=\scriptsize\sffamily] at (.141,.62) {squared length cap $\delta$};
\node[anchor=east,text=ink,font=\scriptsize\sffamily] at (.3,1.053) {selector cost};
\end{tikzpicture}
\end{center}""")
            blocks.append(r"\begingroup\small "+tex(para)+r"\par\endgroup")
        elif para.startswith("**Figure 2.**"):
            blocks.append(r"""\begin{center}
\begin{tikzpicture}[x=1cm,y=.75cm,
 dot/.style={circle,draw=ink!65,fill=white,minimum size=5.2mm,inner sep=0pt},
 label/.style={text=accent,font=\scriptsize\sffamily}]
\draw[fill=accent!5,draw=accent!30,rounded corners=4pt] (-4,-1.56) rectangle (-.36,-.42);
\draw[fill=accent!5,draw=accent!30,rounded corners=4pt] (.36,-1.56) rectangle (4,-.42);
\foreach \x in {-3,-1.36,1.36,3}{
   \draw[ink!70,thick] (0,.4)--(\x,-1);
   \node[dot] at (\x,-1) {};
}
\node[dot,fill=ink,text=white,font=\small] at (0,.4) {$v$};
\node[label,anchor=south] at (-2.65,-.42) {item 1};
\node[label,anchor=south] at (2.65,-.42) {item 2};
\node[anchor=west,font=\small] at (.38,.4) {$z_v$};
\node[font=\small] at (-2.18,-1.98) {$z_v\,s_{j(1)}/\sqrt 2$};
\node[font=\small] at (2.18,-1.98) {$z_v\,s_{j(2)}/\sqrt 2$};
\end{tikzpicture}
\end{center}""")
            blocks.append(r"\begingroup\small "+tex(para)+r"\par\endgroup")
        elif para.startswith("**AI disclosure.**"):
            blocks.append(r"\begin{disclosure}"+tex(para)+r"\end{disclosure}")
        elif para.startswith("**Abstract.**"):
            blocks.append(r"\begin{abstracttext}"+tex(para)+r"\end{abstracttext}")
        else:
            blocks.append(tex(para))
    return "\n\n".join(blocks)
preamble = r"""\documentclass[12pt,letterpaper]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage[margin=1.08in,top=1.06in,bottom=1.09in]{geometry}
\usepackage{amsmath,amssymb,mathpazo,booktabs,array,tabularx,tikz}
\usepackage[scaled=0.92]{helvet}
\usepackage{microtype,xcolor,titlesec,enumitem,hyperref}
\definecolor{ink}{HTML}{172C41}
\definecolor{accent}{HTML}{05665F}
\hypersetup{colorlinks=true,urlcolor=accent,linkcolor=ink,pdfauthor={Joshua Nunley},pdftitle={Sharp spectral selection from finite lists}}
\titleformat{\section}{\color{ink}\sffamily\bfseries\Large}{}{0pt}{}
\titleformat{\subsection}{\color{accent}\sffamily\bfseries\large}{}{0pt}{}
\titlespacing*{\section}{0pt}{14pt plus 2pt}{4pt}
\titlespacing*{\subsection}{0pt}{8pt plus 2pt}{3pt}
\setlist{leftmargin=1.6em,topsep=2pt,itemsep=1pt}
\setlength{\parskip}{5pt plus 1pt minus 1pt}
\setlength{\parindent}{0pt}
\setlength{\emergencystretch}{2.5em}
\renewcommand{\arraystretch}{1.15}
\newcommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{1pt}}
\newenvironment{disclosure}{\par\begingroup\color{accent}\footnotesize\sffamily}{\par\endgroup}
\newenvironment{abstracttext}{\par\begingroup\color{ink}\normalsize}{\par\endgroup}
\setcounter{secnumdepth}{0}
\pagestyle{plain}\raggedbottom
\linespread{1.04}\selectfont
\setlength{\footskip}{38pt}
\widowpenalty=9400\clubpenalty=9400
\begin{document}
{\raggedright\sffamily\bfseries\fontsize{24}{27}\selectfont\color{ink} TITLEHERE\par}
\vspace{3pt}
{\large Joshua Nunley}\quad{\small\color{accent}\sffamily 19 December 2026\quad / \quad v0.2.0}
\par\vspace{4pt}\hrule height .55pt\vspace{4pt}
"""
with TemporaryDirectory() as out:
    folder = Path(out)
    script = preamble.replace("Joshua Nunley",meta["author"]).replace("TITLEHERE",tex(title)) + typeset(source.split("\n",1)[1]) + "\n\\end{document}\n"
    (folder / "paper.tex").write_text(script)
    (root / "paper.tex").write_text(script)
    for _ in range(2):
        proc = subprocess.run(["pdflatex","-halt-on-error","-interaction=nonstopmode","paper.tex"],
                              cwd=out,text=True,stdout=subprocess.PIPE)
        if proc.returncode:
            print(proc.stdout[-1500:])
            raise SystemExit(proc.returncode)
    for msg in re.findall(r"Overfull[^\n]*\n[^\n]*", proc.stdout):
        print(msg)
    orig = PdfReader(folder / "paper.pdf")
    result = PdfWriter(clone_from=orig)
    result.add_metadata({"/Title": title, "/Author":meta["author"],
                         "/Subject":meta["summary"], "/Keywords":", ".join(meta["keywords"])})
    for page_num, page in enumerate(result.pages,1):
        w,h = float(page.mediabox.width), float(page.mediabox.height)
        stream = BytesIO()
        c = Canvas(stream, pagesize=(w,h), invariant=1)
        c.setFillColor(HexColor("#05665F"))
        c.rect(78,h-50,16,3,fill=1,stroke=0)
        c.setFont("Helvetica-Bold",8.1)
        c.drawString(102,h-51,meta["field"].upper())
        c.setFillColor(HexColor("#364D62"))
        c.setFont("Helvetica",8.1)
        c.drawRightString(w-78,h-51,"RESEARCH PREPRINT     /     AI DISCLOSURE ON PAGE 1")
        c.setStrokeColor(HexColor("#C4D1D5"))
        c.setLineWidth(.5)
        c.line(78,59,w-78,59)
        c.drawString(78,43,meta["short_title"])
        c.drawRightString(w-78,43,"VERSION 0.2.0")
        c.save()
        page.merge_page(PdfReader(stream).pages[0])
    result.write(root / "paper.pdf")
    print(title, len(result.pages), "pages")
    assert "AI disclosure" in PdfReader(root / "paper.pdf").pages[0].extract_text()
