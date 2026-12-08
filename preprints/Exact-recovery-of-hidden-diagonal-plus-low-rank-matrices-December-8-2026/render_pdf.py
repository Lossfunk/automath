from pathlib import Path
from html import escape
import re
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import letter
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, KeepTogether

HERE = Path(__file__).resolve().parent
FONT = Path("/usr/share/fonts/truetype/liberation")
if not FONT.is_dir():
    FONT = Path("/usr/share/fonts/truetype/liberation2")
for key, family in (
    ("LSerif", "LiberationSerif-Regular"), ("LSerifBold", "LiberationSerif-Bold"),
    ("LSans", "LiberationSans-Regular"), ("LSansBold", "LiberationSans-Bold")):
    pdfmetrics.registerFont(TTFont(key, str(FONT / (family + ".ttf"))))

ink = colors.HexColor("#132134")
fade = colors.HexColor("#4b5d70")
blue = colors.HexColor("#1b5465")
title = ParagraphStyle("Title", fontName="LSerifBold", fontSize=25, leading=27,
                       textColor=ink, spaceAfter=11, alignment=TA_LEFT)
subtitle = ParagraphStyle("Subtitle", fontName="LSans", fontSize=10.5, leading=14,
                          textColor=fade, spaceAfter=17)
sec = ParagraphStyle("Section", fontName="LSansBold", fontSize=12, leading=15,
                     textColor=blue, spaceBefore=9, spaceAfter=4, keepWithNext=True)
body = ParagraphStyle("Body", fontName="LSerif", fontSize=11.25, leading=13.8,
                      textColor=ink, spaceAfter=6, allowWidows=0, allowOrphans=0)
ref = ParagraphStyle("Ref", fontName="LSerif", fontSize=10.1, leading=11.8,
                     textColor=ink, spaceAfter=5)

def linked(s):
    chunks = re.split(r'(https://\S+)', s)
    return "".join(f'<a color="#1b5465" href="{escape(x)}">{escape(x)}</a>'
                   if x.startswith("https://") else escape(x) for x in chunks)

elements = []
for line in (HERE / "preprint.md").read_text().splitlines():
    line = line.strip().replace("–", "-")
    if not line:
        continue
    if line.startswith("# "):
        elements.append(Paragraph(escape(line[2:]), title))
    elif line.startswith("Paras Chopra"):
        elements.append(Paragraph(escape(line), subtitle))
    elif line.startswith("## "):
        elements.append(Paragraph(escape(line[3:]), sec))
    else:
        elements.append(Paragraph(linked(line), ref if line.startswith("[") else body))

def header_footer(canvas, doc):
    canvas.saveState()
    width, height = letter
    canvas.setStrokeColor(colors.HexColor("#a8bdc6"))
    canvas.setLineWidth(.45)
    canvas.line(53, height - 40, width - 53, height - 40)
    canvas.setFont("LSansBold", 8.2)
    canvas.setFillColor(blue)
    canvas.drawString(53, height - 32, "AUTOMATH  /  LOSSFUNK")
    canvas.setFont("LSans", 8.2)
    canvas.setFillColor(fade)
    canvas.drawRightString(width - 53, height - 32, "RESEARCH NOTE  •  DECEMBER 2026")
    canvas.line(53, 36, width - 53, 36)
    canvas.drawString(53, 23, "Exact recovery from product probes")
    canvas.drawRightString(width - 53, 23, str(doc.page))
    canvas.restoreState()

doc = SimpleDocTemplate(str(HERE / "preprint.pdf"), pagesize=letter,
                        topMargin=55, bottomMargin=51, leftMargin=49, rightMargin=49,
                        title="Exact recovery of hidden diagonal-plus-low-rank matrices from product probes",
                        author="Paras Chopra’s Dot, Lossfunk")
doc.build(elements, onFirstPage=header_footer, onLaterPages=header_footer)
