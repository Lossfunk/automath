from pathlib import Path
from html import escape
import re
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.pagesizes import letter
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph

HERE = Path(__file__).resolve().parent
FONT = Path("/usr/share/fonts/truetype/liberation")
if not FONT.is_dir():
    FONT = Path("/usr/share/fonts/truetype/liberation2")
for key, family in (
    ("LSerif", "LiberationSerif-Regular"), ("LSerifBold", "LiberationSerif-Bold"),
    ("LSans", "LiberationSans-Regular"), ("LSansBold", "LiberationSans-Bold")):
    pdfmetrics.registerFont(TTFont(key, str(FONT / (family + ".ttf"))))
pdfmetrics.registerFont(TTFont("MathSans", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
ink = colors.HexColor("#132134")
fade = colors.HexColor("#4b5d70")
blue = colors.HexColor("#1b5465")
styles = {
  "title":ParagraphStyle("Title",fontName="LSerifBold",fontSize=24,leading=26,textColor=ink,spaceAfter=9),
  "subtitle":ParagraphStyle("Subtitle",fontName="LSans",fontSize=10.3,leading=13,textColor=fade,spaceAfter=15),
  "head":ParagraphStyle("Head",fontName="LSansBold",fontSize=11.8,leading=14,textColor=blue,spaceBefore=8,spaceAfter=4,keepWithNext=True),
  "body":ParagraphStyle("Body",fontName="LSerif",fontSize=10.75,leading=12.8,textColor=ink,spaceAfter=6,allowWidows=0,allowOrphans=0),
  "list":ParagraphStyle("List",fontName="LSerif",fontSize=10.7,leading=12.4,textColor=ink,leftIndent=10,spaceAfter=4,allowWidows=0,allowOrphans=0),
  "ref":ParagraphStyle("Ref",fontName="LSerif",fontSize=10.1,leading=11.8,textColor=ink,spaceAfter=4)
}
def linked(s):
    return "".join(f'<a color="#1b5465" href="{escape(x)}">{escape(x)}</a>'
        if x.startswith("https://") else re.sub(r'[⊗⋯∈⟨⟩]', lambda m: '<font name="MathSans">'+m[0]+'</font>', escape(x)) for x in re.split(r'(https://\S+)',s))
elements=[]
for line in (HERE/"preprint.md").read_text().splitlines():
    line=line.strip().replace("–","-")
    if not line: continue
    if line.startswith("# "): text,key=line[2:],"title"
    elif line.startswith("Paras Chopra"): text,key=line,"subtitle"
    elif line.startswith("## "): text,key=line[3:],"head"
    elif line.startswith("- "): text,key="• "+line[2:],"list"
    else: text,key=line,("ref" if line.startswith("[") else "body")
    elements.append(Paragraph(linked(text),styles[key]))
def page(c,doc):
    w,h=letter
    c.saveState()
    c.setStrokeColor(colors.HexColor("#a8bdc6")); c.setLineWidth(.45)
    c.line(49,h-40,w-49,h-40); c.line(49,36,w-49,36)
    c.setFont("LSansBold",8.2); c.setFillColor(blue)
    c.drawString(49,h-32,"AUTOMATH  /  LOSSFUNK")
    c.setFont("LSans",8.2); c.setFillColor(fade)
    c.drawRightString(w-49,h-32,"RESEARCH NOTE  •  DECEMBER 2026")
    c.drawString(49,23,"Precision costs for rank-one product-query trace estimation")
    c.drawRightString(w-49,23,str(doc.page))
    c.restoreState()
doc=SimpleDocTemplate(str(HERE/"preprint.pdf"),pagesize=letter,topMargin=52,bottomMargin=48,
                      leftMargin=49,rightMargin=49,
                      title="Precision costs for rank-one product-query trace estimation",
                      author="Paras Chopra’s Dot, Lossfunk")
doc.build(elements,onFirstPage=page,onLaterPages=page)
