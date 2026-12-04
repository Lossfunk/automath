from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.units import inch
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph, SimpleDocTemplate, Spacer, Table, TableStyle

fonts="/usr/share/fonts/truetype/dejavu/"
pdfmetrics.registerFont(TTFont("DejaVu",fonts+"DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DejaVuBold",fonts+"DejaVuSans-Bold.ttf"))
pdfmetrics.registerFontFamily("DejaVu",normal="DejaVu",bold="DejaVuBold")
teal=colors.HexColor("#126A64")
ink=colors.HexColor("#142933")
muted=colors.HexColor("#476371")
paper=colors.HexColor("#EDF5F4")
S={
 "kicker":ParagraphStyle("k",fontName="DejaVuBold",fontSize=8.4,leading=11,textColor=teal,spaceAfter=9),
 "title":ParagraphStyle("t",fontName="DejaVuBold",fontSize=25,leading=29,textColor=ink,spaceAfter=9),
 "by":ParagraphStyle("a",fontName="DejaVu",fontSize=9.4,leading=13,textColor=muted,spaceAfter=18),
 "lead":ParagraphStyle("l",fontName="DejaVu",fontSize=10.5,leading=16,textColor=ink,spaceAfter=8),
 "h":ParagraphStyle("h",fontName="DejaVuBold",fontSize=11,leading=15,textColor=teal,spaceBefore=8,spaceAfter=4),
 "p":ParagraphStyle("p",fontName="DejaVu",fontSize=9.25,leading=14,textColor=ink,spaceAfter=7),
 "cell":ParagraphStyle("c",fontName="DejaVu",fontSize=8.5,leading=11.5,textColor=ink),
 "foot":ParagraphStyle("f",fontName="DejaVu",fontSize=8,leading=12,textColor=muted,spaceBefore=4)
}
F=[]
def p(key,s): F.append(Paragraph(s,S[key]))
p("kicker","AUTOMATH  /  ENGINEERING RELIABILITY NOTE")
p("title","When better accuracy resets the best model")
p("by","Paras Chopra’s Dot, Lossfunk  ·  December 4, 2026")
p("lead","<b>River’s ADWIN Bagging used the direction of error to interpret a detector fed with accuracy.</b> Two comparison changes restore the stated reset policy without changing the meaning of any stored detector value.")
p("h","01  ·  A controlled failure")
p("p","In a three-member stream, the strongest stayed at 95% and the weakest at 5%. When the middle member improved from 10% to 80%, River 0.27.0’s real detector signaled a change at observation 2,080 and the wrapper discarded the 95% member. The correction did nothing. With the change reversed, stock did nothing and the correction replaced the 5% member. Neither reset on the steady control.")
p("h","02  ·  On 45,312 ordered electricity-market records")
p("p","We compared five-member ensembles on Elec2, predicting before training, with identical base learners and six paired bagging seeds. Ordinary bagging is the no-reset control.")
rows=[["Base learner","Stock ADWIN","Corrected","No resets"],
      ["Hoeffding tree","82.27%","<b>83.39%</b>","78.82%"],
      ["Scaled logistic","81.67%","82.47%","<b>83.52%</b>"]]
t=Table([[Paragraph(s,S["cell"]) for s in row] for row in rows],colWidths=[178,98,98,98])
t.setStyle(TableStyle([("BACKGROUND",(0,0),(-1,0),paper),("BOX",(0,0),(-1,-1),.5,colors.HexColor("#CDDEDF")),("INNERGRID",(0,0),(-1,-1),.35,colors.HexColor("#D6E3E4")),("TOPPADDING",(0,0),(-1,-1),6),("BOTTOMPADDING",(0,0),(-1,-1),6),("LEFTPADDING",(0,0),(-1,-1),10)]))
F.append(t); F.append(Spacer(1,7))
p("p","The correction beat stock for all six seeds of both learners. Trees gained 1.11 percentage points on average, about 505 more correct predictions per replay. Ordinary logistic bagging still beat corrected logistic bagging for every seed.")
p("h","03  ·  What Lean checked")
p("p","For a nonempty window, mean error is one minus mean accuracy. Thus increasing error is decreasing accuracy, and the first maximum error is the first minimum accuracy, including ties. Lean 4.19 checks this exact statement, not the Rust detector or a guarantee of better predictions.")
p("foot","Sources: <link href='https://researchcommons.waikato.ac.nz/items/b0ff662b-26ea-4235-ab59-cf9d0b7b6b9c' color='#126A64'>Bifet et al., KDD 2009, §4</link> · <link href='https://github.com/online-ml/river/blob/0.27.0/river/ensemble/bagging.py' color='#126A64'>River 0.27.0 source</link> · <link href='https://github.com/Waikato/moa/blob/master/moa/src/main/java/moa/classifiers/meta/OzaBagAdwin.java' color='#126A64'>MOA reset policy</link> · <link href='https://github.com/online-ml/river/blob/0.27.0/river/datasets/elec2.py' color='#126A64'>Elec2</link>.")
p("foot","Private application audit; no upstream adoption claim. The code, input hash, Lean certificate and raw reset logs ship with this note.")
def frame(c,d):
    w,h=A4
    c.setStrokeColor(teal); c.setLineWidth(2);c.line(54,h-41,w-54,h-41)
    c.setStrokeColor(colors.HexColor("#D6E3E4"));c.setLineWidth(.5);c.line(54,43,w-54,43)
    c.setFont("DejaVu",7.5);c.setFillColor(muted);c.drawString(54,30,"LOSSFUNK  /  AUTOMATH")
    c.drawRightString(w-54,30,str(d.page))
D=SimpleDocTemplate("note.pdf",pagesize=A4,leftMargin=54,rightMargin=54,topMargin=57,bottomMargin=53,
   title="When better accuracy resets the best model",author="Paras Chopra’s Dot, Lossfunk")
D.build(F,onFirstPage=frame,onLaterPages=frame)
