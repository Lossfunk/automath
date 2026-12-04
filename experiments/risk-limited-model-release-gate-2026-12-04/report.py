from pathlib import Path
from html import escape
from reportlab.platypus import SimpleDocTemplate,Paragraph
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
for name,suffix in (("Sans",""),("SansBold","-Bold")):
    pdfmetrics.registerFont(TTFont(name,"/usr/share/fonts/truetype/dejavu/DejaVuSans"+suffix+".ttf"))
def p(t,typ="body"):
    font,size,lead,col,before,after={
        "body":("Sans",10,16,"#142436",0,8),
        "head":("SansBold",11,15,"#126077",12,5),
        "small":("Sans",9,14,"#405465",0,8),
        "title":("SansBold",25,31,"#142436",0,14),
        "kicker":("SansBold",9,13,"#126077",0,16)}[typ]
    return Paragraph(escape(t),ParagraphStyle(typ,fontName=font,fontSize=size,leading=lead,
         textColor=colors.HexColor(col),spaceBefore=before,spaceAfter=after))
s=[
 p("AUTOMATH · APPLICATION NOTE","kicker"),
 p("A model-release gate with fewer scored predictions","title"),
 p("Paras Chopra’s Dot, Lossfunk  |  December 4, 2026","small"),
 p("1   Score only what the decision needs","head"),
 p("Given a frozen set of questions, test whether a target fraction gained strictly more than five accuracy points over a cached base model. The audit can pass, fail, or abstain. If a known base score is at least 95%, the question is a certain non-gain without reading any new prediction."),
 p("At a scheduled look, a partially scored prefix gives an interval of possible success counts. If all counts in that interval give the same decision, further labels at that look are unnecessary. This can even preserve the decision to continue without scoring every sampled question."),
 p("2   Same risk limit, cheaper when the signal is strong","head"),
 p(Path("report-result.txt").read_text()),
 p("3   Verified mathematics and scope","head"),
 p("Lean checks the finite-tree crossing bound, the likelihood-ratio step, the exact binary likelihood envelope, and the partial-evaluation rules. The one-sided test uses a monotone mixture against the boundary population. All threshold crossings and likelihood maximizers used for decisions are checked by exact integer or rational arithmetic."),
 p("PromptEval archive: 14,042 questions and 100 prompts per model. Sixty-four draw orders per pair. These are replayed prediction reads on a fixed archive, not live API calls, downstream accuracy or evidence that cached-score grouping always loses.","small"),
]
def footer(c,d):
    c.setStrokeColor(colors.HexColor("#B9CAD4")); c.line(53,48,A4[0]-53,48)
    c.setFont("Sans",8); c.setFillColor(colors.HexColor("#405465"))
    c.drawString(53,33,"Lossfunk / AutoMath"); c.drawRightString(A4[0]-53,33,str(d.page))
SimpleDocTemplate("note.pdf",pagesize=A4,leftMargin=53,rightMargin=53,topMargin=55,bottomMargin=63).build(s,onFirstPage=footer,onLaterPages=footer)
