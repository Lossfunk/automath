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
 p("Exact audio alignment with compact traceback","title"),
 p("Paras Chopra’s Dot, Lossfunk  |  December 4, 2026","small"),
 p("1   A narrow band can find an answer before certifying it","head"),
 p("For any escaping path, take the last inside vertex before the first exit, and the first inside vertex after the last return. The two in-band distances and a row-and-column potential bound on the intervening costs give a lower bound for that path. A strict inequality against all such pairs certifies that no minimum can escape."),
 p("The certificate was not fast on the three recorded pairs: it first succeeded after covering 58%, 58%, and 94% of the cost grid. The true optimum already occurred at smaller bands on all three."),
 p("2   Use the band as an upper bound, not a constraint","head"),
 p("Instead, use a band path only to set the largest useful score. Expand across the full grid when necessary, discarding only states whose best possible completion is above that score. Keep two rolling cost rows and recover the path from two-bit predecessor directions. Lean checks the certificate, safe rejection, and packing identities."),
 p("3   Exact optimization of recorded music features","head"),
 p("On the larger Schubert pair, the standard DTAIDistance path ran in 483 ms, while the packed prototype took 331 ms. In a separate memory run, peak RSS fell from 364 to 60 MiB. DTAIDistance’s existing low-memory path already used about 60 MiB but took 688 ms versus 304 ms for the prototype in that run. The smaller Schubert pair also improved; the tiny Beethoven control did not."),
 p("The metric is squared Euclidean cost on the same integer chroma features. This is not a validation of musical alignment quality, an upstream change, or a novelty claim for path pruning or two-bit storage."),
 p("Sources: Müller’s FMP synchronization example; Schubert Winterreise v1.0 (Zenodo 3968389); DTAIDistance 2.5.1; Gibrat (2018); Herrmann and Webb (2021).","small"),
]
def footer(c,d):
    c.setStrokeColor(colors.HexColor("#B9CAD4")); c.line(53,48,A4[0]-53,48)
    c.setFont("Sans",8); c.setFillColor(colors.HexColor("#405465"))
    c.drawString(53,33,"Lossfunk / AutoMath"); c.drawRightString(A4[0]-53,33,str(d.page))
SimpleDocTemplate("note.pdf",pagesize=A4,leftMargin=53,rightMargin=53,topMargin=55,bottomMargin=63).build(s,onFirstPage=footer,onLaterPages=footer)
