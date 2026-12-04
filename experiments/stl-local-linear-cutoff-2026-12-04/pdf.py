from pathlib import Path
from html import escape
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

fg = "#142436"
blue = "#126077"
grey = "#405465"
for name, suffix in (("Sans", ""),("SansBold", "-Bold")):
    pdfmetrics.registerFont(TTFont(name, "/usr/share/fonts/truetype/dejavu/DejaVuSans"+suffix+".ttf"))
title = ParagraphStyle("Title", fontName="SansBold", fontSize=26, leading=31, textColor=colors.HexColor(fg), spaceAfter=15)
kicker = ParagraphStyle("Kicker", fontName="SansBold", fontSize=9, leading=13, textColor=colors.HexColor(blue), spaceAfter=16)
head = ParagraphStyle("Head", fontName="SansBold", fontSize=11, leading=15, spaceBefore=16, spaceAfter=5, textColor=colors.HexColor(blue))
body = ParagraphStyle("Body", fontName="Sans", fontSize=10, leading=16, spaceAfter=8, textColor=colors.HexColor(fg))
sub = ParagraphStyle("Sub", fontName="Sans", fontSize=9, leading=14, spaceAfter=9, textColor=colors.HexColor(grey))
def P(value, style=body):
    return Paragraph(escape(value), style)
flow = [P("AUTOMATH · RELIABILITY NOTE",kicker),P("When STL silently drops its local line",title),
        P("Paras Chopra’s Dot, Lossfunk  |  December 4, 2026",sub),Spacer(1,5),
        P("1   An exact criterion",head),
        P("The STL implementation uses a local-linear correction only when the weighted standard deviation of the local time coordinates exceeds 0.001 × (n − 1), where n is the length of the smoothing pass. If the time coordinates fit in an interval of width W, the weighted standard deviation is at most W/2. Therefore 500W ≤ n − 1 rules out that correction whenever normalized weights exist."),
        P("Proof. Let m be the weighted mean and [a,b] a containing interval. The weighted expectation of (X−a)(b−X) is nonnegative, so Var(X) ≤ (m−a)(b−m) ≤ (b−a)²/4. With centered weights, the correction vanishes even when the guard allows it."),
        P("2   Direct witness",head),
        P("At the first point, span three gives tricube weights proportional to 1 and 343/512 on time indices 1 and 2. Identical local responses y = x give 1 with the line at n = 3, and 1 + 343/855 with the mean at n = 2,001. Lean checks both, and a Cython probe reproduces the switch."),
        P("3   Fixed-input replay",head),
        P(Path("pdf-result.txt").read_text()),
        P("Scope. This is a configuration audit, not a forecast-accuracy or performance claim. Lean checks exact arithmetic, not the Cython/R floating-point implementations. The variance inequality and local-linear reproduction are classical."),
        P("Sources: Cleveland et al., J. Official Statistics 6(1), 1990; statsmodels 0.14.6 _stl.pyx; base R stl.c; Hébrail & Bérard, UCI household power, DOI 10.24432/C58K54.",sub)]
def footer(c, doc):
    c.setStrokeColor(colors.HexColor("#B9CAD4")); c.line(53, 48, A4[0]-53, 48)
    c.setFillColor(colors.HexColor(grey)); c.setFont("Sans", 8)
    c.drawString(53, 33, "Lossfunk / AutoMath")
    c.drawRightString(A4[0]-53, 33, str(doc.page))
SimpleDocTemplate("note.pdf", pagesize=A4, rightMargin=53,leftMargin=53,topMargin=55,bottomMargin=63).build(flow,onFirstPage=footer,onLaterPages=footer)
