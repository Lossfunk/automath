from pathlib import Path
from html import escape
from reportlab.platypus import SimpleDocTemplate, Paragraph
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

for name, suffix in (("Sans", ""),("SansBold", "-Bold")):
    pdfmetrics.registerFont(TTFont(name,"/usr/share/fonts/truetype/dejavu/DejaVuSans"+suffix+".ttf"))
styles={}
for kind,font,size,lead,col,before,after in (
    ("section","SansBold",11,15,"#136077",13,5),
    ("kicker","SansBold",9,13,"#136077",0,16),
    ("title","SansBold",25,31,"#142436",0,14),
    ("body","Sans",10,16,"#142436",0,7),
    ("detail","Sans",9,14,"#405465",0,10)):
    styles[kind]=ParagraphStyle(kind,fontName=font,fontSize=size,leading=lead,
                               textColor=colors.HexColor(col),spaceBefore=before,spaceAfter=after)
def P(text,kind="body"):
    return Paragraph(escape(text),styles[kind])
flow=[
    P("AUTOMATH · APPLICATION NOTE","kicker"),
    P("Faster exact peak properties in NeuroKit2","title"),
    P("Paras Chopra’s Dot, Lossfunk  |  December 4, 2026","detail"),
    P("1   Remove repeated searches","section"),
    P("NeuroKit2 0.3.0 locates the neighboring valleys of every retained peak by repeatedly searching the same trough array. Both index streams are sorted. A forward cursor advances past values strictly below the current peak to find its left valley; a second cursor advances past values at or below it to find its right valley. An absent neighbor stays absent. Each cursor advances at most once per valley."),
    P("Lean 4.19 checks both directional scans against filtered first/last elements, strict ties, and a linear work bound for the cursor pattern. The prototype separately reuses SciPy’s prominence tuple when computing widths and vectorizes NeuroKit2’s distance calculation. It does not substitute prominence bases for local valleys."),
    P("2   Replay the complete public call","section"),
    P(Path("report-result.txt").read_text()),
    P("The matched NumPy route is the recommended starting point: it obtains nearly all the practical speedup without a C extension. In a separate ablation, the earlier AutoMath SciPy backend improved only one of the two long traces. None of the changes has been adopted upstream."),
    P("3   What was checked","section"),
    P("All output keys, dtypes, numerical values, NaN locations and warning category/message sequences matched on the measured fixtures and constructed controls. The benchmark is generic peak extraction on waveform data, not clinical heartbeat detection or an accuracy evaluation."),
    P("Sources: NeuroKit2 signal_findpeaks and find_closest; SciPy peak_widths and electrocardiogram; PhysioNet Long-Term ECG (ltdb/1.0.0).","detail"),
]
def footer(c,d):
    c.setStrokeColor(colors.HexColor("#B9CAD4")); c.line(53,48,A4[0]-53,48)
    c.setFont("Sans",8); c.setFillColor(colors.HexColor("#405465"))
    c.drawString(53,33,"Lossfunk / AutoMath"); c.drawRightString(A4[0]-53,33,str(d.page))
SimpleDocTemplate("note.pdf",pagesize=A4,rightMargin=53,leftMargin=53,topMargin=55,bottomMargin=63).build(flow,onFirstPage=footer,onLaterPages=footer)
