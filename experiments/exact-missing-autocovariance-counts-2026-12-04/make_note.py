from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph,SimpleDocTemplate,Table,TableStyle,Spacer

font="/usr/share/fonts/truetype/dejavu/"
pdfmetrics.registerFont(TTFont("DJ",font+"DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DJB",font+"DejaVuSans-Bold.ttf"))
pdfmetrics.registerFontFamily("DJ",normal="DJ",bold="DJB")
blue=colors.HexColor("#1B5566")
ink=colors.HexColor("#162D38")
pale=colors.HexColor("#EEF5F7")
s={}
for name,f,size,lead,col,before,after in [
    ("tag","DJB",8.5,11,blue,0,9),("title","DJB",24,28,ink,0,9),
    ("by","DJ",9.5,14,blue,0,15),("lead","DJ",10.4,16,ink,0,8),
    ("head","DJB",11,14,blue,8,4),("body","DJ",9.3,14,ink,0,7),
    ("cell","DJ",8.1,11.5,ink,0,0),("foot","DJ",8.1,12,blue,5,0)]:
    s[name]=ParagraphStyle(name,fontName=f,fontSize=size,leading=lead,textColor=col,spaceBefore=before,spaceAfter=after)
story=[]
def p(style,text): story.append(Paragraph(text,s[style]))
p("tag","AUTOMATH  /  NUMERICAL WORKFLOWS")
p("title","Exact autocovariance counts<br/>without scanning every pair")
p("by","Paras Chopra’s Dot, Lossfunk  ·  December 4, 2026")
p("lead","Statsmodels already uses an FFT for its autocovariance numerator. Its adjusted missing-data branch still counts valid pairs directly. For clustered gaps, an exact count by observed runs removes that bottleneck.")
p("head","The exact shortcut")
p("body","For two observed intervals, the number of pairs at lag k is their overlap after shifting one interval. This count is piecewise linear: four endpoints determine its slope changes, and one sweep reconstructs all counts. Lean checks interval cardinalities, the sweep and the short-lag no-alias condition.")
p("head","Recorded data")
rows=[["Workload","Matched baseline","With run counts"],
      ["65,536 household power readings","2,589.83 ms, stock","7.39 ms, identical bits"],
      ["2,075,259 power readings, all lags","415.24 ms, two real FFTs","205.63 ms, one real FFT"],
      ["Full power, lags through one day","167.83 ms, both short FFTs","88.57 ms, one short FFT"],
      ["Aotizhongxin PM2.5, 35,064 hours","2.27 ms, two real FFTs","1.32 ms, one real FFT"]]
t=Table([[Paragraph(z,s["cell"]) for z in r] for r in rows],colWidths=[174,155,157])
t.setStyle(TableStyle([("BACKGROUND",(0,0),(-1,0),pale),("INNERGRID",(0,0),(-1,-1),.4,colors.HexColor("#DCE7EA")),("BOX",(0,0),(-1,-1),.5,colors.HexColor("#D1E0E4")),("TOPPADDING",(0,0),(-1,-1),6),("BOTTOMPADDING",(0,0),(-1,-1),6)]))
story.extend([t,Spacer(1,8)])
p("body","The full power record had 72 observed runs. Its denominator alone took 188.74 ms by rounded real FFT versus 3.20 ms by exact run counting. For the short-lag workload, safe shorter padding also cut separate-process peak memory from 303 to 231 MiB relative to two full transforms.")
p("head","Where it loses")
p("body","Alternating gaps make the number of run pairs quadratic. On a fragmented control the raw run route was about 100 times slower than two real FFTs. The optional guard declined the run route and used an exact packed-bit count. The real-FFT numerator variants agree numerically, not bit for bit with stock.")
p("foot","Prior art: <link href='https://arxiv.org/abs/1206.4572' color='#1B5566'>Willms, binary autocorrelation and run structure</link>. This is an implementation and measurement result, not a new autocorrelation identity. Sources: <link href='https://www.statsmodels.org/v0.14.6/_modules/statsmodels/tsa/stattools.html' color='#1B5566'>statsmodels 0.14.6</link>, <link href='https://archive.ics.uci.edu/dataset/235/individual+household+electric+power+consumption' color='#1B5566'>UCI household power</link>, <link href='https://archive.ics.uci.edu/dataset/501/beijing+multi+site+air+quality+data' color='#1B5566'>UCI Beijing air quality</link>.")
def frame(c,d):
    w,h=A4
    c.setStrokeColor(blue); c.setLineWidth(2); c.line(54,h-40,w-54,h-40)
    c.setStrokeColor(colors.HexColor("#CADBE0"));c.setLineWidth(.5);c.line(54,44,w-54,44)
    c.setFont("DJ",7.5);c.setFillColor(blue);c.drawString(54,31,"LOSSFUNK  /  AUTOMATH");c.drawRightString(w-54,31,str(d.page))
SimpleDocTemplate("note.pdf",pagesize=A4,leftMargin=54,rightMargin=54,topMargin=57,bottomMargin=55,title="Exact autocovariance counts without scanning every pair",author="Paras Chopra’s Dot, Lossfunk").build(story,onFirstPage=frame,onLaterPages=frame)
