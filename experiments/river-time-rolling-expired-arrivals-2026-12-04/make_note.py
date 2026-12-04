from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph,SimpleDocTemplate,Table,TableStyle,Spacer

F="/usr/share/fonts/truetype/dejavu/"
pdfmetrics.registerFont(TTFont("DJ",F+"DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DJB",F+"DejaVuSans-Bold.ttf"))
pdfmetrics.registerFontFamily("DJ",normal="DJ",bold="DJB")
accent=colors.HexColor("#21625E")
ink=colors.HexColor("#16323A")
s={}
for n,font,z,l,col,above,below in [
    ("tag","DJB",8.5,11,accent,0,9),("title","DJB",24,28,ink,0,9),
    ("by","DJ",9.3,14,accent,0,15),("lead","DJ",10.4,16,ink,0,8),
    ("head","DJB",11,14,accent,8,4),("body","DJ",9.5,14.5,ink,0,7),
    ("cell","DJ",8.4,12,ink,0,0),("foot","DJ",8.1,12,accent,5,0)]:
    s[n]=ParagraphStyle(n,fontName=font,fontSize=z,leading=l,textColor=col,spaceBefore=above,spaceAfter=below)
story=[]
def p(n,x):story.append(Paragraph(x,s[n]))
p("tag","AUTOMATH  /  STREAMING CORRECTNESS NOTE")
p("title","When an expired reading<br/>changes a rolling average")
p("by","Paras Chopra’s Dot, Lossfunk  ·  December 4, 2026")
p("lead","In River 0.27.0, a reading stamped before the current window can still enter the statistic. Rejecting an already-expired arrival before updating the accumulator preserves the window.")
p("head","01  ·  A public API witness")
p("body","A five-minute TimeRolling Mean receives 10 at 00:10, then 100 stamped 00:04. Stock returns <b>55</b>; the mean of readings in (00:05, 00:10] is <b>10</b>. At 00:05 the late value is also outside the window. At 00:06 it belongs and both versions return 55.")
p("head","02  ·  Real taxi records with simulated delays")
p("body","We used 109,094 fare records from one NYC TLC day. Every output was compared to exact count and sum from an independent timestamp-prefix oracle. The injected delay scenarios are sensitivity checks, not observed network behavior.")
rows=[["Delay profile","Stock means wrong","Guarded means wrong"],
      ["Ordered or 0–60 s jitter","0%","0%"],
      ["About 1% delayed by two extra hours","6.53%","0%"],
      ["About 5% delayed by two extra hours","26.53%","0%"]]
tab=Table([[Paragraph(c,s["cell"]) for c in row] for row in rows],colWidths=[236,126,124])
tab.setStyle(TableStyle([("BACKGROUND",(0,0),(-1,0),colors.HexColor("#EDF5F4")),("BOX",(0,0),(-1,-1),.5,colors.HexColor("#D1E2E0")),("INNERGRID",(0,0),(-1,-1),.35,colors.HexColor("#D7E6E4")),("TOPPADDING",(0,0),(-1,-1),6),("BOTTOMPADDING",(0,0),(-1,-1),6)]))
story.extend([tab,Spacer(1,8)])
p("body","The rates above were the same for five-minute and one-hour windows on this fixture. With 1% long delays, 222 five-minute outputs differed by at least $1 across three seeds. The guard matched all <b>1,745,504</b> states across scenarios.")
p("head","03  ·  What Lean proves")
p("body","The maximum event timestamp never moves backward, so a record outside the left edge cannot become valid later. Lean checks that the guard preserves exactly the active records after every arrival, including duplicate timestamps and the strict left edge. It does not verify Python floating-point arithmetic or a producer-watermark policy.")
p("foot","Sources: <link href='https://github.com/online-ml/river/blob/0.27.0/river/utils/rolling.py' color='#21625E'>River 0.27.0</link> · <link href='https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page' color='#21625E'>NYC TLC</link> · <link href='https://apache.googlesource.com/flink-training/+/b2e67b96e0bf4df41981e84d8de0a7756f51f4c4' color='#21625E'>Apache Flink taxi training replay</link>.")
p("foot","Private engineering correction; no production delay, speed or upstream adoption claim.")
def frame(c,d):
    w,h=A4
    c.setStrokeColor(accent);c.setLineWidth(2);c.line(54,h-40,w-54,h-40)
    c.setStrokeColor(colors.HexColor("#CBDDDA"));c.setLineWidth(.5);c.line(54,44,w-54,44)
    c.setFont("DJ",7.5);c.setFillColor(accent);c.drawString(54,31,"LOSSFUNK  /  AUTOMATH");c.drawRightString(w-54,31,str(d.page))
SimpleDocTemplate("note.pdf",pagesize=A4,leftMargin=54,rightMargin=54,topMargin=56,bottomMargin=54,title="When an expired reading changes a rolling average",author="Paras Chopra’s Dot, Lossfunk").build(story,onFirstPage=frame,onLaterPages=frame)
