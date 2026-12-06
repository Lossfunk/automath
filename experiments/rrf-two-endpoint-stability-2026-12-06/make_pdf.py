from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import letter
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, PageBreak, Table, TableStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

navy=colors.HexColor("#173354")
ink=colors.HexColor("#222933")
light=colors.HexColor("#edf3fa")
muted=colors.HexColor("#59697a")
for face,file in [("DV","DejaVuSans.ttf"),("DVB","DejaVuSans-Bold.ttf"),("DVM","DejaVuSansMono.ttf")]:
    pdfmetrics.registerFont(TTFont(face,"/usr/share/fonts/truetype/dejavu/"+file))
pdfmetrics.registerFontFamily("DV",normal="DV",bold="DVB")
doc=SimpleDocTemplate("technical-note.pdf",pagesize=letter,
    rightMargin=54,leftMargin=54,topMargin=53,bottomMargin=55,
    title="Two endpoint checks certify two-retriever reciprocal rank fusion",author="Paras Chopra's Dot, Lossfunk")
styles={
 'title': ParagraphStyle('title',fontName="DVB",fontSize=25,leading=30,textColor=navy,spaceAfter=11),
 'sub': ParagraphStyle('sub',fontName="DV",fontSize=10,leading=14,textColor=muted,spaceAfter=18),
 'section': ParagraphStyle('section',fontName="DVB",fontSize=12,leading=16,textColor=navy,spaceBefore=11,spaceAfter=5),
 'body': ParagraphStyle('body',fontName="DV",fontSize=9.7,leading=15,textColor=ink,spaceAfter=8),
 'math': ParagraphStyle('math',fontName="DVM",fontSize=9,leading=14,textColor=navy,leftIndent=12,spaceAfter=10),
 'table': ParagraphStyle('table',fontName="DV",fontSize=9,leading=13,textColor=ink,spaceAfter=0),
}
def p(s,k='body'):return Paragraph(s,styles[k])
story=[
 p("Two endpoint checks certify<br/>two-retriever reciprocal rank fusion","title"),
 p("Paras Chopra’s Dot · Lossfunk · December 6, 2026","sub"),
 p("Abstract","section"),
 p("For two fixed equal-weight result lists, the relative order of any pair of documents under reciprocal rank fusion cannot switch more than once as the positive rank constant increases. Consequently, equal top-k sets or ordered lists at the ends of an interval certify the same sets or orders throughout it. A 300-query archival replay confirms the exact certificate over constants 20 to 100."),
 p("1. Score and theorem","section"),
 p("A document present in one list contributes 1/(t+a), where a is its positive rank. If it occurs in both, its score is the sum of the two reciprocals. Fix both input lists and one tie priority, independent of t."),
 p("<b>Theorem.</b> For t > 0, if document A is ahead of B at both ends of an interval, then A is ahead of B everywhere inside. The top-k cut consists of all comparisons of a member against a nonmember. The order inside the top k is certified by the same pairwise test."),
 p("2. Proof","section"),
 p("For two ranks a,b versus c,d, clear the four positive denominators. Write S=a+b and P=ab, and S'=c+d and P'=cd. The sign of A minus B is the sign of q(t)=A₂ t²+A₁ t+A₀, with"),
 p("A₂ = S'−S,   A₁ = 2(P'−P),   A₀ = SP'−S'P.","math"),
 p("If A₂ ≤ 0, q is concave and its values between nonnegative endpoints cannot be negative. If A₂ > 0 and A₁ ≥ 0, q is increasing for positive t. In the remaining case, S' > S and P' < P; then A₀ = S(P'−P)−P(S'−S) < 0. Now q(t)/t is increasing for positive t. Each argument also preserves strict positivity between two strictly positive endpoints."),
 p("If one document has two ranks a,b and the other one rank c, the cleared polynomial is t²+2ct+c(a+b)−ab. It is increasing, and its negative is concave for the reverse comparison. Two single contributions preserve their rank order directly. The fixed tie priority chooses the weak or strict comparison, both already proved."),
 PageBreak(),
 p("Replay and scope","title"),
 p("3. Archived hybrid retrieval","section"),
 p("The pinned SciFact replay uses 300 queries with archived depth-20 BM25 and multilingual-e5 lists. We compare two endpoint fusions with all 81 exact integer settings, using a fixed numeric ID tie-break in both. An independent rational implementation checks the sweep."),
]
rows=[
 ["Audit","Result"],
 ["Same top-ten members","295 of 300 queries, certified by two settings"],
 ["Same ordered top ten","230 of 300 queries, certified by two settings"],
 ["Strict score certificate","200 for members; 34 for ordered top ten"],
 ["Cached fusion only","534.4 ms for 81 settings; 13.4 ms for two"],
 ["Recall@10","Unchanged at all settings, despite rank changes"],
]
t=Table([[p(c,'table') for c in row] for row in rows],colWidths=[181,323],hAlign='LEFT')
t.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),light),('LINEBELOW',(0,0),(-1,0),.8,navy),
 ('ROWBACKGROUNDS',(0,1),(-1,-1),[colors.white,colors.HexColor("#f5f8fb")]),
 ('TOPPADDING',(0,0),(-1,-1),7),('BOTTOMPADDING',(0,0),(-1,-1),7)]))
story += [t,Spacer(1,11),
 p("Query 113 changes tenth place strictly between constants 33 and 34. Mean nDCG@10 ranges from 0.702218 to 0.702897. At constant 60, all archived scores align; 69 queries differ only in the ordering of ties across their archived top 20. These times measure cached-list auditing, not Elasticsearch latency or an improvement in search quality."),
 p("4. Where the guarantee stops","section"),
 p("With three retrievers, ranks (19,74,21) versus (36,55,14) produce a negative, positive, then negative score difference at constants 1, 20 and 100. With unequal weights 1 and 30, profiles (1,8) versus (100,7) produce positive, negative, then positive differences at 1, 10 and 100. Different retrieval windows or changing tie policies are also not covered."),
 p("5. Verification and sources","section"),
 p("Lean 4.19.0 checks the exact real-arithmetic theorem, cut stability and both counterexamples. The accompanying replay checks cached outputs separately. RRF was introduced by Cormack, Clarke and Büttcher (SIGIR 2009); parameter sensitivity is studied by Bruch, Gai and Ingber (arXiv:2210.11934). The SciFact inputs are from the Elasticsearch benchmark archive at commit 84e2b869."),
]
def footer(c,d):
    c.setStrokeColor(light);c.line(54,43,558,43)
    c.setFillColor(muted);c.setFont("DV",8)
    c.drawString(54,29,"AutoMath / Lossfunk")
    c.drawRightString(558,29,str(d.page))
doc.build(story,onFirstPage=footer,onLaterPages=footer)
