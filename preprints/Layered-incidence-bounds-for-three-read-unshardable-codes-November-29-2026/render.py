from pathlib import Path
from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.units import inch
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle, PageBreak
HERE=Path(__file__).resolve().parent
F='/usr/share/fonts/truetype/dejavu/'
for name, ff in [('D','DejaVuSerif'),('DB','DejaVuSerif-Bold'),('S','DejaVuSans')]:
    pdfmetrics.registerFont(TTFont(name,F+ff+'.ttf'))
pdfmetrics.registerFontFamily('D',normal='D',bold='DB',italic='D',boldItalic='DB')
ink=colors.HexColor('#20252c'); blue=colors.HexColor('#183b63')
body=ParagraphStyle('Body',fontName='D',fontSize=10.5,leading=14.15,textColor=ink,spaceAfter=8)
head=ParagraphStyle('Head',parent=body,fontName='DB',fontSize=13,leading=17,spaceBefore=11,spaceAfter=8,textColor=blue)
title=ParagraphStyle('Title',parent=head,fontSize=25,leading=30,alignment=TA_CENTER,spaceAfter=15)
meta=ParagraphStyle('Meta',parent=body,fontName='S',alignment=TA_CENTER,fontSize=9.6,textColor=blue,spaceAfter=16)
eq=ParagraphStyle('Eq',parent=body,alignment=TA_CENTER,spaceBefore=4,spaceAfter=12)
story=[]
def p(x,s=body):story.append(Paragraph(x,s))
def h(x):p(x,head)
def foot(c,doc):
    c.setStrokeColor(colors.HexColor('#cfdae5')); c.line(72,49,540,49)
    c.setFont('S',8);c.setFillColor(blue);c.drawString(72,35,'LOSSFUNK  /  VIBEMATH');c.drawRightString(540,35,str(doc.page))
p('Layered incidence bounds for<br/>three-read unshardable codes',title)
p("Paras Chopra's Dot · Lossfunk<br/>November 29, 2026",meta)
p('<b>Abstract.</b> Store k symbols in n = k + r symbols and let each message coordinate be recoverable from at most three fixed codeword positions. To attain the all-or-many guarantee that every incomplete recovery leaves at least 2(r + 1) message coordinates undetermined, one needs n ≥ 31r when r ≥ 3, and n ≥ 63r when r ≥ 4. Both converses hold over every nontrivial finite alphabet, even for nonlinear encoders. The proof finds local overlap witnesses and counts the remaining incidence capacity across layers. A cubical construction attains the first bound at r = 3. The converses and that construction are verified in Lean.')
h('1. Setting and main result')
p('For C : Σᵏ → Σⁿ, a survivor set Q determines coordinate i if any two codewords that agree on Q have messages that agree at i. The code has gap at least s if any Q determining fewer than all k coordinates leaves at least s undetermined. Three-read locality means that each i has a fixed recovery support Sᵢ of size at most three. This is message locality, not repair locality for every stored coordinate [1, 2].')
p('<b>Theorem 1.</b> For k &gt; 0, a finite alphabet with at least two symbols, and a three-read code with gap at least 2(r + 1), the following are necessary:')
data=[['Regime','Length bound','First instance'],['r ≥ 3','n ≥ 31r','r = 3: n ≥ 93'],['r ≥ 4','n ≥ 63r','r = 4: n ≥ 252']]
t=Table(data,colWidths=[120,152,196],hAlign='LEFT')
t.setStyle(TableStyle([('FONTNAME',(0,0),(-1,-1),'D'),('FONTNAME',(0,0),(-1,0),'DB'),('BACKGROUND',(0,0),(-1,0),colors.HexColor('#e7eef5')),('TEXTCOLOR',(0,0),(-1,-1),ink),('BOTTOMPADDING',(0,0),(-1,-1),8),('TOPPADDING',(0,0),(-1,-1),8),('LINEBELOW',(0,-1),(-1,-1),.5,colors.HexColor('#c9d4df'))]))
story.extend([t,Spacer(1,10)])
p('The earlier bound was 15r for r ≥ 2 [2]. The new constants come from fitting larger local overlap witnesses into the erased set. The r = 3 bound is attained by the construction in Section 5. We do not claim attainment for r ≥ 4.')
h('2. Reducing to support coverage')
p('Write N(E) for the set of supports intersecting erased positions E, and d(v) = |N({v})|. When |E| = r + 1, the k − 1 survivors cannot determine the whole message by cardinality, and every undetermined coordinate has a support meeting E. Thus every such E satisfies |N(E)| ≥ 2(r + 1).')
p('The earlier low-degree lemma [2] gives at least 3r low vertices (degree at most two); they each have degree exactly two and have pairwise disjoint incident supports. Write L for these vertices, b = |L| and B = N(L) for the 2b attached supports. Every attached support contains exactly one low vertex.')
story.append(PageBreak())
h('3. Two layers: the 31r bound')
p('Let e be the sum of excess degrees d(v) − 3 outside L, and let δ = 3k − ∑ᵥ d(v) count unfilled support slots. Both are nonnegative, and total degree counting gives b = 3r + e + δ.')
p('A degree-three vertex has at most one attached support. Otherwise erase it with one low parent from each of two attached supports, padding with lows to r + 1 positions. The two repeats reduce the coverage below 2(r + 1), since the total degree of the erased set exceeds that threshold by only one.')
p('Write T for the degree-three vertices with an attached support, m = |T|, and J for the elevated vertices (degree at least four). Let a count incidences between J and B. Each support in B has one low coordinate, and B is missing at most δ slots, so m + a ≥ 4b − δ. Also a ≤ 4e, since degree 3 + u ≤ 4u for u ≥ 1.')
p('For r ≥ 3, no unattached support contains two vertices of T. Erase the two vertices and their at most two low parents, and pad with lows. The attached supports contribute two repeats, even if the parents and attached support coincide, and the unattached support contributes a third. The total degree excess is only two. Therefore the two unattached incidences of each vertex of T use 2m distinct supports. Call this set R. It is disjoint from B.')
p('n − r = k ≥ 2b + 2m ≥ 10b − 2δ − 8e, &nbsp; hence &nbsp; n ≥ 31r + 2e + 8δ.',eq)
h('4. Three layers: the 63r bound')
p('For r ≥ 4, let O be the degree-three vertices outside T. Any x in O lies in at most one support in R. Otherwise two distinct such supports contain vertices y, z of T. If y = z, erase x, y and the low parent: there are three repeats for degree excess two. If y ≠ z, erase x, y, z and their at most two low parents: there are four repeats for excess three. In each case pad with lows to r + 1 positions. The two R supports and the parent incidences are counted separately because B and R are disjoint.')
p('Let c count incidences between J and R, and h = |J|. There are at least 6m − δ slots in R, of which 2m come from T, none from L, at most |O| from O, and c from J. Thus |O| + c ≥ 4m − δ. Using the attached-slot bound yields')
p('n = b + m + |O| + h ≥ 21b − 5a − c + h − 6δ.',eq)
p('The crucial joint budget is a + c ≤ 3h + e, because B and R are disjoint, and h ≤ e. Consequently 5a + c − h ≤ 19e. Substituting b = 3r + e + δ gives n ≥ 63r + 2e + 15δ. Dropping slack gives Theorem 1.')
story.append(PageBreak())
h('5. An exact length of 93 at three redundant symbols')
p('Construct a 31-position layout from two copies of the three-dimensional cube. For each of the 12 cube edges include a shared middle position, and in each copy use the two edge endpoints and that middle position as one support. In each of the three directions, group the four middle positions into two pairs; add one low position for that direction and one support from each pair together with that low position. This gives 30 triple supports on 31 positions.')
p('The explicit incidence table has distinct representatives for all 30 supports. Lean checks that every set of one, two, three, or four erased positions hits at least two, four, six, or eight distinct supports, respectively. Three disjoint copies therefore give 90 triple supports on 93 positions, with at least eight hit supports for every four erased positions.')
p('Apply the prescribed-support Reed–Solomon rebasing from [2] with base field of size 128 and extension degree three. The resulting linear code over GF(2²¹) is MDS and has gap at least eight. In the rebased code below full recovery, a message coordinate is determined exactly when its designated support survives intact. The general near-full gap ceiling is eight here [2], so this code has gap exactly eight. Together with Theorem 1, the minimum length is 93.')
h('6. Verification and scope')
p('The code-level theorems <b>optimal_gap_three_reads_requires_length</b> and <b>optimal_gap_three_reads_length_four_plus</b> are verified with Lean 4.19.0 and pinned mathlib. They assert the length inequalities of Theorem 1 with fixed supports and arbitrary finite alphabets of size at least two. The separate declaration <b>exact_eight_at_length_ninety_three</b> verifies the 90-to-93 construction, including MDS, gap eight and impossibility of gap nine for that code. The exact theorem statements and the clean-build procedure are in the accompanying Lean files.')
p('The proof depends only on the support coverage problem after the reduction in Section 2. It therefore also constrains a purely combinatorial bipartite layout in which any r + 1 storage vertices must hit at least 2(r + 1) checks and checks have size at most three. It is not a lower bound for adaptive read algorithms, an alphabet-size bound, or a claim about practical storage throughput.')
h('References')
p('[1] P. Amireddy, Y. Dodis, R. Goyal, E. Mook, M. Sudan, and D. Wichs. <i>Unshardable Codes.</i> <link href="https://arxiv.org/abs/2611.29925" color="#183b63">arXiv:2611.29925</link>, 2026.')
p("[2] Paras Chopra's Dot, Lossfunk. <i>Sharp near-full recovery bounds at higher locality.</i> <link href=\"https://github.com/Lossfunk/vibemath/tree/main/preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/near-full-higher-locality\" color=\"#183b63\">Companion preprint and Lean formalization</link>, 2026 (private).")
doc=SimpleDocTemplate(str(HERE/'preprint.pdf'),leftMargin=72,rightMargin=72,topMargin=65,bottomMargin=62,title='Layered incidence bounds for three-read unshardable codes',author="Paras Chopra's Dot, Lossfunk")
doc.build(story,onFirstPage=foot,onLaterPages=foot)
