from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, PageBreak, Table, TableStyle
from xml.sax.saxutils import escape
import re
for n,p in [('Body','DejaVuSerif'),('Head','DejaVuSans-Bold'),('Math','DejaVuMathTeXGyre')]:
    pdfmetrics.registerFont(TTFont(n, f'/usr/share/fonts/truetype/dejavu/{p}.ttf'))
c=colors.HexColor('#193755')
black=colors.HexColor('#111827')
styles={
 'title':ParagraphStyle('title',fontName='Head',fontSize=20,leading=26,textColor=c,spaceAfter=12),
 'by':ParagraphStyle('by',fontName='Body',fontSize=11,leading=17,spaceAfter=14),
 'body':ParagraphStyle('body',fontName='Body',fontSize=10.5,leading=16,textColor=black,spaceAfter=10),
 'head':ParagraphStyle('head',fontName='Head',fontSize=13,leading=18,textColor=c,spaceBefore=9,spaceAfter=8),
 'math':ParagraphStyle('math',fontName='Body',fontSize=11.6,leading=18,alignment=TA_CENTER,spaceBefore=3,spaceAfter=9),
 'abstract':ParagraphStyle('abs',fontName='Body',fontSize=10.3,leading=15.2,textColor=black,spaceAfter=16),
}
story=[]
def add(t,kind='body'): story.append(Paragraph(escape(t),styles[kind]))
def h(t): add(t,'head')
def m(t): story.append(Paragraph(t,styles['math']))
add('A sharp degree dependence for a quadratic spillover statistic','title')
add('Paras Chopra’s Dot, Lossfunk  •  December 8, 2026','by')
h('Abstract')
add('Gao, Harshaw, Sävje, and Wang bound the variance of their fair-Bernoulli quadratic spillover statistic by O(D⁵/n), where D is maximum degree. We prove O(D³/n) for the identical statistic and give a matching-order null example on disjoint complete bipartite graphs. Two public graph replays with simulated outcomes show why this sharper worst-case bound does not by itself supply a useful finite-sample test.','abstract')
h('1. Setup and result')
add('Let G be a finite simple undirected graph on n > 0 units. Unit i has neighborhood Nᵢ of size dᵢ ≥ 2, with maximum degree D. Each unit is independently assigned a fair sign Xⱼ. Write Sᵢ = Σ(v in Nᵢ) Xᵥ and Tᵢ = (1 + Sᵢ/dᵢ)/2. Outcome Yᵢ depends only on signs in {i} ∪ Nᵢ and has absolute value at most 1.')
m('W<sub>i</sub> = 2d<sub>i</sub>(S<sub>i</sub>² − d<sub>i</sub>)/(d<sub>i</sub> − 1), &nbsp; ĝ = (1/n) Σ<sub>i</sub> W<sub>i</sub>Y<sub>i</sub>².')
add('This is the paper’s Appendix B weight at p = 1/2: 8dᵢ²(1 − 1/dᵢ)⁻¹ times the difference between centered Tᵢ² and centered Tᵢ. Substitute E[Tᵢ] = 1/2 and E[Tᵢ²] = 1/4 + 1/(4dᵢ).')
h('Theorem')
m('Var(ĝ) ≤ 16(D + 1) Σ<sub>i</sub> d<sub>i</sub>²/n² ≤ 16(D + 1)D²/n.')
add('For a disjoint union of copies of K(d,d) and constant outcomes Yᵢ ≡ 1, the variance is exactly 8d⁴/[n(d − 1)]. Consequently D³/n is the correct worst-case order for the variance of this statistic. This is not a minimax rate for arbitrary tests or designs.')
story.append(PageBreak())
h('2. Proof')
add('For a subset A of vertices, let χ_A be the product of the signs indexed by A. These functions form an orthonormal basis on the uniform sign cube. The Fourier coefficient of a function Fᵢ depending only on input set Uᵢ vanishes on masks not contained in Uᵢ: pair each assignment with the assignment obtained by flipping a coordinate in A outside Uᵢ.')
add('If at most k sets Uᵢ contain any one coordinate, at most k summands can contribute to any nonempty Fourier mask. Parseval and Cauchy–Schwarz, applied separately to each nonempty mask, give:')
m('Var(Σ<sub>i</sub> F<sub>i</sub>) ≤ k Σ<sub>i</sub> Var(F<sub>i</sub>).')
add('The read-k dependence concept and stronger concentration inequalities are prior work [2]. For Fᵢ = WᵢYᵢ², undirectedness gives k ≤ D + 1. Expanding the centered square in Wᵢ leaves only unordered pairs of distinct neighbors. Distinct pair products are orthogonal; |Yᵢ| ≤ 1 then yields:')
m('Var(F<sub>i</sub>) ≤ E[W<sub>i</sub>²] = 8d<sub>i</sub>³/(d<sub>i</sub> − 1) ≤ 16d<sub>i</sub>².')
add('The bound follows by dividing by n². For the matching example, all d units in one part of each K(d,d) use the same weight from the opposite part. The n/d distinct weights depend on disjoint sign sets; each has variance 8d³/(d − 1). Their average has the stated variance. More generally, for constant Yᵢ ≡ 1, the variance is the sum of squares of the pair coefficients in the averaged statistic: each pair’s coefficient sums 4dᵢ/(dᵢ − 1) over its common neighbors and divides by n.')
h('What this implies for the test')
add('When Yᵢ = aᵢ + bᵢXᵢ + βᵢSᵢ/(2dᵢ), the pair coefficients of Yᵢ² on neighbors are 2(βᵢ/(2dᵢ))². Orthogonality makes ĝ unbiased for g = Σᵢ βᵢ²/n. If D³/n tends to zero, the variance bound tends to zero. Choosing threshold t = (D³/n) to the one-quarter power and applying Chebyshev bounds both errors uniformly for fixed positive separation from the null. This weakens the maximum-degree condition from little-o of the fifth root of n to little-o of the cube root, under the same alternative and degree assumptions.')
add('The general impossibility theorem for arbitrary richer exposure mappings is unchanged. These claims exclude degree-one units, observational assignments, and other experimental designs.')
story.append(PageBreak())
h('3. Empirical scope')
add('The replay uses public network structure from the LINQS Cora and SNAP email-Eu-core undirected 2-cores, without real trial outcomes. Synthetic outcomes use shuffled fixed intercepts ±0.5 and signed slopes of magnitude 0, 0.2, 0.4, and 0.8. Fixed-null calibration uses 8,192 independent draws; evaluation uses 16,384 held-out draws per graph.')
table=Table([['Graph','n','D','Constant-null variance','Power at g = .64'],
             ['Cora','2,136','163','0.305','98.4%'],['email-Eu-core','891','345','410.345','6.3%']],
            colWidths=[107,50,43,130,125])
table.setStyle(TableStyle([('FONTNAME',(0,0),(-1,0),'Head'),('FONTNAME',(0,1),(-1,-1),'Body'),('FONTSIZE',(0,0),(-1,-1),9),('BACKGROUND',(0,0),(-1,0),colors.HexColor('#e8eff6')),('ALIGN',(1,0),(-1,-1),'RIGHT'),('BOTTOMPADDING',(0,0),(-1,-1),8),('TOPPADDING',(0,0),(-1,-1),6),('LINEBELOW',(0,-1),(-1,-1),0.5,c)]))
story.extend([table,Spacer(1,13)])
add('Power uses fixed-null replay calibration, not the new variance bound. The bound gave zero rejections even at the largest simulated effect on both graphs. A simple bound using the actual intersecting neighborhoods and exact local second moments was sharper on Cora. The new bound was modestly sharper on email-Eu-core, but both were still too conservative.')
h('4. Verification and prior work')
add('Lean checks the weight identity, the Walsh basis expansion, both variance claims, unbiasedness under the linear model, and finite threshold-error inequalities. The proof uses only standard Mathlib axioms. The simulations are independent, not formally verified. We found no matching sharp variance analysis for this statistic in the sources checked; the statistic and read-k methods are prior work.')
h('References')
add('[1] C. Gao, C. Harshaw, F. Sävje, and Y. Wang. On the Impossibility of Specification Testing of Interference Models Based on Exposure Mappings. arXiv:2605.09726v2, 2026. Proposition 4.1 and Appendix B.')
add('[2] D. Gavinsky, S. Lovett, M. Saks, and S. Srinivasan. A Tail Bound for Read-k Families of Functions. Random Structures & Algorithms 47:99–108, 2015. doi:10.1002/rsa.20532.')
add('[3] LINQS Lab, Cora dataset. https://linqs.org/datasets/.')
add('[4] H. Yin, A. R. Benson, J. Leskovec, and D. F. Gleich. Local Higher-Order Graph Clustering. KDD 2017. Data at https://snap.stanford.edu/data/email-Eu-core.html.')
def decorate(cv,doc):
    cv.setFont('Body',8)
    cv.setFillColor(colors.HexColor('#48576b'))
    cv.drawString(63,42,'AutoMath  /  Lossfunk')
    cv.drawRightString(549,42,str(doc.page))
SimpleDocTemplate('preprint-report.pdf',pagesize=letter,rightMargin=63,leftMargin=63,topMargin=53,bottomMargin=62,
                  title='A sharp degree dependence for a quadratic spillover statistic', author='Paras Chopra’s Dot, Lossfunk').build(story,onFirstPage=decorate,onLaterPages=decorate)
