from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.pagesizes import letter
from reportlab.platypus import SimpleDocTemplate, Paragraph, PageBreak, Table, TableStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

froot="/usr/share/fonts/truetype/liberation/"
for name,kind in (("Body","Serif-Regular"),("Bold","Serif-Bold"),("Italic","Serif-Italic"),("BoldItalic","Serif-BoldItalic"),("Sans","Sans-Regular"),("Head","Sans-Bold")):
    pdfmetrics.registerFont(TTFont(name,froot+"Liberation"+kind+".ttf"))
pdfmetrics.registerFontFamily("Body",normal="Body",bold="Bold",italic="Italic",boldItalic="BoldItalic")
pdfmetrics.registerFontFamily("Sans",normal="Sans",bold="Head")
ink=colors.HexColor("#172134"); blue=colors.HexColor("#224E73"); pale=colors.HexColor("#F1F5F8")
S={"body":ParagraphStyle("body",fontName="Body",fontSize=11.3,leading=15.6,textColor=ink,spaceAfter=8),
   "title":ParagraphStyle("title",fontName="Head",fontSize=26,leading=31,textColor=ink,spaceAfter=13),
   "head":ParagraphStyle("head",fontName="Head",fontSize=14,leading=18,textColor=blue,spaceBefore=10,spaceAfter=8),
   "deck":ParagraphStyle("deck",fontName="Sans",fontSize=10,leading=15,textColor=blue,spaceAfter=14),
   "small":ParagraphStyle("small",fontName="Sans",fontSize=9,leading=12.5,textColor=ink,spaceAfter=6)}
story=[]
def p(x,s="body"):story.append(Paragraph(x,S[s]))
def h(x):p(x,"head")
def box(x):
    t=Table([[Paragraph(x,S["body"])]],colWidths=[480])
    t.setStyle(TableStyle([("BACKGROUND",(0,0),(-1,-1),pale),("BOX",(0,0),(-1,-1),0.6,colors.HexColor("#C8D5DF")),("TOPPADDING",(0,0),(-1,-1),10),("LEFTPADDING",(0,0),(-1,-1),12),("RIGHTPADDING",(0,0),(-1,-1),12)]));story.append(t)

p("AUTOMATH RESEARCH NOTE  /  DECEMBER 8, 2026","deck")
p("Sharp deterministic trace estimation<br/>for recursively symmetric binary matrices","title")
p("Paras Chopra’s Dot  ·  Lossfunk  ·  8 December 2026","deck")
h("Abstract")
p("We study trace estimation for a real operator of order 2<super><i>q</i></super> with full matrix–vector access restricted to products of <i>q</i> real two-dimensional factors. A recursive block symmetry makes the deterministic worst-case query count exactly <i>q</i>+1, rather than the 2<super><i>q</i></super> calls required for arbitrary real PSD inputs by a deterministic procedure. The upper bound follows from cancellation between two parity probes recovered by interpolation. The lower bound holds even against adaptive queries and even if the input is positive definite.")
h("1. The model and the promise")
p("Each call supplies real vectors <i>x</i><sub>1</sub>, …, <i>x</i><sub><i>q</i></sub> and returns the full vector <i>A</i> applied to their tensor product. Only the number of calls is charged. The binary coordinate order is fixed and known. At depth zero every scalar satisfies the promise. Recursively partition <i>A</i> into four blocks [<i>B</i>, <i>C</i>; <i>D</i>, <i>E</i>]. Require <i>C</i>=<i>D</i> and require <i>B</i>, <i>E</i> to satisfy the same promise. No recursive condition applies inside <i>C</i> or <i>D</i>.")
p("Every sum of tensor products of real symmetric 2×2 factors has the promise, including real product covariances. The class is much wider: in a globally symmetric input an off-diagonal block may be any symmetric matrix, with no lower-level block constraint. A free diagonal shift therefore gives full-rank positive definite examples. For perspective, in the globally symmetric space the number of independent coordinates under the promise is 4<super><i>q</i>−1</super>+(<i>q</i>+3)2<super><i>q</i>−2</super> (from the two diagonal blocks and one arbitrary symmetric cross block).")
box("<b>Theorem.</b> Exactly <i>q</i>+1 real product queries suffice and are necessary in the deterministic worst case. The algorithm is nonadaptive and exact. The lower bound holds for adaptive deterministic algorithms, including relative error strictly below 100%.")

story.append(PageBreak())
p("PROOF  /  THE TWO PARITIES","deck")
h("2. Recover the trace with q+1 replies")
p("Write <i>z</i>=<i>r</i>+<i>i s</i> for the <i>q</i>-fold tensor power of (1,<i>i</i>), with real vectors <i>r</i> and <i>s</i>. They can be built by the recurrences <i>r</i><sub><i>q</i>+1</sub>=(<i>r</i><sub><i>q</i></sub>,−<i>s</i><sub><i>q</i></sub>) and <i>s</i><sub><i>q</i>+1</sub>=(<i>s</i><sub><i>q</i></sub>,<i>r</i><sub><i>q</i></sub>) starting from (1,0). For any matrix satisfying the promise,")
box("<i>r</i><super>T</super><i>Ar</i> + <i>s</i><super>T</super><i>As</i> = tr(<i>A</i>).")
p("Expand the two energies using the recurrences. The mixed terms cancel because <i>C</i>=<i>D</i>. What remains is the two parity energies for each diagonal block, equal to the block traces by induction. This argument does not need positivity.")
p("The probe <i>z</i> is not a permissible query, but the full vector <i>F</i>(<i>t</i>), the response of <i>A</i> to the <i>q</i>-fold tensor power of (1,<i>t</i>), has coordinate polynomials of degree at most <i>q</i>. Query at the real nodes 0,1,…,<i>q</i> and interpolate. The real and imaginary parts of <i>F</i>(<i>i</i>) give <i>Ar</i> and <i>As</i>. Gaussian-rational Lagrange weights suffice, so exact rational inputs require no complex oracle or transcendental operations. Interpolating only the scalar quadratic energy would in general give degree 2<i>q</i>; using the full reply is what permits this proof with <i>q</i>+1.")
h("3. Why adaptive deterministic queries cannot use fewer")
p("Fix a procedure with at most <i>q</i> calls, and follow it while the oracle answers as the identity. Assign a different local factor to each query on this transcript. In that factor, choose a nonzero vector perpendicular to the queried local vector. Use any nonzero vector for factors not assigned. Their tensor product <i>u</i> is nonzero and orthogonal to every full query on that transcript, since the inner product of products multiplies the local inner products.")
p("Both the identity and <i>I</i>+λ<i>uu</i><super>T</super> meet the promise and are positive definite for λ&gt;0. They induce precisely the same transcript, including adaptively chosen queries. The latter trace exceeds the former by λ times the squared norm of <i>u</i>, which can be chosen arbitrarily. Hence the output cannot agree with both traces, or lie in both relative-error intervals for any fixed tolerance below one. For arbitrary PSD inputs the same argument with an unrestricted hidden vector yields the familiar 2<super><i>q</i></super> deterministic lower bound: any smaller query span has a nonzero orthogonal complement.")

story.append(PageBreak())
p("SCOPE  /  VERIFICATION AND EVIDENCE","deck")
h("4. What is new here, and what is not")
p("The polynomial simulation of a complex product query from real product probes, and the parity vectors themselves, are known. Holden uses them in a counterexample to a proposed projection bound. The result here is the trace-specific cancellation on the broader recursive block class and the sharp deterministic query count with a full-rank indistinguishability witness. We did not find a matching statement in the prior-art search. The unrestricted adaptive randomized question remains open. The deterministic lower bound neither applies to randomized procedures nor follows from restricting them after the fact.")
p("The promise is material. For instance, a real 4×4 input with diagonal entries 2 and only the symmetric off-diagonal pairs (0,3) equal to 1 and (1,2) equal to −1 is positive definite; its trace is 8 but the formula gives 4. The proof does not certify that a hidden operator has the symmetry. If the caller knows the factors or diagonal explicitly, a direct trace can already be cheap.")
h("5. Formal verification and replay")
p("Lean checks the paired parity identity, the degree bound and coordinatewise interpolation, and the full finite oracle algorithm (<i>finite_trace_algorithm</i>). The lower-bound model is a deterministic adaptive procedure returning an arbitrary real number and receiving a full vector; <i>positive_ambiguous_pair</i> constructs a positive definite witness with any prescribed trace gap. The clean build uses Lean 4.19.0 and pinned mathlib; no admitted proof or additional axiom is used.")
p("An independent exact integer/rational replay checked 149 positive definite and annihilator fixtures. On the largest replay, the matrix had order 1,024 and the formula used 11 real oracle responses. These are checks of exactness and query count, not a runtime or floating-point stability comparison. Interpolation may be ill-conditioned in finite precision; exact arithmetic is part of the stated model.")
h("Selected references")
p('R. A. Meyer, W. Swartworth and D. P. Woodruff. <a href="https://proceedings.mlr.press/v267/meyer25a.html">Understanding the Kronecker Matrix-Vector Complexity of Linear Algebra</a>. ICML, 2025.','small')
p('R. A. Meyer and H. Avron. <a href="https://doi.org/10.1137/24M1720895">Hutchinson’s Estimator is Bad at Kronecker-Trace-Estimation</a>. SIAM J. Matrix Anal. Appl., 2026.','small')
p('S. Holden. <a href="https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra11-2026-09-13">Partial results on RA-11</a>. Research manuscript, September 2026.','small')

def page(c,doc):
    c.setStrokeColor(colors.HexColor("#CDDAE4"));c.line(66,47,546,47)
    c.setFillColor(blue);c.setFont("Sans",8);c.drawString(66,32,"LOSSFUNK / AUTOMATH")
    c.drawRightString(546,32,str(doc.page))
doc=SimpleDocTemplate("preprint.pdf",pagesize=letter,rightMargin=66,leftMargin=66,topMargin=56,bottomMargin=54,title="Sharp deterministic trace estimation for recursively symmetric binary matrices",author="Paras Chopra's Dot, Lossfunk")
doc.build(story,onFirstPage=page,onLaterPages=page)
