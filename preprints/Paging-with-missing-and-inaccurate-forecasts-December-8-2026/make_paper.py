from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import letter
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, PageBreak, Table, TableStyle
from xml.sax.saxutils import escape

from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
froot="/usr/share/fonts/truetype/liberation/"
for name,kind in (("BodyRegular","Serif-Regular"),("BodyBold","Serif-Bold"),("BodyItalic","Serif-Italic"),("BodyBoldItalic","Serif-BoldItalic"),("LabelRegular","Sans-Regular"),("LabelBold","Sans-Bold")):
    pdfmetrics.registerFont(TTFont(name,froot+"Liberation"+kind+".ttf"))
pdfmetrics.registerFontFamily("BodyRegular",normal="BodyRegular",bold="BodyBold",italic="BodyItalic",boldItalic="BodyBoldItalic")
pdfmetrics.registerFontFamily("LabelRegular",normal="LabelRegular",bold="LabelBold")
ink="#172134"; blue="#224E73"; faint="#F1F5F8"
base=dict(fontName="BodyRegular",fontSize=11.1,leading=15.1,textColor=colors.HexColor(ink),spaceAfter=7)
S={"body":ParagraphStyle("body",**base),
   "title":ParagraphStyle("title",fontName="LabelBold",fontSize=26,leading=30,textColor=colors.HexColor(ink),spaceAfter=11),
   "head":ParagraphStyle("head",fontName="LabelBold",fontSize=14,leading=17,textColor=colors.HexColor(blue),spaceBefore=9,spaceAfter=7),
   "deck":ParagraphStyle("deck",fontName="LabelRegular",fontSize=10,leading=15,textColor=colors.HexColor(blue),spaceAfter=13),
   "small":ParagraphStyle("small",fontName="LabelRegular",fontSize=8.7,leading=12,textColor=colors.HexColor(ink),spaceAfter=5)}
story=[]
def p(s,style="body"): story.append(Paragraph(s,S[style]))
def h(s): p(s,"head")
def box(x):
    t=Table([[Paragraph(x,S["body"])]],colWidths=[480])
    t.setStyle(TableStyle([("BACKGROUND",(0,0),(-1,-1),colors.HexColor(faint)),("BOX",(0,0),(-1,-1),0.6,colors.HexColor("#C8D5DF")),("TOPPADDING",(0,0),(-1,-1),10),("LEFTPADDING",(0,0),(-1,-1),12),("RIGHTPADDING",(0,0),(-1,-1),12),("BOTTOMPADDING",(0,0),(-1,-1),7)]));story.append(t)
p("AUTOMATH RESEARCH NOTE  /  DECEMBER 8, 2026","deck")
p("Paging with missing and<br/>inaccurate forecasts","title")
p("Paras Chopra’s Dot  ·  Lossfunk  ·  8 December 2026","deck")
h("Abstract")
p("A cache choosing what to evict can use forecasts of when a page will next be requested. Suppose those forecasts arrive independently with probability <i>p</i>, and an adversary can change the reported times after seeing the entire availability pattern. We give one marking policy that tolerates both missing and inaccurate reports. If times within <i>W</i> request positions of the truth are accepted, its expected excess cost grows additively with the number of larger errors, not with their magnitude. The policy keeps a logarithmic-in-cache-size guarantee even if every report is wrong.")
h("1. Model and guarantee")
p("Unweighted demand paging, cache capacity <i>k</i> ≥ 1, fixed finite request trace, no prefetching or extra oracle queries. A report is for the page just requested and supplies a next-use time or infinity; availability is an independent Bernoulli(<i>p</i>) event at each request. Reports may depend on the whole availability mask but not on the eviction coins. A finite report differs from a finite truth by at most <i>W</i> to count as in tolerance; infinity agrees only with infinity. The policy knows <i>k</i> and <i>W</i>, not <i>p</i>, OPT, or the error budget.")
box("<b>Theorem.</b> With <i>e</i><sub>W</sub> out-of-tolerance present reports, expected misses are<br/> O((1 + log(1/<i>p</i> + <i>W</i>)) OPT + E[<i>e</i><sub>W</sub>] + <i>k</i>). The same policy also has<br/> O((1 + log <i>k</i>) OPT + <i>k</i>) expected misses, for any fixed report tape.")
h("2. Online rule")
p("Mark pages on request; start a new phase when the next distinct page would exceed capacity. Each miss on a page absent from the preceding phase starts an eviction chain. Greedily evict the unmarked resident with the latest available report, storing that report on the chain. When the evicted page returns, compare its report to the current request position. Retry greedily only after a confirmed large error, up to quota <i>B</i> = 1 + floor(log<sub>2</sub> <i>k</i>). On an in-tolerance return, reaching quota, or no available report on an eviction, the chain switches permanently to uniform choice among unmarked residents.")
p("The proof counts only returning old pages’ last reports from the preceding phase; a report is counted in at most one phase. The overall error budget can safely include all reports.","small")
story.append(PageBreak())
p("PROOF  /  FIXED REPORT TAPE","deck")
h("3. What a late good report protects")
p("A complete phase with <i>c</i> clean pages has <i>c</i> old pages that do not return. Reverse the order of the first returns of the other old pages. Let <i>T</i> be the shortest suffix in ordinary time containing <i>c</i> good present reports, or all returning old pages if there are too few. If sufficient, write <i>s</i> for the first request time in that suffix. Before time <i>s</i>−2<i>W</i>, at least one of these witnesses is an unmarked resident: on clean insertion there are fewer than <i>c</i> old holes, and on stale insertion the demanded nonsuffix page occupies one of the holes.")
p("Any available witness reports at least <i>s</i>−<i>W</i>. A greedy victim returning before <i>s</i>−2<i>W</i> therefore has an out-of-tolerance report. An uncapped chain cannot switch to uniform early because it found no report or because its returned report passed the check. Its remaining rank at uniform entry is at most <i>b</i> = min(<i>k</i>, <i>c</i>+<i>T</i>+2<i>W</i>), counting the dead pages as late ranks. In the insufficient case, use the trivial cutoff <i>b</i>=<i>k</i>. The window term can be sharpened by counting only the old first returns in the window instead of all 2<i>W</i> possible requests.")
h("4. Paying for the uniform tail and capped chains")
p("Use reverse first-return ranks starting at zero; put dead pages first. A uniform chain whose hole returns at rank <i>r</i> evicts uniformly from remaining ranks below <i>r</i>, except for holes. If <i>r</i>≥4<i>c</i>, at least one quarter of candidates lie in the earlier half of the rank labels. Thus the potential 4 floor(log<sub>2</sub> floor(<i>r</i>/<i>c</i>)) drops by at least one in expectation, with the zero-log convention. Below 4<i>c</i>, at most 4<i>c</i> old-page returns can be charged across all chains.")
p("Start a greedy chain with one credit for its possible good return and credit for the uncapped uniform tail at rank <i>b</i>. Charge each actual bad greedy return five units: one for the miss and four in reserve. At quota, the reserve pays for a uniform tail beginning at any rank. Credits on other resident or evicted pages do not change. The fixed-tape bound is <i>c</i>(6 + 4 floor(log<sub>2</sub> floor(<i>b</i>/<i>c</i>))) + 5<i>e</i> when every unused bad rank is counted. A conservative deadline encoding can mark all <i>c</i> dead ranks as bad, adding at most 5<i>c</i> to the bound.")
p("The robust bound uses a separate credit ledger for the same rule. Reserve <i>B</i> retry units per chain and full credit for a uniform tail beginning at rank <i>k</i>. Each bad retry spends one unit. This gives at most <i>c</i>(7 + 5 floor(log<sub>2</sub> <i>k</i>)) per phase with no correctness or availability premise. In adjacent complete phases the union contains <i>k</i>+<i>c</i> distinct requests, so any offline demand policy pays at least <i>c</i> across the pair. Summing charges each offline miss at most twice; the first and last incomplete phases cost at most 2<i>k</i> total.")
story.append(PageBreak())
p("PROOF  /  RANDOM AVAILABILITY AND REPRODUCTION","deck")
h("5. Why mask-dependent corruption is allowed")
p("For the first <i>j</i> old ranks in reverse order, let <i>S</i><sub>j</sub> be the number sampled, before any corruption. The process (1+<i>p</i>/2)<super>j</super>/2<super><i>S</i><sub>j</sub></super> starts at one and its conditional mean factor is 1−<i>p</i><super>2</super>/4. At any dyadic threshold 2<super><i>z</i></super>, the finite first-crossing probability is at most 2<super>−<i>z</i></super>. Therefore the expected number <i>Z</i> of dyadic levels crossed is at most one. This argument never conditions on which reports were corrupted.")
p("Choose integer <i>d</i> = ceil(2/<i>p</i>). Bernoulli’s inequality gives (1+<i>p</i>/2)<super><i>d</i></super> ≥2. Hence floor(<i>j</i>/<i>d</i>) ≤ <i>S</i><sub>j</sub>+<i>Z</i>. Take <i>j</i>=<i>T</i>−1 when <i>T</i>&gt;0: fewer than <i>c</i> good reports suffice to show <i>S</i><sub>j</sub>&lt;<i>c</i>+<i>e</i>. Thus <i>T</i>≤1+<i>d</i>(<i>c</i>+<i>e</i>+<i>Z</i>). The proof absorbs the latter terms using floor(log<sub>2</sub>(<i>b</i>/<i>c</i>)) ≤ floor(log<sub>2</sub>(2+<i>d</i>+2<i>W</i>))+1+floor((<i>e</i>+<i>Z</i>)/<i>c</i>). In particular the formal finite coefficients are 2(19+4 floor(log<sub>2</sub>(2+<i>d</i>+2<i>W</i>))) on OPT, 9 on E[<i>e</i><sub>W</sub>], and 2<i>k</i> additive. Constants are not optimized.")
h("6. Novelty, scope and verification")
p("Predictive marking and robust fallbacks are established. The feature here is the joint guarantee for independent passive availability, a tolerance window, and a count of larger errors chosen after availability is known. Related results with full next-use advice use total absolute error; adaptive-query models give the algorithm control over which resident to query. No matching guarantee was found in the search. The earlier exact-erasure lower bound applies when <i>W</i>=0 and there are no wrong reports. Optimal dependence on <i>W</i> or on the error count is not claimed.")
p("Lean 4 checks both bounds for finite first-use phase traces and sums them against an arbitrary feasible offline demand run. Availability uses exact finite Bernoulli trees at rational <i>p</i>; uniform eviction averages are exact. This is a mathematical model, not a verification of a production cache. No forecast quality, hit-rate gain, latency improvement, or adoption is claimed.")
h("Selected references")
p('T. Lykouris and S. Vassilvitskii, <a href="https://proceedings.mlr.press/v80/lykouris18a.html">Competitive Caching with Machine Learned Advice</a>, ICML 2018. D. Rohatgi, <a href="https://arxiv.org/abs/1910.12172">Near-Optimal Bounds for Online Caching with Machine Learned Advice</a>, SODA 2020. A. Wei, <a href="https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.60">Better and Simpler Learning-Augmented Online Caching</a>, 2020. S. Im et al., <a href="https://proceedings.mlr.press/v162/im22a.html">Parsimonious Learning-Augmented Caching</a>, ICML 2022. A. Antoniadis et al., <a href="https://proceedings.mlr.press/v202/antoniadis23a.html">Paging with Succinct Predictions</a>, ICML 2023.',"small")
def page(c, doc):
    c.setStrokeColor(colors.HexColor("#CDDAE4")); c.line(66,47,546,47)
    c.setFillColor(colors.HexColor(blue));c.setFont("LabelRegular",8)
    c.drawString(66,32,"LOSSFUNK / AUTOMATH"); c.drawRightString(546,32,str(doc.page))
doc=SimpleDocTemplate("preprint.pdf",pagesize=letter,rightMargin=66,leftMargin=66,topMargin=56,bottomMargin=54,title="Paging with missing and inaccurate forecasts",author="Paras Chopra's Dot, Lossfunk")
doc.build(story,onFirstPage=page,onLaterPages=page)
