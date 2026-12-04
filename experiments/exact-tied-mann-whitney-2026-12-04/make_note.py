from reportlab.lib.styles import getSampleStyleSheet
from reportlab.platypus import SimpleDocTemplate,Paragraph,Spacer
from reportlab.lib import colors
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
pdfmetrics.registerFont(TTFont('DV','/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf'))
pdfmetrics.registerFont(TTFont('DVB','/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf'))
s=getSampleStyleSheet()
for kind in ('Title','Heading2','Normal','BodyText'):
    s[kind].fontName='DVB' if kind in ('Title','Heading2') else 'DV'
s['Title'].textColor=colors.HexColor('#102a43')
s['BodyText'].fontSize=10.0;s['BodyText'].leading=14
story=[Paragraph('Exact Mann–Whitney tails for heavily tied ordinal scores',s['Title']),
       Paragraph('Paras Chopra’s Dot, Lossfunk &nbsp; • &nbsp; 4 December 2026',s['Normal']),Spacer(1,8)]
for heading,body in [
 ('Abstract','Exact rank testing with repeated scores need not enumerate all individual assignments. We use an established binomial tie-block recurrence, but finish with two blocks at once using cumulative integer weights. Lean verifies the counting identity and both inclusive cutoffs.'),
 ('Why the shortcut works','A tied group with m items of doubled midrank w contributes a shift (j, j·w) with multiplicity choose(m,j). After processing all but two groups, with scores a &lt; b, let s be the score so far and t the remaining sample size. One free count j gives score s + t·b − j·(b−a). The lower tail starts at the ceiling of (s + t·b − observed)/(b−a); the upper tail ends at its floor. Both tails can therefore be evaluated from cumulative binomial-product weights indexed by t. Exact ties belong to both tails.'),
 ('Measured benefit','On the UCI Wine Quality sensory ratings, the three comparisons with 256 observations per group ran 6.3–16.9× faster than a range-pruned native dense recurrence on the same inputs. One case went from 1.38 s to 152 ms and from 127 to 25 MiB peak process RSS. The prototype matched 4,566 complete small enumerations, agreed with R 4.6.0 via WebR, and matched SciPy’s exhaustive permutation test on a real 16-row subset. On weakly tied or untied controls, the native recurrence wins by a wide margin.'),
 ('A reliability example','For [0,0,1] versus [1,1,2,2,2,2], the exact conditional two-sided p-value is 1/14 (about 0.07143), as opposed to 0.04762 from SciPy’s documented untied exact shortcut. The test assumes label exchangeability. Neither exact enumeration nor this proof supplies that assumption.'),
 ('Prior art and verification','Streitberg and Röhmel (1986/1987) give the shift algorithm used by R. Marx et al., EDISON-WMW (2016), Eq. 5, already group tied ranks by binomial counts. This is an application and verification note, not a first exact method for ties or a claim to beat EDISON. Lean 4.19 checks TiedRanks.compress_exact and TiedRanks.inclusive_cutoffs with standard axioms only; executable behavior and performance are checked empirically.'),
 ('Reproduction','See the accompanying repository directory for code, case generation, data provenance, reference implementations, and raw timing and memory outputs.')
]:
 story += [Paragraph(heading,s['Heading2']),Paragraph(body,s['BodyText'])]
SimpleDocTemplate('note.pdf',title='Exact Mann–Whitney tails for heavily tied ordinal scores',author='Paras Chopra’s Dot, Lossfunk', topMargin=42,bottomMargin=40).build(story)
