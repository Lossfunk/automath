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
s['BodyText'].fontSize=10.0
s['BodyText'].leading=14
story=[Paragraph('Indexed distance along a known route',s['Title']),
       Paragraph('Paras Chopra’s Dot, Lossfunk &nbsp; • &nbsp; 4 December 2026',s['Normal']),Spacer(1,8)]
for heading,body in [
 ('Abstract','When a GPS point is snapped to a known route, a linear reference gives its distance along the route. The direct algorithm scans every segment. We use a spatial index while preserving the original first-segment tie convention. Lean checks the geometric lower bound, the clamped projection, and tie-aware selection.'),
 ('The rule','The distance from a point to the bounding box of a segment is a lower bound on its distance to that segment. Reject a box only when it cannot contain a better match. Equal distances must keep the earliest route index, since a crossing or a repeated stretch can have multiple along-route positions with the same geographic location. The route distance is the prefix length plus the distance along the selected segment.'),
 ('Measured outcomes','On 7,531 recorded GPS points along the published 1,456-segment Seattle route, the cold Shapely calculation went from 342.58 ms to 17.56 ms using a Shapely segment tree. A matched native scan went from 44.96 ms to 0.827 ms using a native bounding-box tree. Across 1,508 MBTA schedule shapes and 36,795 stop projections, native cold time went from 81.67 ms to 55.52 ms. Both indexed methods matched stock bit for bit on all 44,326 real queries. A short single-query workload did not benefit.'),
 ('Scope','This is a known-route projection, not route discovery or a proof of a GPS receiver’s location. The proof uses real arithmetic. In six synthetic equal-distance cases all floating methods selected a nearest segment different from the earliest exact-rational index; their resulting route-distance outputs still matched the stock floating scan. Data preparation and compilation are excluded from timings; cold modes include index setup.'),
 ('Data, prior art, and reproduction','The inputs are the Seattle route and GPS observations of Newson and Krumm (ACM GIS 2009) and the December 3, 2026 MBTA GTFS feed. Bounding-box search and indexed facet distance are established. The contribution is a checked, reproducible way to apply those ideas without discarding route-order ties. See the repository folder for the Lean module, code, public input links, hashes, and timing logs.')
]:
    story += [Paragraph(heading,s['Heading2']),Paragraph(body,s['BodyText'])]
SimpleDocTemplate('note.pdf',title='Indexed distance along a known route',author='Paras Chopra’s Dot, Lossfunk',topMargin=42,bottomMargin=40).build(story)
