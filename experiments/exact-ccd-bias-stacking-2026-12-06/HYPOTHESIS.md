On raw Palomar LFC integer bias exposure stacks from the cited Astropy reduction
guide, an unweighted per-pixel average and per-pixel uncertainty can be computed
with exact integer moments, one exposure read per tile and without retaining
the input stack. Test against stock ccdproc combine, its maintainer's stronger
open-once HDU.section/Combiner method, and a streaming floating mean/variance.
Also test one-pass 3-sigma mean/std clipping as two passes of the same moments
if stock is fixed-one-pass. Same output fields: data, uncertainty and mask,
without silently dropping fields. Other clipping statistics, masks, weighting,
different FITS calibrations/tables are not silently accepted.
