from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text()
helper=Path(__file__).resolve().with_name('depth3-helper.c').read_text()
assert s.count('#include "nondominated.h"')==1
s=s.replace('#include "nondominated.h"','#include "nondominated.h"\n#include <limits.h>\n#include <stdint.h>',1)
anchor='/**\n   Nondominated sorting in 3D'
assert s.count(anchor)==1
s=s.replace(anchor,helper+'\n'+anchor,1)
step='''        front++;
    }
}

/*
   Nondominated sorting in 2D'''
assert s.count(step)==1
s=s.replace(step,'''        front++;
        /* Preserve the existing sweep for shallow problems. If the first 16
           fronts removed at most one quarter, use prefix-max ranking on the
           deep residual, instead of scanning it once for each next front. */
        if (front == 16 && size >= 512 && orig_size - size <= orig_size / 4
            && pareto_rank_3d_deep(rank, points, p, size, front)) {
            treap2d_free(tree);
            free(p);
            return;
        }
    }
}

/*
   Nondominated sorting in 2D''')
Path(sys.argv[2]).write_text(s)
