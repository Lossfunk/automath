from pathlib import Path
s = Path("stock.cpp").read_text()
d = Path("detail.h").read_text()
c = Path("correlation_math.h").read_text()
clamp = c[c.index("inline double clamp_corr_na("):]
clamp = clamp[:clamp.index("\n}")+2].replace("NA_REAL","arma::datum::nan")
rank = d[d.index("inline bool is_close("):d.index("inline arma::vec safe_inv_stddev(")]
rank = rank.replace("arma::uvec idx = stable ? arma::stable_sort_index(x) : arma::sort_index(x);", "arma::uvec idx; if(stable) idx=arma::stable_sort_index(x); else idx=arma::sort_index(x);")
core = s[s.index("inline double pearson_from_ranks"):s.index("} // namespace")]
i = core.index("  const double pseudo_var")
suffix = core[i:]
prefix = core[:i]
decl = "inline bool interval_from_pseudo(const arma::vec& pseudo, double u, double conf_level, double& lwr, double& upr) {\n  const arma::uword n = pseudo.n_elem;\n"
glue = "  return interval_from_pseudo(pseudo, u, conf_level, lwr, upr);\n}\n"
prefix = prefix.replace("double& upr) {","double& upr, arma::vec* trace = nullptr) {")
Path("stock_core.h").write_text("#define ARMA_DONT_USE_WRAPPER\n#include <armadillo>\n#include <cmath>\n#include <limits>\n#include <cassert>\nnamespace R { inline double qchisq(double p,double df,int lt,int lp) { assert(p == 0.95 && df == 1 && lt == 1 && lp == 0); return 3.841458820694124; } }\n" + clamp + "\n" + rank + "\n" + prefix[:prefix.index("inline bool spearman_jel_ci_core")] + decl + suffix + prefix[prefix.index("inline bool spearman_jel_ci_core"):] + "  if(trace) *trace = pseudo;\n" + glue)
