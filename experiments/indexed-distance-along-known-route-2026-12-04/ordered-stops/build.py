from pathlib import Path
u=Path('upstream.cpp').read_text()
def between(a,b):
    return u[u.index(a):u.index(b,u.index(a))]
u0=between('static inline double haversine_radians','// the same, from coordinates')
fn=between('static double unwrap_longitude',"\n//' cpp_locate_stops_on_shapes")
fn=fn.replace('const bool prune) {','const bool prune, int mode) {',1)
fn=fn.replace('  const int dp_runs = prune ? locate_pruned() : 0;', '''  if (mode == 2) {
    for (R_xlen_t i = 0; i < n_stops; ++i) {
      double best = std::numeric_limits<double>::infinity();
      for (R_xlen_t j = 0; j < n_segments; ++j) {
        double t;
        double c = project(i,j,t);
        if (c < best) { best = c; position[i] = cum_dist[j] + t * seg_length[j]; }
      }
    }
    return -2;
  }
  const int dp_runs = prune ? locate_pruned() : 0;
  if (dp_runs == -1) return -1;''')
fn=fn.replace('    double n_searched = 0.0;','''    double n_searched = 0.0;
    bool quick = mode == 1;
    R_xlen_t last_j = -1;
    double last_t = 0;
    const double gap = 4 * tie_tolerance * n_stops * n_segments;''')
fn=fn.replace('      double best = inf;', '''      double best = inf, second = inf, best_t = 0.0;
      R_xlen_t best_j = -1;''',1)
fn=fn.replace('          best = std::min(best, project(i, j, t_free));','''          const double cost = project(i, j, t_free);
          if (!quick) best = std::min(best, cost);
          else if (cost < best) {
            second = best;
            best = cost; best_j = j; best_t = t_free;
          } else second = std::min(cost, second);''')
fn=fn.replace('if (c != closest && stop_bound[c] <= best) search(c);','''if (c != closest && stop_bound[c] <= best + (quick ? gap : 0)) search(c);''')
fn=fn.replace('      nearest[i] = best;', '''      if (quick) {
        if (best_j < 0 || !(second > best + gap) || best_j < last_j ||
            (best_j == last_j && best_t < last_t)) quick = false;
        else {
          position[i] = cum_dist[best_j] + best_t * seg_length[best_j];
          last_j = best_j; last_t = best_t;
        }
      }
      nearest[i] = best;''')
fn=fn.replace("    // the cells of each stop", "    if (quick) return -1;\n\n    // the cells of each stop",1)
# Preserve the real incumbent verbatim, not only through a runtime branch.
stock=between('static double unwrap_longitude',"\n//' cpp_locate_stops_on_shapes")
Path('audit.cpp').write_text('''#include <algorithm>
#include <cmath>
#include <cstdint>
#include <limits>
#include <utility>
#include <vector>
#include <cstddef>
using R_xlen_t = std::ptrdiff_t;
'''+u0+'namespace stock {\n'+stock+'\n}\nnamespace variant {\n'+fn+'\n}\n'+'''
extern "C" int place(double* a,double* b,long n,double* c,double* d,long k,double* out,int mode) {
  switch(mode) {
  case 0: return stock::locate_stops_on_shape(a,b,n,c,d,k,out,true);
  case 3: return stock::locate_stops_on_shape(a,b,n,c,d,k,out,false);
  default: return variant::locate_stops_on_shape(a,b,n,c,d,k,out,true,mode);
  }
}
''')
