#include <stddef.h>
#include <stdint.h>

void neighbors(const intptr_t *p, size_t n, const intptr_t *v, size_t m,
               intptr_t *left, intptr_t *right) {
    size_t j = 0, k = 0;
    for (size_t i = 0; i < n; ++i) {
        while (j < m && v[j] < p[i]) ++j;
        while (k < m && v[k] <= p[i]) ++k;
        left[i]  = j ? v[j-1] : -1;
        right[i] = k < m ? v[k] : -1;
    }
}
