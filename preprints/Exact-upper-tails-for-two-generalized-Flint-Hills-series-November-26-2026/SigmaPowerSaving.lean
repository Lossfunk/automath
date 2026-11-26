import RateSigmaReal
import SigmaRateUniform

open Filter
open scoped Topology

namespace FlintHills

/-- Quantitative upper-tail asymptotic for the continued-fraction sum under uniform input. -/
theorem sigma_real_tail_power_saving {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |u^(1/t)*sigmaTailProbability s t u-sigmaLimitValue s t| ≤
        A*u^(-sineRateExponent s t) :=
  sigma_real_tail_power_saving_of_prefix ht hst (sigma_prefix_uniform_rate ht hst)

/-- Power-saving error for the unnormalized upper-tail probability. -/
theorem sigma_real_tail_absolute_error {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |sigmaTailProbability s t u-sigmaLimitValue s t*u^(-(1/t))| ≤
        A*u^(-(1/t+sineRateExponent s t)) :=
  sigma_real_tail_absolute_error_of_prefix ht hst (sigma_prefix_uniform_rate ht hst)

#print axioms sigma_real_tail_power_saving
#print axioms sigma_real_tail_absolute_error
end FlintHills
