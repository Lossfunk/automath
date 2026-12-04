module JuliaStatsAdapter
import HypothesisTests
include("TiedRanks.jl")
using .TiedRanks: input, grouped, probability
export exact_pvalue

"""
    exact_pvalue(test::HypothesisTests.ExactMannWhitneyUTest; tail=:both,
                 statecap=2_000_000)

Private prototype for heavily tied inputs, tested on HypothesisTests 0.12.3.
Returns the exact conditional p-value as a rational. Does not change the package's
behavior, its confidence intervals, or its untied path. May reject large sparse tables.
"""
function exact_pvalue(t::HypothesisTests.ExactMannWhitneyUTest; tail=:both, statecap=2_000_000)
    probability(grouped(input(t.ranks,t.nx);statecap),tail)
end
end
