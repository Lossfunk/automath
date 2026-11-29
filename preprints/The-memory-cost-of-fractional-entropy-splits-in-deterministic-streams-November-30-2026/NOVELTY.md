# Prior-work check, November 30, 2026

No matching upper/lower accuracy exponent for deterministic one-pass optimization of Ubriaco fractional-entropy splits was found in the sources checked. This is not a universal priority claim.

- [Ubriaco, 2009](https://arxiv.org/abs/0902.2726) defines the score and analyzes entropy properties. The score itself is not new.
- [Ta and Vu, ESA 2026](https://doi.org/10.4230/LIPIcs.ESA.2026.42), [full version](https://arxiv.org/abs/2604.20394), study additive-error one-pass split selection under regression, misclassification, and Gini objectives, and flag deterministic complexity as an open direction. They do not give the result for fractional entropy.
- [Shrivastava et al., SenSys 2004](https://arxiv.org/abs/cs/0408039) give the interval summaries used as a standard ingredient. The contribution here is the split-specific accuracy conversion and matching exponent, not a new quantile sketch.
- [Braverman, Chestnut, Woodruff and Yang, 2016](https://arxiv.org/abs/1601.07473) characterize the streaming complexity of approximate frequency-vector sums in a different model. The present output is a threshold optimizing a difference of conditional scores, with additive regret.
- [De la Cruz-García, Bory-Reyes and Ramirez-Arellano, 2022](https://www.mdpi.com/1099-4300/24/5/572) propose a different fractional Tsallis score in decision trees, not a deterministic streaming memory bound. [The empirical impurity-curvature project](https://github.com/jaworekk85/SplittingCriteria) studies split stability and selection in experiments, not this exponent.

Searches used variants of “Ubriaco entropy”, “fractional-order entropy”, “streaming split selection”, “deterministic memory”, “multiclass impurity”, and “accuracy dependence”. No claim is made about randomized algorithms, general necessary-and-sufficient criteria for every concave score, or whole-tree training.
