# The Banks set is Kelly-strategyproof

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24946981.svg)](https://doi.org/10.5281/zenodo.24946981)

0xAttrition, 2026

Lying about your vote never gets you a better Banks set.

![Every lie with 6 candidates](lies.png)

Every possible lie with 6 candidates, one point each. There are 14,316,139. A lie is a tournament together with the results the liar reverses.

## The problem

An odd number of voters each rank the candidates. Candidate a beats b if most voters rank a above b. The Banks set is a standard way to pick the winners from these results: a candidate is in it if they are at the top of a transitive chain that cannot be extended.

The winners can be a set, so it has to be clear when a voter prefers one set to another. Under Kelly's extension (1977), you prefer set Y to set X if they differ and every candidate in Y is at least as good for you as every candidate in X. A rule is Kelly-strategyproof if no voter can get a set they prefer by lying.

The answer was known for the other common tournament solutions. For Banks it was left open in the Handbook of Computational Social Choice (Brandt, Brill and Harrenstein 2016, Table 3.2) and again by Brandt and Grundbacher (2026). The answer is yes, for any number of candidates and any odd number of voters.

## Proof

Number the candidates from the liar's best to worst. Let X be the Banks set when the voter is honest and Y the Banks set after the lie. Suppose the voter prefers Y.

1. Lying can only reverse a win of a over b if the voter honestly ranks a above b. Everyone in Y is ranked above everyone in X, so a win of someone in X over someone in Y is never reversed.
2. Take a chain of candidates from X and Y that is ordered the same way in both tournaments. Say its top is not in X. Then some x in X beats the whole chain in the honest tournament. Put x on top and drop everyone who beats x after the lie. Only candidates from X that the voter ranks below x can be dropped.
3. If the top is not in Y, do the same in the other tournament with some y in Y. Only candidates from Y that the voter ranks above y can be dropped.
4. Give candidate number i weight 2^-i if it is in X and 2^i if it is in Y. Every step raises the total weight of the chain, so the steps never end. But there are only finitely many chains.

X and Y can share one candidate. The paper covers that case.

The same proof works for a group of voters with identical preferences. It fails for groups whose members disagree: see [banks-group-manipulation](https://github.com/0xAttrition/banks-group-manipulation).

`Challenge.lean` has the definitions and two theorems, one for tournaments and one for voters. `Solution.lean` has the proofs.

## Build

Needs Lean 4.36.0. Mathlib is not used.

```bash
lake build
```

The proof uses only Lean's three standard axioms.

The proof and the Lean code were found with AI (Gemini 4 Neon), and audited with a second model (Claude Opus 5.5).

## References

- J. S. Banks. Sophisticated voting outcomes and agenda control. Social Choice and Welfare 1 (1985), 295–306.
- J. S. Kelly. Strategy-proofness and social choice functions without singlevaluedness. Econometrica 45 (1977), 439–446.
- F. Brandt. Set-monotonicity implies Kelly-strategyproofness. Social Choice and Welfare 45 (2015), 793–804.
- F. Brandt, M. Brill, P. Harrenstein. Tournament solutions. Handbook of Computational Social Choice, chapter 3. Cambridge University Press, 2016.
- F. Brandt, F. Grundbacher. The Banks set and the bipartisan set may be disjoint. Social Choice and Welfare 66 (2026), 349–355.

## Citation

```bibtex
@misc{0xAttrition2026banks,
  author    = {0xAttrition},
  title     = {The Banks Set Is Kelly-Strategyproof},
  month     = dec,
  year      = 2026,
  publisher = {Zenodo},
  version   = {1.0},
  doi       = {10.5281/zenodo.24946981},
  url       = {https://doi.org/10.5281/zenodo.24946981}
}
```
