# The number of smooth words over two odd letters

This is a Lean 4 proof of two theorems on the number of smooth words. A finite word over `{a, b}` is
*smooth* if one can pass to its word of run lengths, its *derivative*, again and again. The two end runs
have a rule of their own: they are dropped or become the letter `b`. Let `p(n)` be the number of smooth
words of length `n`.

J. Cassaigne and R. Henry, following B. Sing, state for every alphabet of two letters the conjecture
`p(n) = Θ(n^ρ)` with `ρ = log(a + b) / log((a + b)/2)`. The theorems show that it fails whenever `a` and
`b` are both odd, and they give the exact order of `p(n)` for these alphabets.

## What is proved

`Challenge.lean` states thirteen theorems. `Solution.lean` proves them. All names are in the namespace
`OddSmoothWords`. Generation `k` of the tree is the set of the words `P_{q_k} ⋯ P_{q_1}(ε)`, where `P_q(w)`
is the word with run lengths `a, w₁, …, wₙ, a` whose last run has the letter `q`.

| Declaration | Statement | In the paper |
| --- | --- | --- |
| `card_level` | Generation `k` of the tree has `2^k` words. | Section 2 |
| `complexity_bounds` | `1 + n + Π(n) ≤ p(n) ≤ 1 + n + 3Π(n)` for all integers `1 ≤ a < b` and `n ≥ 0`, where `Π(n)` is the sum of `max(0, n - \|w\| - 1)` over the tree. | Proposition 3, quoted there |
| `tendsto_phi` | For odd `a < b` and `s ≥ 0` the limit `φ(s) = lim (1/k) log Σ (\|w\| + 2)^(-s)` exists, where the sum is over generation `k`. | Theorem 1(a) |
| `phi_properties` | `φ` is continuous and strictly decreasing on `[0, ∞)`, `φ(0) = log 2`, and `φ(s) → -∞`. | Theorem 1(a) |
| `existsUnique_zero` | There is a unique `d > 0` with `φ(d) = 0`. | Theorem 1(a) |
| `exact_order` | `p(n)` lies between two positive constant multiples of `n^(1 + d)` for all `n ≥ 1`. | Theorem 1(b) |
| `rho_lt`, `not_isTheta` | `1 + d > ρ`, and `p(n)` is not `Θ(n^ρ)`. | Theorem 1(c) |
| `lowerExponent_gt`, `lower_bound` | `p(n) ≥ C n^(1 + t)` for all `n ≥ 1`, with explicit `C` and `t`, and `t > log 2 / log((a + b)/2)`. | Theorem 2 |
| `tendsto_ratio` | `p(n) / n^ρ → ∞`. | Theorem 2 |
| `rho_one_three`, `lower_bound_one_three` | For `{1, 3}`, `ρ = 2` and `p(n) ≥ n^2.0025 / 130` for all `n ≥ 1`. | Theorem 2 |

The estimate `complexity_bounds` is Proposition 3.13 of Cassaigne and Henry (arXiv:2603.10733v7). The
paper quotes it. Here it is proved too, so no result is assumed.

**What is not proved.**

- Nothing is said about the order of `p(n)` if `a` or `b` is even. In particular the conjecture stays
  open for `{1, 2}`, and nothing follows for the Kolakoski sequence.
- The number `d` is defined by a limit. There is no closed formula for it, and it is not proved that
  `p(n) / n^(1 + d)` converges.
- The table of numerical values in the paper is not formalized. No proof uses it.
- The paper quotes from Cassaigne and Henry that the smooth words are exactly the factors of the
  infinite smooth sequences. This is not proved here and not used.

## The source

Johnny Paglino, *The number of smooth words over two odd letters*, December 2026,
[hexagon:2612.09379](https://hexagonmath.org/abs/2612.09379). The paper is a rewritten part of a public note:
<https://github.com/paglijoh-code/kolakoski-results>, folder
`results/relatives/odd-alphabet-complexity`. In the note, Theorem 1 is the Theorem 2 of the paper, and
Theorem 3 is its Theorem 1; there the number `d` is introduced in a different way. The Lean statement
follows the paper.

The definitions of derivatives and smooth words, the tree and the estimate are due to Cassaigne and Henry
(*The complexity of smooth words over binary alphabets*, European J. Combin. 141 (2027), 104493;
arXiv:2603.10733v7, Definitions 1.11 and 1.13, Proposition 3.13, Conjecture 1.19). The conjecture goes back
to B. Sing (*More Kolakoski sequences*, Integers 11B (2011), A14).

For the alphabet `{3, 5}`, Z. He reported on 10 December 2026 that `p(n) / n^(3/2)` is unbounded
(doi:10.5281/zenodo.25034266; the record has since been removed). So the failure of the conjecture for one
odd alphabet is due to He.

## Files

| File in `OddSmoothWords/` | Content | In the paper |
| --- | --- | --- |
| `Statement.lean` | The definitions of `Challenge.lean`, repeated | Section 1 |
| `Runs.lean` | Run lengths | |
| `Tree.lean` | Smooth words, the tree, the length recursion | Sections 2 and 3 |
| `ShortWords.lean`, `LowerBound.lean` | Many short words in the tree, the explicit lower bound | Section 4 |
| `PowerSums.lean`, `Counting.lean`, `AffineMaps.lean`, `Lengths.lean`, `ExactOrder.lean` | The limit function and the exact order | Section 5 |
| `Multiplicity.lean`, `Estimate.lean` | The estimate of Cassaigne and Henry | quoted there |
| `Main.lean` | The theorems for the definitions of `Challenge.lean` | |

## How it was made

The author is Johnny Paglino (ORCID [0009-0004-6768-9612](https://orcid.org/0009-0004-6768-9612)).
The result was discovered with AI research tools, directed by the author. The text of the paper and the
Lean files were written mainly by AI tools. AI systems refereed the proof in the paper. **No person has
checked the proof line by line, and there has been no peer review.**

The proof contains no `sorry` and no `native_decide`. It uses only Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`. The thirteen `sorry`s in `Challenge.lean` are deliberate:
that file only states the theorems.

## Checking it

The project uses Lean and Mathlib v4.36.0.

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command needs Linux and `bubblewrap`. GitHub Actions runs all of these checks. The layout and
the scripts come from the [Palomar](https://palomar-registry.org/) template; submissions to Palomar go
through <https://submit.palomar-registry.org/>.

## Licence

Apache License 2.0, see `LICENSE`. The paper has its own licence.
