module

public import Mathlib.Data.List.SplitBy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The number of smooth words over two odd letters

A finite word over `{a, b}` is smooth if one can pass to its word of run lengths, with a rule for the
two end runs, again and again. Let `p(n)` be the number of smooth words of length `n`. Cassaigne and
Henry, following Sing, state for every such alphabet the conjecture that `p(n)` has the exact order
`n^ρ` with `ρ = log(a + b) / log((a + b)/2)`. This file states that the conjecture fails whenever `a`
and `b` are both odd: `p(n)` then has the exact order `n^(1 + d)`, where `d` is the zero of a limit
function and `1 + d > ρ`. It also states an explicit lower bound, which for `{1, 3}` is
`p(n) ≥ n^2.0025 / 130`, and the estimate of `p(n)` by a sum over a binary tree of words, due to
Cassaigne and Henry, for all integers `1 ≤ a < b`. The proofs are in `Solution.lean`.

The definitions of derivatives and smooth words are Definitions 1.11 and 1.13 of J. Cassaigne and
R. Henry, arXiv:2603.10733v7. The estimate is Proposition 3.13 there, and the conjecture is
Conjecture 1.19. Words are lists of natural numbers, and logarithms are natural.
-/

namespace OddSmoothWords

open Filter Topology Asymptotics

/-- The lengths of the runs of a word, from left to right. A run is a maximal block of equal
letters. -/
def runLengths (w : List ℕ) : List ℕ := (w.splitBy (· == ·)).map List.length

/-- What the first or last run of a word, of length `p`, contributes to the derivative over `{a, b}`:
nothing if `p ≤ a`, and the letter `b` if `p > a`. -/
def cut (a b p : ℕ) : List ℕ := if p ≤ a then [] else [b]

/-- The derivative over `{a, b}`, as a function of the list of run lengths: the lengths
`p₁, p₂, …, pᵣ` become the word `cut(p₁) p₂ … pᵣ₋₁ cut(pᵣ)`. One run gives `cut(p₁)`, and the empty
word gives the empty word. -/
def cutEnds (a b : ℕ) : List ℕ → List ℕ
  | [] => []
  | [p] => cut a b p
  | p :: q :: l =>
    cut a b p ++ (q :: l).dropLast ++ cut a b ((q :: l).getLast (List.cons_ne_nil q l))

/-- The derivative `D(w)` of a word over `{a, b}`. -/
def derivative (a b : ℕ) (w : List ℕ) : List ℕ := cutEnds a b (runLengths w)

/-- A word is derivable over `{a, b}` if its letters are `a` and `b`, no run is longer than `b`, and
every run except the first and the last has length `a` or `b`. -/
def IsDerivable (a b : ℕ) (w : List ℕ) : Prop :=
  (∀ x ∈ w, x = a ∨ x = b) ∧ (∀ p ∈ runLengths w, p ≤ b) ∧
    ∀ p ∈ (runLengths w).tail.dropLast, p = a ∨ p = b

/-- A word is smooth over `{a, b}` if it can be derived infinitely often. -/
def IsSmooth (a b : ℕ) (w : List ℕ) : Prop := ∀ n, IsDerivable a b ((derivative a b)^[n] w)

/-- The complexity `p(n)`: the number of smooth words of length `n` over `{a, b}`. -/
noncomputable def complexity (a b n : ℕ) : ℕ := {w : List ℕ | w.length = n ∧ IsSmooth a b w}.ncard

/-- The exponent `ρ = log(a + b) / log((a + b)/2)` of the conjecture. -/
noncomputable def rho (a b : ℕ) : ℝ := Real.log (a + b) / Real.log ((a + b) / 2)

/-- The word whose first letter is `x` and whose runs have the given lengths. The letter after `x` is
`a + b - x`, the other letter of `{a, b}`. -/
def spell (a b : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, r :: l => List.replicate r x ++ spell a b (a + b - x) l

/-- The word `P_q(w)`: its run lengths are `a, w₁, …, wₙ, a`, in this order, and its last run has the
letter `q`. It is written from right to left, starting with the letter `q`. -/
def expand (a b q : ℕ) (w : List ℕ) : List ℕ := (spell a b q (a :: (w.reverse ++ [a]))).reverse

/-- Generation `k` of the tree: the words `P_{q_k} ⋯ P_{q_1}(ε)` with letters `q_1, …, q_k` in
`{a, b}`. -/
def level (a b : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => (level a b k).image (expand a b a) ∪ (level a b k).image (expand a b b)

/-- The words of the tree, of all generations. -/
def tree (a b : ℕ) : Set (List ℕ) := {w | ∃ k, w ∈ level a b k}

/-- The sum of `max(0, n - |w| - 1)` over all words `w` of the tree. The subtraction is that of the
natural numbers, so a negative difference counts as `0`. Only finitely many terms are not `0`; this is
part of the theorem `complexity_bounds`. -/
noncomputable def treeSum (a b n : ℕ) : ℕ := ∑ᶠ w ∈ tree a b, (n - w.length - 1)

/-- The sum of `(|w| + 2)^(-s)` over generation `k` of the tree. -/
noncomputable def powerSum (a b : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  ∑ w ∈ level a b k, ((w.length : ℝ) + 2) ^ (-s)

/-- The limit function `φ(s) = lim (1/k) log powerSum s k`. That the limit exists for `s ≥ 0` is the
theorem `tendsto_phi`. -/
noncomputable def phi (a b : ℕ) (s : ℝ) : ℝ :=
  limUnder atTop fun k : ℕ => Real.log (powerSum a b s k) / k

/-- The number `m = (a + b)/2`. -/
noncomputable def mean (a b : ℕ) : ℝ := (a + b) / 2

/-- The number `κ₀ = (b - a)² / (4 m (b + 1)²)`. -/
noncomputable def kappa (a b : ℕ) : ℝ := ((b : ℝ) - a) ^ 2 / (4 * mean a b * (b + 1) ^ 2)

/-- The number `θ = (m/2) (1 + √(1 - κ₀²))`. -/
noncomputable def theta (a b : ℕ) : ℝ := mean a b / 2 * (1 + √(1 - kappa a b ^ 2))

/-- The number `t = log 2 / log θ`. -/
noncomputable def lowerExponent (a b : ℕ) : ℝ := Real.log 2 / Real.log (theta a b)

/-- The constant `C = 1 / (4 (8 c m²)^t)` with `c = 2a/(m - 1)`. -/
noncomputable def lowerConstant (a b : ℕ) : ℝ :=
  1 / (4 * (8 * (2 * a / (mean a b - 1)) * mean a b ^ 2) ^ lowerExponent a b)

/-! ## The tree and the estimate of Cassaigne and Henry -/

/-- Generation `k` of the tree has `2^k` different words. -/
theorem card_level {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (k : ℕ) : (level a b k).card = 2 ^ k := by
  sorry

/-- **Proposition 3**, the estimate of Cassaigne and Henry, for all integers `1 ≤ a < b`. Only finitely
many words of the tree are shorter than `n`, so `treeSum` is a finite sum, and
`1 + n + treeSum ≤ p(n) ≤ 1 + n + 3 treeSum`. -/
theorem complexity_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (n : ℕ) :
    {w ∈ tree a b | w.length < n}.Finite ∧
      1 + n + treeSum a b n ≤ complexity a b n ∧ complexity a b n ≤ 1 + n + 3 * treeSum a b n := by
  sorry

/-! ## Theorem 1: the exact order -/

/-- **Theorem 1(a).** For odd `a < b` and `s ≥ 0` the limit that defines `φ(s)` exists. -/
theorem tendsto_phi {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k : ℕ => 1 / (k : ℝ) * Real.log (powerSum a b s k)) atTop (𝓝 (phi a b s)) := by
  sorry

/-- **Theorem 1(a).** The function `φ` is continuous and strictly decreasing on `[0, ∞)`, its value at
`0` is `log 2`, and it tends to `-∞`. -/
theorem phi_properties {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ContinuousOn (phi a b) (Set.Ici 0) ∧ StrictAntiOn (phi a b) (Set.Ici 0) ∧
      phi a b 0 = Real.log 2 ∧ Tendsto (phi a b) atTop atBot := by
  sorry

/-- **Theorem 1(a).** There is a unique `d > 0` with `φ(d) = 0`. The theorems below that assume
`0 < d` and `phi a b d = 0` are about this number. -/
theorem existsUnique_zero {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ∃! d : ℝ, 0 < d ∧ phi a b d = 0 := by
  sorry

/-- **Theorem 1(b).** For odd `a < b` the number of smooth words of length `n` has the exact order
`n^(1 + d)`, for all `n ≥ 1`. -/
theorem exact_order {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) {d : ℝ} (hd : 0 < d)
    (h : phi a b d = 0) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (1 + d) ≤ complexity a b n ∧ (complexity a b n : ℝ) ≤ C * (n : ℝ) ^ (1 + d) := by
  sorry

/-- **Theorem 1(c).** The exponent is larger than the exponent `ρ` of the conjecture. -/
theorem rho_lt {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) {d : ℝ} (hd : 0 < d)
    (h : phi a b d = 0) : rho a b < 1 + d := by
  sorry

/-- **Theorem 1(c).** The conjecture `p(n) = Θ(n^ρ)` is false for all odd `a < b`. -/
theorem not_isTheta {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ¬ (fun n : ℕ => (complexity a b n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ rho a b := by
  sorry

/-! ## Theorem 2: an explicit lower bound -/

/-- **Theorem 2.** The number `t` is larger than `Δ = log 2 / log m`. -/
theorem lowerExponent_gt {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    Real.log 2 / Real.log (mean a b) < lowerExponent a b := by
  sorry

/-- **Theorem 2.** For odd `a < b` and every `n ≥ 1`, `p(n) ≥ C n^(1 + t)` with the explicit numbers
`C = lowerConstant a b` and `t = lowerExponent a b`. -/
theorem lower_bound {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    lowerConstant a b * (n : ℝ) ^ (1 + lowerExponent a b) ≤ complexity a b n := by
  sorry

/-- **Theorem 2.** The quotient `p(n) / n^ρ` tends to infinity. -/
theorem tendsto_ratio {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    Tendsto (fun n : ℕ => (complexity a b n : ℝ) / (n : ℝ) ^ rho a b) atTop atTop := by
  sorry

/-- For the alphabet `{1, 3}` the exponent of the conjecture is `2`. -/
theorem rho_one_three : rho 1 3 = 2 := by
  sorry

/-- **Theorem 2** for the alphabet `{1, 3}`: `p(n) ≥ n^2.0025 / 130` for every `n ≥ 1`. -/
theorem lower_bound_one_three {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (2.0025 : ℝ) / 130 ≤ complexity 1 3 n := by
  sorry

end OddSmoothWords
