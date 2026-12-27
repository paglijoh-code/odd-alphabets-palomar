module

public import OddSmoothWords

@[expose] public section

/-!
# Proved solution

The theorems of `Challenge.lean`, with the same statements, proved from the library `OddSmoothWords`.
-/

namespace OddSmoothWords

open Filter Topology Asymptotics

/-! ## The tree and the estimate of Cassaigne and Henry -/

/-- Generation `k` of the tree has `2^k` different words. -/
theorem card_level {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (k : ℕ) : (level a b k).card = 2 ^ k :=
  Internal.card_level ha hab k

/-- **Proposition 3**, the estimate of Cassaigne and Henry, for all integers `1 ≤ a < b`. Only finitely
many words of the tree are shorter than `n`, so `treeSum` is a finite sum, and
`1 + n + treeSum ≤ p(n) ≤ 1 + n + 3 treeSum`. -/
theorem complexity_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (n : ℕ) :
    {w ∈ tree a b | w.length < n}.Finite ∧
      1 + n + treeSum a b n ≤ complexity a b n ∧ complexity a b n ≤ 1 + n + 3 * treeSum a b n :=
  Internal.complexity_bounds ha hab n

/-! ## Theorem 1: the exact order -/

/-- **Theorem 1(a).** For odd `a < b` and `s ≥ 0` the limit that defines `φ(s)` exists. -/
theorem tendsto_phi {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k : ℕ => 1 / (k : ℝ) * Real.log (powerSum a b s k)) atTop (𝓝 (phi a b s)) :=
  Internal.tendsto_phi ha hb hab hs

/-- **Theorem 1(a).** The function `φ` is continuous and strictly decreasing on `[0, ∞)`, its value at
`0` is `log 2`, and it tends to `-∞`. -/
theorem phi_properties {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ContinuousOn (phi a b) (Set.Ici 0) ∧ StrictAntiOn (phi a b) (Set.Ici 0) ∧
      phi a b 0 = Real.log 2 ∧ Tendsto (phi a b) atTop atBot :=
  Internal.phi_properties ha hb hab

/-- **Theorem 1(a).** There is a unique `d > 0` with `φ(d) = 0`. The theorems below that assume
`0 < d` and `phi a b d = 0` are about this number. -/
theorem existsUnique_zero {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ∃! d : ℝ, 0 < d ∧ phi a b d = 0 :=
  Internal.existsUnique_zero ha hb hab

/-- **Theorem 1(b).** For odd `a < b` the number of smooth words of length `n` has the exact order
`n^(1 + d)`, for all `n ≥ 1`. -/
theorem exact_order {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) {d : ℝ} (hd : 0 < d)
    (h : phi a b d = 0) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (1 + d) ≤ complexity a b n ∧ (complexity a b n : ℝ) ≤ C * (n : ℝ) ^ (1 + d) :=
  Internal.exact_order ha hb hab hd h

/-- **Theorem 1(c).** The exponent is larger than the exponent `ρ` of the conjecture. -/
theorem rho_lt {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) {d : ℝ} (hd : 0 < d)
    (h : phi a b d = 0) : rho a b < 1 + d :=
  Internal.rho_lt ha hb hab hd h

/-- **Theorem 1(c).** The conjecture `p(n) = Θ(n^ρ)` is false for all odd `a < b`. -/
theorem not_isTheta {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    ¬ (fun n : ℕ => (complexity a b n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ rho a b :=
  Internal.not_isTheta ha hb hab

/-! ## Theorem 2: an explicit lower bound -/

/-- **Theorem 2.** The number `t` is larger than `Δ = log 2 / log m`. -/
theorem lowerExponent_gt {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    Real.log 2 / Real.log (mean a b) < lowerExponent a b :=
  Internal.lowerExponent_gt ha hb hab

/-- **Theorem 2.** For odd `a < b` and every `n ≥ 1`, `p(n) ≥ C n^(1 + t)` with the explicit numbers
`C = lowerConstant a b` and `t = lowerExponent a b`. -/
theorem lower_bound {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    lowerConstant a b * (n : ℝ) ^ (1 + lowerExponent a b) ≤ complexity a b n :=
  Internal.lower_bound ha hb hab hn

/-- **Theorem 2.** The quotient `p(n) / n^ρ` tends to infinity. -/
theorem tendsto_ratio {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    Tendsto (fun n : ℕ => (complexity a b n : ℝ) / (n : ℝ) ^ rho a b) atTop atTop :=
  Internal.tendsto_ratio ha hb hab

/-- For the alphabet `{1, 3}` the exponent of the conjecture is `2`. -/
theorem rho_one_three : rho 1 3 = 2 :=
  Internal.rho_one_three

/-- **Theorem 2** for the alphabet `{1, 3}`: `p(n) ≥ n^2.0025 / 130` for every `n ≥ 1`. -/
theorem lower_bound_one_three {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (2.0025 : ℝ) / 130 ≤ complexity 1 3 n :=
  Internal.lower_bound_one_three hn

end OddSmoothWords
