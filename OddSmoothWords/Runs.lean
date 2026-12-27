module

public import Mathlib

@[expose] public section

/-!
# The run lengths of a word of Booleans

In the internal files a letter is a Boolean: `true` is the larger letter `b`, and `false` is `a`.
`rl w` is the list of the run lengths of `w`.
-/

namespace OddSmoothWords.Internal

/-- The sign of a letter. -/
def eps (b : Bool) : ℤ := if b then 1 else -1

lemma eps_not (b : Bool) : eps (!b) = - eps b := by cases b <;> simp [eps]

open List

/-- `bump r` adds one to the first entry (`[1]` for the empty list). -/
def bump : List ℕ → List ℕ
  | [] => [1]
  | n :: r => (n + 1) :: r

/-- Run lengths of a word, in order. -/
def rl : List Bool → List ℕ
  | [] => []
  | a :: w => match w with
    | [] => [1]
    | b :: _ => if a = b then bump (rl w) else 1 :: rl w

lemma rl_cons (a : Bool) (w : List Bool) :
    rl (a :: w) = if w.head? = some a then bump (rl w) else 1 :: rl w := by
  cases w with
  | nil => rfl
  | cons b t =>
    simp only [rl, head?_cons, Option.some.injEq]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

lemma rl_head (a : Bool) (w : List Bool) : ∃ n r, rl (a :: w) = n :: r ∧ 1 ≤ n := by
  induction w generalizing a with
  | nil => exact ⟨1, [], rfl, le_rfl⟩
  | cons b t ih =>
    obtain ⟨n, r, hr, hn⟩ := ih b
    rw [rl_cons]; simp only [head?_cons, Option.some.injEq]
    split_ifs
    · rw [hr]; exact ⟨n + 1, r, rfl, by omega⟩
    · exact ⟨1, _, rfl, le_rfl⟩

/-- `bump` at the last entry. -/
def bumpL (r : List ℕ) : List ℕ := (bump r.reverse).reverse

lemma bump_bumpL (r : List ℕ) : bump (bumpL r) = bumpL (bump r) := by
  rcases r with _ | ⟨n, r⟩
  · rfl
  · rcases r.eq_nil_or_concat with rfl | ⟨m, k, rfl⟩
    · rfl
    · simp [bumpL, bump]

lemma bump_append {r : List ℕ} (h : r ≠ []) (s : List ℕ) : bump (r ++ s) = bump r ++ s := by
  rcases r with _ | ⟨n, r⟩
  · exact absurd rfl h
  · rfl

lemma bumpL_cons {r : List ℕ} (h : r ≠ []) (n : ℕ) : bumpL (n :: r) = n :: bumpL r := by
  unfold bumpL
  rw [reverse_cons, bump_append (by simpa using h)]; simp

lemma rl_ne_nil {w : List Bool} (h : w ≠ []) : rl w ≠ [] := by
  rcases w with _ | ⟨a, w⟩
  · exact absurd rfl h
  · obtain ⟨n, r, hr, -⟩ := rl_head a w; rw [hr]; simp

lemma rl_snoc (w : List Bool) (a : Bool) :
    rl (w ++ [a]) = if w.getLast? = some a then bumpL (rl w) else rl w ++ [1] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases w with _ | ⟨y, w⟩
    · by_cases h : a = x
      · subst h; simp [rl, bumpL, bump]
      · simp [rl, Ne.symm h]
    · rw [cons_append, rl_cons, ih, rl_cons x]
      have hne : rl (y :: w) ≠ [] := rl_ne_nil (by simp)
      simp only [cons_append, head?_cons, getLast?_cons_cons, Option.some.injEq]
      by_cases hl : (y :: w).getLast? = some a
      · simp only [hl, ↓reduceIte]
        by_cases hy : y = x
        · simp only [hy, ↓reduceIte, bump_bumpL]
        · simp only [hy, ↓reduceIte, bumpL_cons hne]
      · simp only [hl, ↓reduceIte]
        by_cases hy : y = x
        · subst hy; simp only [↓reduceIte, bump_append hne]
        · simp only [hy, ↓reduceIte, cons_append]

lemma rl_reverse (w : List Bool) : rl w.reverse = (rl w).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [reverse_cons, rl_snoc, rl_cons, getLast?_reverse, ih]
    split_ifs <;> simp [bumpL]

lemma rl_rep_append (b : Bool) (y : List Bool) (hy : y.head? ≠ some b) :
    ∀ n, 1 ≤ n → rl (replicate n b ++ y) = n :: rl y
  | 1, _ => by rw [replicate_one, singleton_append, rl_cons]; simp only [hy, ↓reduceIte]
  | n + 2, _ => by
    rw [replicate_succ, cons_append, rl_cons, rl_rep_append b y hy (n + 1) (by omega)]
    simp [bump, replicate_succ]

end OddSmoothWords.Internal
