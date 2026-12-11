import Mathlib

def wishpool_target_prop : Prop :=
  let block (K : ℕ → ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
    fun i j => K (i.val + 1) (j.val + 1)
  let energy (v : ℕ → ℝ) (n : ℕ) : ℝ :=
    Finset.sum (Finset.Icc 1 n) (fun k => (v k) ^ 2)
  let rowScore (A : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
    Finset.sum (Finset.Icc 1 n) (fun k => abs (c k * A n k)) /
      ((n : ℝ) * Real.sqrt (energy c n * energy (A n) n))
  let scores (A : ℕ → ℕ → ℝ) (coefficientClass : (ℕ → ℝ) → Prop) : Set ℝ :=
    {r | 0 ≤ r ∧ ∃ c : ℕ → ℝ, coefficientClass c ∧
      (∀ n : ℕ, 1 ≤ n → 0 < energy c n * energy (A n) n) ∧
      Filter.Tendsto
        (fun N : ℕ => Finset.sum (Finset.Icc 1 N) (fun n => rowScore A c n))
        Filter.atTop (nhds r)}
  let rationalSeries (c : ℕ → ℝ) : Prop :=
    ∃ a : ℕ → ℚ, a 0 ≠ 0 ∧ ∀ k : ℕ, c k = (a k : ℝ)
  let integerSeries (c : ℕ → ℝ) : Prop :=
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ ∀ k : ℕ, c k = (a k : ℝ)
  let hasExtremum (s : Set ℝ) : Prop :=
    ∃ r : ℝ, IsLeast s r ∨ IsGreatest s r
  ∀ D A : ℕ → ℕ → ℝ,
    (∀ n k : ℕ, 1 ≤ n → n < k → D n k = 0) →
    (∀ n k : ℕ, 1 ≤ n → n < k → A n k = 0) →
    (∀ N : ℕ, block D N * block A N = 1 ∧ block A N * block D N = 1) →
    hasExtremum (scores A rationalSeries) ∧ hasExtremum (scores A integerSeries)
