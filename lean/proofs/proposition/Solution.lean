import Target

open Filter Topology

def Schmidt.block (A : ℕ → ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => A (i.val + 1) (j.val + 1)

def Schmidt.direction (n k : ℕ) : ℝ := if n = 2 ∧ k = 1 then 1 else 0

def Schmidt.kernel (t : ℝ) (n k : ℕ) : ℝ := (if n = k then 1 else 0) + t * Schmidt.direction n k

theorem Schmidt.triangular (t : ℝ) (n k : ℕ) (_ : 1 ≤ n) (h : n < k) :
    Schmidt.kernel t n k = 0 := by
  unfold Schmidt.kernel Schmidt.direction
  have hnk : ¬ (n = 2 ∧ k = 1) := by omega
  simp [h.ne, hnk]

theorem Schmidt.inverse (N : ℕ) :
    Schmidt.block (Schmidt.kernel 2) N * Schmidt.block (Schmidt.kernel (-2)) N = 1 ∧
    Schmidt.block (Schmidt.kernel (-2)) N * Schmidt.block (Schmidt.kernel 2) N = 1 := by
  let E := Schmidt.block Schmidt.direction N
  have hblock (t : ℝ) : Schmidt.block (Schmidt.kernel t) N = 1 + t • E := by
    ext i j
    simp [Schmidt.block, Schmidt.kernel, E, Matrix.one_apply, Fin.ext_iff]
  have hE : E * E = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [E, Schmidt.block, Schmidt.direction]
    split <;> split <;> simp_all
  rw [hblock, hblock]
  simp [add_mul, mul_add, hE, add_assoc]

def Schmidt.energy (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (c k) ^ 2

noncomputable def Schmidt.row (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, |c k * Schmidt.kernel (-2) n k|) /
    ((n : ℝ) * Real.sqrt (Schmidt.energy c n * Schmidt.energy (Schmidt.kernel (-2) n) n))

noncomputable def Schmidt.prefixScore (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Schmidt.row c n

def Schmidt.scores (C : (ℕ → ℝ) → Prop) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ c : ℕ → ℝ, C c ∧
    (∀ n : ℕ, 1 ≤ n → 0 < Schmidt.energy c n * Schmidt.energy (Schmidt.kernel (-2) n) n) ∧
    Tendsto (Schmidt.prefixScore c) atTop (𝓝 r)}

theorem Schmidt.energy_pos {c : ℕ → ℝ} (hc : c 1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < Schmidt.energy c n := by
  have h₁ : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  exact (sq_pos_of_ne_zero hc).trans_le (Finset.single_le_sum (fun k _ => sq_nonneg (c k)) h₁)

theorem Schmidt.kernel_row {n k : ℕ} (hn : n ≠ 2) :
    Schmidt.kernel (-2) n k = if n = k then 1 else 0 := by
  simp [Schmidt.kernel, Schmidt.direction, hn]

theorem Schmidt.energy_kernel {n : ℕ} (hn : 1 ≤ n) :
    Schmidt.energy (Schmidt.kernel (-2) n) n = if n = 2 then 5 else 1 := by
  by_cases ht : n = 2
  · subst n
    have h : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    norm_num [Schmidt.energy, h, Schmidt.kernel, Schmidt.direction]
  · rw [ite_eq_right ht]
    unfold Schmidt.energy
    trans (Schmidt.kernel (-2) n n) ^ 2
    · refine Finset.sum_eq_single n (fun k _ hk => ?_) (fun h => ?_)
      · simp [Schmidt.kernel_row ht, Ne.symm hk]
      · exact (h (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).elim
    · simp [Schmidt.kernel_row ht]

theorem Schmidt.domain (c : ℕ → ℝ) :
    (∀ n : ℕ, 1 ≤ n → 0 < Schmidt.energy c n * Schmidt.energy (Schmidt.kernel (-2) n) n) ↔
      c 1 ≠ 0 := by
  constructor
  · intro h hz
    have h₁ := h 1 le_rfl
    simp [Schmidt.energy, hz] at h₁
  · intro hc n hn
    refine mul_pos (Schmidt.energy_pos hc hn) ?_
    rw [Schmidt.energy_kernel hn]
    split <;> norm_num

theorem Schmidt.row_diag (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (h₂ : n ≠ 2) :
    Schmidt.row c n = |c n| / ((n : ℝ) * Real.sqrt (Schmidt.energy c n)) := by
  unfold Schmidt.row
  rw [Schmidt.energy_kernel hn, ite_eq_right h₂, mul_one]
  congr 1
  trans |c n * Schmidt.kernel (-2) n n|
  · refine Finset.sum_eq_single n (fun k _ hk => ?_) (fun h => ?_)
    · simp [Schmidt.kernel_row h₂, Ne.symm hk]
    · exact (h (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).elim
  · simp [Schmidt.kernel_row h₂]

theorem Schmidt.row_one {c : ℕ → ℝ} (hc : c 1 ≠ 0) : Schmidt.row c 1 = 1 := by
  rw [Schmidt.row_diag c (by decide) (by decide)]
  simpa [Schmidt.energy, Real.sqrt_sq_eq_abs] using div_self (abs_ne_zero.mpr hc)

theorem Schmidt.row_two (c : ℕ → ℝ) :
    Schmidt.row c 2 = (2 * |c 1| + |c 2|) / (2 * (Real.sqrt 5 *
      Real.sqrt (|c 1| ^ 2 + |c 2| ^ 2))) := by
  have h : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  unfold Schmidt.row
  rw [Schmidt.energy_kernel (by decide : 1 ≤ (2 : ℕ))]
  norm_num [Schmidt.energy, h, Schmidt.kernel, Schmidt.direction, abs_mul, sq_abs]
  rw [mul_comm |c 1| 2, mul_comm (Real.sqrt (c 1 ^ 2 + c 2 ^ 2)) (Real.sqrt 5)]

theorem Schmidt.row_nonneg (c : ℕ → ℝ) (n : ℕ) : 0 ≤ Schmidt.row c n := by
  unfold Schmidt.row
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

noncomputable def Schmidt.lower : ℝ := 1 + 1 / (2 * Real.sqrt 5)

theorem Schmidt.row_two_lower {c : ℕ → ℝ} (hc : c 1 ≠ 0) :
    1 / (2 * Real.sqrt 5) < Schmidt.row c 2 := by
  have hp : 0 < |c 1| := abs_pos.mpr hc
  have hb := abs_nonneg (c 2)
  have hs : 0 < Real.sqrt (|c 1| ^ 2 + |c 2| ^ 2) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ |c 1| ^ 2 + |c 2| ^ 2 by positivity)
  have hdiff : 0 < (2 * |c 1| + |c 2|) ^ 2 -
      (Real.sqrt (|c 1| ^ 2 + |c 2| ^ 2)) ^ 2 := by
    nlinarith [sq_pos_of_pos hp, mul_nonneg hp.le hb]
  have hl : Real.sqrt (|c 1| ^ 2 + |c 2| ^ 2) < 2 * |c 1| + |c 2| := by
    by_contra! hh
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |c 1| + |c 2|) hh 2]
  rw [Schmidt.row_two, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hf := mul_lt_mul_of_pos_right hl (show 0 < 2 * Real.sqrt 5 by positivity)
  linarith only [hf]

theorem Schmidt.strict_lower {C : (ℕ → ℝ) → Prop} {r : ℝ} (hr : r ∈ Schmidt.scores C) :
    Schmidt.lower < r := by
  rcases hr with ⟨_, c, _, hdom, hlim⟩
  have hc := (Schmidt.domain c).mp hdom
  have hr2 := Schmidt.row_two_lower hc
  have hpartial : Schmidt.prefixScore c 2 ≤ r := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN)
      (fun n _ _ => Schmidt.row_nonneg c n)
  have h : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  simp [Schmidt.prefixScore, h, Schmidt.row_one hc] at hpartial
  exact (add_lt_add_right hr2 1).trans_le hpartial

theorem Schmidt.finite_score {C : (ℕ → ℝ) → Prop} {c : ℕ → ℝ} {N : ℕ}
    (hC : C c) (hc : c 1 ≠ 0) (hN : 2 ≤ N) (hzero : ∀ n > N, c n = 0) :
    Schmidt.prefixScore c N ∈ Schmidt.scores C := by
  refine ⟨Finset.sum_nonneg (fun n _ => Schmidt.row_nonneg c n), c, hC,
    (Schmidt.domain c).mpr hc, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) ?_
  intro n hn hnot
  have hpos := (Finset.mem_Icc.mp hn).1
  have hgt : N < n := by simpa [Finset.mem_Icc, hpos] using hnot
  rw [Schmidt.row_diag c hpos (by omega), hzero n hgt, abs_zero, zero_div]

def Schmidt.closeCoeff (T k : ℕ) : ℤ :=
  if k = 2 then (T : ℤ) + 1 else if k ≤ 1 then 1 else 0

theorem Schmidt.close_scores {C : (ℕ → ℝ) → Prop}
    (hC : ∀ a : ℕ → ℤ, a 0 = 1 → C (fun k => (a k : ℝ))) :
    ∀ T : ℕ, 1 + (2 + ((T : ℝ) + 1)) /
      (2 * (Real.sqrt 5 * Real.sqrt (1 + ((T : ℝ) + 1) ^ 2))) ∈ Schmidt.scores C := by
  intro T
  let c (k : ℕ) : ℝ := Schmidt.closeCoeff T k
  have hc : c 1 = 1 := by norm_num [c, Schmidt.closeCoeff]
  have hc' : c 1 ≠ 0 := by simp [hc]
  have hC' : C c := hC _ (by norm_num [Schmidt.closeCoeff])
  have hfin := Schmidt.finite_score hC' hc' (le_refl 2)
    (fun n hn => by simp [c, Schmidt.closeCoeff, show n ≠ 2 by omega, show ¬ n ≤ 1 by omega])
  have h : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  simp only [Schmidt.prefixScore, h, Finset.sum_insert (by decide : (1 : ℕ) ∉ {2}),
    Finset.sum_singleton, Schmidt.row_one hc', Schmidt.row_two, hc] at hfin
  simpa [c, Schmidt.closeCoeff,
    abs_of_nonneg (show (0 : ℝ) ≤ (T : ℝ) + 1 by positivity)] using hfin

theorem Schmidt.close_limit :
    Tendsto (fun T : ℕ => 1 + (2 + ((T : ℝ) + 1)) /
      (2 * (Real.sqrt 5 * Real.sqrt (1 + ((T : ℝ) + 1) ^ 2)))) atTop (𝓝 Schmidt.lower) := by
  have hinv : Tendsto (fun T : ℕ => ((T : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℕ => (T : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp ht
  have hnum : Tendsto (fun T : ℕ => 1 + 2 * ((T : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul 2).const_add 1
  have hden : Tendsto (fun T : ℕ => 2 * (Real.sqrt 5 *
      Real.sqrt (1 + (((T : ℝ) + 1)⁻¹) ^ 2))) atTop (𝓝 (2 * Real.sqrt 5)) := by
    simpa using (((hinv.pow 2).const_add 1).sqrt.const_mul (Real.sqrt 5)).const_mul 2
  unfold Schmidt.lower
  refine ((hnum.div hden (by positivity)).const_add 1).congr' ?_
  filter_upwards with T
  let t : ℝ := (T : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  change 1 + (1 + 2 * t⁻¹) / (2 * (Real.sqrt 5 * Real.sqrt (1 + t⁻¹ ^ 2))) =
    1 + (2 + t) / (2 * (Real.sqrt 5 * Real.sqrt (1 + t ^ 2)))
  have hs : Real.sqrt (1 + t ^ 2) = t * Real.sqrt (1 + t⁻¹ ^ 2) := by
    calc
      Real.sqrt (1 + t ^ 2) = Real.sqrt (t ^ 2 * (1 + t⁻¹ ^ 2)) := by
        congr 1
        field_simp [ht.ne']
        ring
      _ = t * Real.sqrt (1 + t⁻¹ ^ 2) := by rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [hs]
  have hp : 0 < Real.sqrt (1 + t⁻¹ ^ 2) := by positivity
  field_simp [ht.ne', hp.ne', (show (Real.sqrt 5) ≠ 0 by positivity)]
  ring

def Schmidt.largeCoeff (N k : ℕ) : ℤ := if k ≤ N then (2 : ℤ) ^ k else 0

theorem Schmidt.geometric_energy (n : ℕ) :
    Schmidt.energy (fun k => (2 : ℝ) ^ k) n ≤ 2 * ((2 : ℝ) ^ n) ^ 2 := by
  induction n with
  | zero => norm_num [Schmidt.energy]
  | succ n ih =>
    unfold Schmidt.energy at *
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1),
      Finset.sum_insert (by simp)]
    change ((2 : ℝ) ^ (n + 1)) ^ 2 + (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k) ^ 2) ≤
      2 * ((2 : ℝ) ^ (n + 1)) ^ 2
    rw [pow_succ (2 : ℝ) n]
    nlinarith [sq_nonneg ((2 : ℝ) ^ n)]

theorem Schmidt.large_score {C : (ℕ → ℝ) → Prop}
    (hC : ∀ a : ℕ → ℤ, a 0 = 1 → C (fun k => (a k : ℝ))) (N : ℕ) (hN : 2 ≤ N) :
    ∃ r ∈ Schmidt.scores C, (harmonic N : ℝ) / 3 ≤ r := by
  let c (k : ℕ) : ℝ := Schmidt.largeCoeff N k
  have hcoeff (k : ℕ) (hk : k ≤ N) : c k = (2 : ℝ) ^ k := by
    simp [c, Schmidt.largeCoeff, hk]
  have hc : c 1 ≠ 0 := by
    rw [hcoeff 1 (by omega)]
    norm_num
  have hC' : C c := hC _ (by simp [Schmidt.largeCoeff])
  refine ⟨Schmidt.prefixScore c N, Schmidt.finite_score hC' hc hN ?_, ?_⟩
  · intro k hk
    simp [c, Schmidt.largeCoeff, not_le.mpr hk]
  · rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro n hn
    simp only [Rat.cast_inv, Rat.cast_natCast]
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    by_cases h1 : n = 1
    · subst n
      rw [Schmidt.row_one hc]
      norm_num
    by_cases h2 : n = 2
    · subst n
      have h := Schmidt.row_two_lower hc
      have hs : Real.sqrt 5 < 3 := by
        have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
        nlinarith [Real.sqrt_nonneg 5]
      have hlt : (2 : ℝ)⁻¹ / 3 < 1 / (2 * Real.sqrt 5) := by
        rw [inv_eq_one_div, div_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      exact hlt.le.trans h.le
    rw [Schmidt.row_diag c hpos h2, hcoeff n hle, abs_of_nonneg (by positivity)]
    have henergy : Schmidt.energy c n = Schmidt.energy (fun k => (2 : ℝ) ^ k) n := by
      unfold Schmidt.energy
      apply Finset.sum_congr rfl
      intro k hk
      rw [hcoeff k ((Finset.mem_Icc.mp hk).2.trans hle)]
    have hbound : Real.sqrt (Schmidt.energy c n) ≤ 3 * (2 : ℝ) ^ n := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      rw [henergy]
      nlinarith [Schmidt.geometric_energy n, sq_nonneg ((2 : ℝ) ^ n)]
    rw [inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity)
      (mul_pos hnR (Real.sqrt_pos_of_pos (Schmidt.energy_pos hc hpos)))]
    nlinarith [mul_le_mul_of_nonneg_left hbound hnR.le]

theorem Schmidt.no_extremum {C : (ℕ → ℝ) → Prop}
    (hC : ∀ a : ℕ → ℤ, a 0 = 1 → C (fun k => (a k : ℝ))) :
    ¬ ∃ r, IsLeast (Schmidt.scores C) r ∨ IsGreatest (Schmidt.scores C) r := by
  rintro ⟨r, hmin | hmax⟩
  · have hr := Schmidt.strict_lower hmin.1
    exact hr.not_ge (ge_of_tendsto' Schmidt.close_limit (fun T => hmin.2 (Schmidt.close_scores hC T)))
  · have ht : Tendsto (fun N : ℕ => (harmonic N : ℝ) / 3) atTop atTop := by
      apply Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 3)
      apply tendsto_atTop_mono (fun N => log_add_one_le_harmonic N)
      apply Real.tendsto_log_atTop.comp
      have ht' : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      simpa only [Nat.cast_add, Nat.cast_one] using ht'
    obtain ⟨N, hn, hr⟩ := ((eventually_ge_atTop (2 : ℕ)).and ((tendsto_atTop.1 ht) (r + 1))).exists
    obtain ⟨s, hs, hle⟩ := Schmidt.large_score hC N hn
    have hsr := hmax.2 hs
    linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hc : ∀ a : ℕ → ℤ, a 0 = 1 →
      ∃ v : ℕ → ℤ, v 0 = 1 ∧ ∀ k : ℕ, (a k : ℝ) = (v k : ℝ) :=
    fun a ha => ⟨a, ha, fun _ => rfl⟩
  exact Schmidt.no_extremum hc (h (Schmidt.kernel 2) (Schmidt.kernel (-2))
    (Schmidt.triangular 2) (Schmidt.triangular (-2)) Schmidt.inverse).2
