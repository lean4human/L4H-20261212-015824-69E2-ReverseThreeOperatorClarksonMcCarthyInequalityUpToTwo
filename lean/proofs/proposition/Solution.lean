import Target

open Matrix

private noncomputable def ReverseClarkson.power (x : Matrix (Fin 1) (Fin 1) ℂ) : ℝ :=
  Finset.univ.sum fun i : Fin 1 =>
    Real.rpow (Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self
      (Matrix.conjTranspose x)).eigenvalues i)) (1 / 2)

private theorem ReverseClarkson.eigenvalue (x : Matrix (Fin 1) (Fin 1) ℂ) :
    ((Matrix.isHermitian_mul_conjTranspose_self (Matrix.conjTranspose x)).eigenvalues 0 : ℂ)
      = star (x 0 0) * x 0 0 := by
  have h := (Matrix.isHermitian_mul_conjTranspose_self x.conjTranspose).trace_eq_sum_eigenvalues
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_one] using h.symm

private theorem ReverseClarkson.power_zero : ReverseClarkson.power 0 = 0 := by
  unfold ReverseClarkson.power
  rw [Fin.sum_univ_one]
  have he := congrArg Complex.re (ReverseClarkson.eigenvalue 0)
  simp only [Complex.ofReal_re, Matrix.zero_apply, star_zero, mul_zero, Complex.zero_re] at he
  rw [he, Real.sqrt_zero]
  exact Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)

private theorem ReverseClarkson.power_one : ReverseClarkson.power 1 = 1 := by
  unfold ReverseClarkson.power
  rw [Fin.sum_univ_one]
  have he := congrArg Complex.re (ReverseClarkson.eigenvalue 1)
  simp at he
  simp [he]

private theorem ReverseClarkson.power_neg_one : ReverseClarkson.power (-1) = 1 := by
  unfold ReverseClarkson.power
  rw [Fin.sum_univ_one]
  have he := congrArg Complex.re (ReverseClarkson.eigenvalue (-1))
  simp at he
  simp [he]

private theorem ReverseClarkson.factor :
    1 < (Real.rpow 3 ((1 / 2 : ℝ) - 1) + 1) / Real.rpow 2 (1 / 2) := by
  change 1 < ((3 : ℝ) ^ ((1 / 2 : ℝ) - 1) + 1) / (2 : ℝ) ^ (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hs₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs₃ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hbound₂ : Real.sqrt 2 < 3 / 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
  have hbound₃ : Real.sqrt 3 < 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
  have hinv : (1 / 2 : ℝ) < (Real.sqrt 3)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hs₃).2 (by linarith)
  exact (lt_div_iff₀ hs₂).2 (by linarith)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hh := h (1 / 2) (by norm_num) (by norm_num) 1 1 (-1) 0
  change (Real.rpow 3 ((1 / 2 : ℝ) - 1) + 1) / Real.rpow 2 (1 / 2) *
    (ReverseClarkson.power (1 + -1) + ReverseClarkson.power (-1 + 0) +
      ReverseClarkson.power (0 + 1)) ≤
    ReverseClarkson.power (1 + -1 + 0) + ReverseClarkson.power 1 +
      ReverseClarkson.power (-1) + ReverseClarkson.power 0 at hh
  simp only [add_neg_cancel, add_zero, zero_add, ReverseClarkson.power_zero,
    ReverseClarkson.power_one, ReverseClarkson.power_neg_one] at hh
  linarith [ReverseClarkson.factor]
