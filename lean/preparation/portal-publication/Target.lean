import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p : ℝ), 0 < p → p ≤ 2 →
    ∀ (n : ℕ) (a b c : Matrix (Fin n) (Fin n) ℂ),
      let schattenPower (x : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
        Finset.univ.sum fun i : Fin n =>
          Real.rpow
            (Real.sqrt
              ((Matrix.isHermitian_mul_conjTranspose_self (Matrix.conjTranspose x)).eigenvalues i))
            p
      (Real.rpow 3 (p - 1) + 1) / Real.rpow 2 p *
          (schattenPower (a + b) + schattenPower (b + c) + schattenPower (c + a)) ≤
        schattenPower (a + b + c) + schattenPower a + schattenPower b + schattenPower c
