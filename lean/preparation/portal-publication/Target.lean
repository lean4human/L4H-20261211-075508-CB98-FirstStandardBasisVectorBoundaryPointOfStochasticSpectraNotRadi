import Mathlib

/-- A (row-)stochastic real matrix: nonnegative entries, every row sum equal to `1`. -/
def IsStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

/-- Source symbol `SL_1^n`: ordered spectra `x = (x_0, …, x_{n-1})` (eigenvalues listed
with algebraic multiplicity) of stochastic `n × n` real matrices, with `x_0 = 1`. -/
def SL1 (n : ℕ) : Set (Fin n → ℂ) :=
  {x | (∀ k : Fin n, k.val = 0 → x k = 1) ∧
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsStochastic A ∧
      (A.map (algebraMap ℝ ℂ)).charpoly = ∏ k, (Polynomial.X - Polynomial.C (x k))}

/-- `(1, α x_1, …, α x_{n-1})`. -/
def radialScale {n : ℕ} (α : ℝ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun k => if k.val = 0 then 1 else (α : ℂ) * x k

/-- Source: `x ∈ E_n` means `(1, α x_1, …, α x_{n-1}) ∉ SL_1^n` for all `α > 1`. -/
def IsRadExtremal {n : ℕ} (x : Fin n → ℂ) : Prop :=
  ∀ α : ℝ, 1 < α → radialScale α x ∉ SL1 n

/-- The complex affine space `H_n^ℂ = {x ∈ ℂⁿ : x_0 = 1}` with the subspace topology. -/
def HnC (n : ℕ) : Set (Fin n → ℂ) := {x | ∀ k : Fin n, k.val = 0 → x k = 1}

/-- Corollary 6 (Ma–Zhang): `(1,0,…,0) ∈ ∂SL_1^n \ E_n` for `n ≥ 2`, with the boundary taken
in `ℂⁿ` and also relative to `H_n^ℂ`. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let x : Fin n → ℂ := fun k => if k.val = 0 then 1 else 0
    x ∈ frontier (SL1 n) ∧
    (∃ hx : x ∈ HnC n,
      (⟨x, hx⟩ : HnC n) ∈ frontier ((Subtype.val : HnC n → Fin n → ℂ) ⁻¹' SL1 n)) ∧
    ¬ IsRadExtremal x
