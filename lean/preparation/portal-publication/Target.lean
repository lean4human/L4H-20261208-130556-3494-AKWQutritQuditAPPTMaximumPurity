import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

open scoped ComplexOrder Matrix

/-- Absolute PPT uses the second-factor partial transpose after every global unitary. -/
def qutritQuditAPPT {n : ℕ} (rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin 3 × Fin n) ℂ,
    Matrix.PosSemidef (fun (p q : Fin 3 × Fin n) =>
      ((U : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ) * rho *
        (U : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ)ᴴ) (p.1, q.2) (q.1, p.2))

/-- The larger of the two inscribed-polytope candidate purities in local dimension three. -/
noncomputable def qutritQuditPurityBound (n : ℕ) : ℝ :=
  max ((3 * (n : ℝ) + 8) / (3 * (n : ℝ) + 2)^2) (3 / (8 * (n : ℝ)))

/-- The computational-basis diagonal state with the prescribed maximizing spectrum. -/
noncomputable def qutritQuditAttainingState (n : ℕ) :
    Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ :=
  Matrix.diagonal fun ij =>
    Complex.ofReal (if n ≤ 8 then
      (if ij.1 = 0 ∧ ij.2.val = 0 then 3 else 1) / (3 * (n : ℝ) + 2)
    else
      (if ij.1 = 0 then 2 else 1) / (4 * (n : ℝ)))

/-- The exact maximum purity and its prescribed attainment in every qutrit–qudit dimension. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (sSup {p : ℝ | ∃ rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
      (rho.PosSemidef ∧ rho.trace = 1) ∧ qutritQuditAPPT rho ∧ (rho * rho).trace.re = p} =
        qutritQuditPurityBound n) ∧
    ∃ rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
      rho = qutritQuditAttainingState n ∧
      (rho.PosSemidef ∧ rho.trace = 1) ∧ qutritQuditAPPT rho ∧
      (rho * rho).trace.re = qutritQuditPurityBound n
