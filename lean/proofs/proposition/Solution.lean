-- trureturing-ref: 6a8f937d37846efcc7c664305f7b5038f5239c57
import Target
import D5.S3.Quantum.Entanglement.AbsolutePPT.UniformSpectralBound
import D5.S3.Quantum.Entanglement.AbsolutePPT.QutritN3PurityBound

open scoped ComplexOrder Matrix
open Finset Matrix
open D5.S3.Quantum.Entanglement.AbsolutePPT
open QutritPerturbationAttainment QutritSpectralReduction
open UniformSpectralBound.SharedSpectral BoundaryConeDecomposition HalfspaceConeTransfer

-- Add the K1 quadratic form at (7, 6, 3) to the two halfspaces
-- used by the upstream finite cone decomposition.
private noncomputable def thirdRow : Fin 9 → ℝ :=
  ![-42, -63, -81, -72, -54, -33, 3, 45, 94]

private def rayWeights : Fin 33 → ℤ :=
  ![3,45,94,3,10,-36,-18,-1,-27,39,-54,-27,-28,-9,-14,12,28,-11,
    -33,-19,-20,-23,-34,-29,-45,-55,-60,-60,-33,-59,-32,-61,-47]

private def rayNat : Fin 33 → Fin 9 → ℕ := ![
  ![0,0,0,0,0,0,1,0,0],
  ![0,0,0,0,0,0,0,1,0],
  ![0,0,0,0,0,0,0,0,1],
  ![1,0,0,0,0,0,0,1,0],
  ![2,0,0,0,0,0,0,0,1],
  ![0,2,0,0,0,0,0,2,0],
  ![0,1,0,0,0,0,0,1,0],
  ![0,3,0,0,0,0,0,0,2],
  ![0,0,2,0,0,0,0,3,0],
  ![0,0,3,0,0,0,0,0,3],
  ![0,0,0,2,0,0,0,2,0],
  ![0,0,0,1,0,0,0,1,0],
  ![0,0,0,3,0,0,0,0,2],
  ![0,0,0,0,1,0,0,1,0],
  ![0,0,0,0,2,0,0,0,1],
  ![0,0,0,0,0,1,0,1,0],
  ![0,0,0,0,0,2,0,0,1],
  ![1,1,0,0,0,0,0,0,1],
  ![1,0,1,0,0,0,0,2,0],
  ![3,0,1,0,0,0,0,0,2],
  ![1,0,0,1,0,0,0,0,1],
  ![0,1,0,0,1,0,0,0,1],
  ![0,3,0,0,0,1,0,0,2],
  ![0,2,0,0,0,0,1,0,1],
  ![0,0,1,0,1,0,0,2,0],
  ![0,0,1,0,3,0,0,0,2],
  ![0,0,2,0,0,1,0,3,0],
  ![0,0,3,0,0,3,0,0,3],
  ![0,0,1,0,0,0,1,1,0],
  ![0,0,2,0,0,0,3,0,1],
  ![0,0,0,1,1,0,0,0,1],
  ![0,0,0,3,0,1,0,0,2],
  ![0,0,0,2,0,0,1,0,1]]

private theorem natCastCons {n : ℕ} (x : ℕ) (xs : Fin n → ℕ) :
    (fun j => ((Matrix.vecCons x xs j : ℕ) : ℝ)) =
      Matrix.vecCons (x : ℝ) (fun j => (xs j : ℝ)) :=
  Fin.comp_cons Nat.cast x xs

private theorem natCastEmpty :
    (fun j : Fin 0 => ((Matrix.vecEmpty j : ℕ) : ℝ)) = Matrix.vecEmpty :=
  Subsingleton.elim _ _

private theorem rayNat_vector_cast (r : Fin 33) :
    (fun j => (rayNat r j : ℝ)) = rays r := by
  fin_cases r
  · change (fun j => ((![0,0,0,0,0,0,1,0,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,0,0,0,1,0,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,0,0,0,0,1,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,0,0,0,0,1,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,0,0,0,0,0,1] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,0,0,0,0,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![1,0,0,0,0,0,0,1,0] : Fin 9 → ℕ) j : ℝ)) = ![1,0,0,0,0,0,0,1,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![2,0,0,0,0,0,0,0,1] : Fin 9 → ℕ) j : ℝ)) = ![2,0,0,0,0,0,0,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,2,0,0,0,0,0,2,0] : Fin 9 → ℕ) j : ℝ)) = ![0,2,0,0,0,0,0,2,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,1,0,0,0,0,0,1,0] : Fin 9 → ℕ) j : ℝ)) = ![0,1,0,0,0,0,0,1,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,3,0,0,0,0,0,0,2] : Fin 9 → ℕ) j : ℝ)) = ![0,3,0,0,0,0,0,0,2]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,2,0,0,0,0,3,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,2,0,0,0,0,3,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,3,0,0,0,0,0,3] : Fin 9 → ℕ) j : ℝ)) = ![0,0,3,0,0,0,0,0,3]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,2,0,0,0,2,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,2,0,0,0,2,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,1,0,0,0,1,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,1,0,0,0,1,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,3,0,0,0,0,2] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,3,0,0,0,0,2]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,0,1,0,0,1,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,0,1,0,0,1,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,0,2,0,0,0,1] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,0,2,0,0,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,0,0,1,0,1,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,0,0,1,0,1,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,0,0,2,0,0,1] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,0,0,2,0,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![1,1,0,0,0,0,0,0,1] : Fin 9 → ℕ) j : ℝ)) = ![1,1,0,0,0,0,0,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![1,0,1,0,0,0,0,2,0] : Fin 9 → ℕ) j : ℝ)) = ![1,0,1,0,0,0,0,2,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![3,0,1,0,0,0,0,0,2] : Fin 9 → ℕ) j : ℝ)) = ![3,0,1,0,0,0,0,0,2]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![1,0,0,1,0,0,0,0,1] : Fin 9 → ℕ) j : ℝ)) = ![1,0,0,1,0,0,0,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,1,0,0,1,0,0,0,1] : Fin 9 → ℕ) j : ℝ)) = ![0,1,0,0,1,0,0,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,3,0,0,0,1,0,0,2] : Fin 9 → ℕ) j : ℝ)) = ![0,3,0,0,0,1,0,0,2]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,2,0,0,0,0,1,0,1] : Fin 9 → ℕ) j : ℝ)) = ![0,2,0,0,0,0,1,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,1,0,1,0,0,2,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,1,0,1,0,0,2,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,1,0,3,0,0,0,2] : Fin 9 → ℕ) j : ℝ)) = ![0,0,1,0,3,0,0,0,2]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,2,0,0,1,0,3,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,2,0,0,1,0,3,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,3,0,0,3,0,0,3] : Fin 9 → ℕ) j : ℝ)) = ![0,0,3,0,0,3,0,0,3]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,1,0,0,0,1,1,0] : Fin 9 → ℕ) j : ℝ)) = ![0,0,1,0,0,0,1,1,0]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,2,0,0,0,3,0,1] : Fin 9 → ℕ) j : ℝ)) = ![0,0,2,0,0,0,3,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,1,1,0,0,0,1] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,1,1,0,0,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,3,0,1,0,0,2] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,3,0,1,0,0,2]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  · change (fun j => ((![0,0,0,2,0,0,1,0,1] : Fin 9 → ℕ) j : ℝ)) = ![0,0,0,2,0,0,1,0,1]
    simp only [natCastCons, natCastEmpty, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]

private theorem rayNat_cast (r : Fin 33) (j : Fin 9) :
    (rayNat r j : ℝ) = rays r j :=
  congrFun (rayNat_vector_cast r) j

private theorem rayWeights_cast (r : Fin 33) :
    (rayWeights r : ℝ) = ∑ j, rays r j * thirdRow j := by
  fin_cases r <;> norm_num [rayWeights, rays, thirdRow, Fin.sum_univ_succ]

private theorem cone_coefficients (y : Fin 9 → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hL : 0 ≤ ∑ j, y j * firstRow j) (hC : 0 ≤ ∑ j, y j * secondRow j) :
    ∃ x : Fin 33 → ℝ, (∀ r, 0 ≤ x r) ∧ ∑ r, x r • rays r = y := by
  apply finite_cone_transfer _ ?_ ?_ ?_ ?_ y hy hL hC
  · exact ⟨0, fun _ => le_rfl, by simp⟩
  · rintro u v ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨x + z, fun r => add_nonneg (hx r) (hz r), by simp [add_smul, sum_add_distrib]⟩
  · rintro t u ht ⟨x, hx, rfl⟩
    exact ⟨fun r => t * x r, fun r => mul_nonneg ht (hx r), by simp [smul_sum, smul_smul]⟩
  · intro r
    refine ⟨fun j => if j = r then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [ite_smul]

private def positions (d i : ℕ) : Fin 9 → ℕ := ![1,2,i,d-5,d-4,d-3,d-2,d-1,d]

private theorem positions_le (d i : ℕ) (hd : 12 ≤ d) (hi : 3 ≤ i) (hi' : i ≤ d-6) :
    ∀ j, positions d i j ≤ d := by
  intro j
  fin_cases j <;> simp [positions] <;> omega

private def candidateRay (mixed : Bool) (r : Fin 33) (j : Fin 9) : ℕ :=
  if mixed then 11 * rayNat r j + (rayWeights r).toNat * rayNat 17 j else rayNat r j

private def purityNum (n : ℕ) : ℕ := if n ≤ 8 then 3*n+8 else 3
private def purityDen (n : ℕ) : ℕ := if n ≤ 8 then (3*n+2)^2 else 8*n

-- Plateau lengths and heights of the spectrum synthesized from nine gaps.
private def plateauSquare (p x : Fin 9 → ℕ) : ℕ :=
  p 0 * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8)^2 +
  (p 1-p 0) * (x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8)^2 +
  (p 2-p 1) * (x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8)^2 +
  (p 3-p 2) * (x 3 + x 4 + x 5 + x 6 + x 7 + x 8)^2 +
  (p 4-p 3) * (x 4 + x 5 + x 6 + x 7 + x 8)^2 +
  (p 5-p 4) * (x 5 + x 6 + x 7 + x 8)^2 +
  (p 6-p 5) * (x 6 + x 7 + x 8)^2 +
  (p 7-p 6) * (x 7 + x 8)^2 + (p 8-p 7) * (x 8)^2

private theorem plateauSquare_eq (p x : Fin 9 → ℕ) (hp : Monotone p) :
    (plateauSquare p x : ℝ) =
      ∑ j : Fin 9, ∑ k : Fin 9, (x j : ℝ) * x k * (min (p j) (p k) : ℕ) := by
  simp_rw [← hp.map_min]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, show (Fin.succ (1 : Fin 8) : Fin 9) = 2 by decide,
    show (Fin.succ (2 : Fin 8) : Fin 9) = 3 by decide]
  -- Normalize the fixed indices and expand the squares.
  norm_num [plateauSquare, Fin.succ, Fin.reduceFinMk, min_def]
  push_cast [Nat.cast_sub (hp (show (0 : Fin 9) ≤ 1 by decide)),
    Nat.cast_sub (hp (show (1 : Fin 9) ≤ 2 by decide)),
    Nat.cast_sub (hp (show (2 : Fin 9) ≤ 3 by decide)),
    Nat.cast_sub (hp (show (3 : Fin 9) ≤ 4 by decide)),
    Nat.cast_sub (hp (show (4 : Fin 9) ≤ 5 by decide)),
    Nat.cast_sub (hp (show (5 : Fin 9) ≤ 6 by decide)),
    Nat.cast_sub (hp (show (6 : Fin 9) ≤ 7 by decide)),
    Nat.cast_sub (hp (show (7 : Fin 9) ≤ 8 by decide))]
  ring

private def rayCheck (n i : ℕ) (mixed : Bool) (r : Fin 33) : Prop :=
  let p := positions (3*n) i
  let x := candidateRay mixed r
  purityDen n * plateauSquare p x ≤ purityNum n * (∑ j, x j * p j)^2

private instance (n i : ℕ) (mixed : Bool) (r : Fin 33) :
    Decidable (rayCheck n i mixed r) := by unfold rayCheck; infer_instance

private def rayAllowed (mixed : Bool) (r : Fin 33) : Bool :=
  if mixed then decide (0 < rayWeights r) else r != 17

private theorem checkRays4 :
    ∀ (r : Fin 33) (mixed : Bool) (i : Fin 4),
      rayAllowed mixed r = true → rayCheck 4 (3+i.val) mixed r := by
  intro r
  fin_cases r <;> exact (by decide +kernel)

private theorem checkRays5 :
    ∀ (r : Fin 33) (mixed : Bool) (i : Fin 7),
      rayAllowed mixed r = true → rayCheck 5 (3+i.val) mixed r := by
  intro r
  fin_cases r <;> exact (by decide +kernel)

private theorem checkRays6 :
    ∀ (r : Fin 33) (mixed : Bool) (i : Fin 10),
      rayAllowed mixed r = true → rayCheck 6 (3+i.val) mixed r := by
  intro r
  fin_cases r <;> exact (by decide +kernel)

private theorem checkRays7 :
    ∀ (r : Fin 33) (mixed : Bool) (i : Fin 13),
      rayAllowed mixed r = true → rayCheck 7 (3+i.val) mixed r := by
  intro r
  fin_cases r <;> exact (by decide +kernel)

private theorem checkRays8 :
    ∀ (r : Fin 33) (mixed : Bool) (i : Fin 16),
      rayAllowed mixed r = true → rayCheck 8 (3+i.val) mixed r := by
  intro r
  fin_cases r <;> exact (by decide +kernel)

private theorem checkRays9 :
    ∀ (r : Fin 33) (mixed : Bool) (i : Fin 19),
      rayAllowed mixed r = true → rayCheck 9 (3+i.val) mixed r := by
  intro r
  fin_cases r <;> exact (by decide +kernel)

private theorem checkRays10 :
    ∀ (r : Fin 33) (mixed : Bool) (i : Fin 22),
      rayAllowed mixed r = true → rayCheck 10 (3+i.val) mixed r := by
  intro r
  fin_cases r <;> exact (by decide +kernel)

private theorem rayChecks (n : Fin 7) (r : Fin 33) (mixed : Bool)
    (i : Fin (3 * (4+n.val)-8)) :
    rayAllowed mixed r = true → rayCheck (4+n.val) (3+i.val) mixed r := by
  fin_cases n
  · exact checkRays4 r mixed i
  · exact checkRays5 r mixed i
  · exact checkRays6 r mixed i
  · exact checkRays7 r mixed i
  · exact checkRays8 r mixed i
  · exact checkRays9 r mixed i
  · exact checkRays10 r mixed i

private theorem positions_mono (d i : ℕ) (hd : 12 ≤ d) (hi : 3 ≤ i) (hi' : i ≤ d-6) :
    Monotone (positions d i) := by
  intro j k hjk
  fin_cases j <;> fin_cases k
  all_goals norm_num [Fin.le_def] at hjk
  all_goals norm_num [positions, Fin.reduceEq, Fin.reduceFinMk]
  all_goals omega

private theorem candidate_good (n i : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 10)
    (hi : 3 ≤ i) (hi' : i ≤ 3*n-6) (mixed : Bool) (r : Fin 33)
    (hr : rayAllowed mixed r = true) :
    spectralGood (Real.sqrt ((purityNum n : ℝ) / purityDen n))
      (synth (d := 3*n) (positions (3*n) i) (fun j => (candidateRay mixed r j : ℝ))) := by
  let k : Fin 7 := ⟨n-4, by omega⟩
  have hk : 4+k.val = n := by dsimp [k]; omega
  let j : Fin (3*(4+k.val)-8) := ⟨i-3, by rw [hk]; omega⟩
  have hj : 3+j.val = i := by dsimp [j]; omega
  have h := rayChecks k r mixed j hr
  rw [hj, hk] at h
  have hp := positions_le (3*n) i (by omega) hi hi'
  have hp' := positions_mono (3*n) i (by omega) hi hi'
  have hden : (0 : ℝ) < purityDen n := by
    unfold purityDen
    split_ifs <;> positivity
  apply spectralGood_of_square _ _ (Real.sqrt_nonneg _)
  · rw [mass_synth _ hp]
    exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [Real.sq_sqrt (by positivity), mass_synth _ hp, square_synth _ hp,
        ← plateauSquare_eq _ _ hp', div_mul_eq_mul_div, le_div_iff₀ hden]
    unfold rayCheck at h
    exact_mod_cast (show plateauSquare (positions (3*n) i) (candidateRay mixed r) * purityDen n ≤
      purityNum n * (∑ j, candidateRay mixed r j * positions (3*n) i j)^2 by rwa [mul_comm _ (purityDen n)])

private theorem compressed_good (n i : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 10)
    (hi : 3 ≤ i) (hi' : i ≤ 3*n-6) (y : Fin 9 → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hL : 0 ≤ ∑ j, y j * firstRow j) (hC : 0 ≤ ∑ j, y j * secondRow j)
    (hD : 0 ≤ ∑ j, y j * thirdRow j) :
    spectralGood (Real.sqrt ((purityNum n : ℝ) / purityDen n))
      (synth (d := 3*n) (positions (3*n) i) y) := by
  let c := Real.sqrt ((purityNum n : ℝ) / purityDen n)
  let f : (Fin 9 → ℝ) →ₗ[ℝ] (Fin (3*n) → ℝ) := synth (positions (3*n) i)
  let Good := fun z => spectralGood c (f z)
  have hg0 : Good 0 := by simpa [Good, map_zero] using spectralGood_zero (3*n) c
  have hgadd (u v) (hu : Good u) (hv : Good v) : Good (u+v) := by
    change spectralGood c (f (u+v))
    rw [map_add]
    exact spectralGood_add _ _ _ hu hv
  have hgsmul (t : ℝ) (u) (ht : 0 ≤ t) (hu : Good u) : Good (t • u) := by
    change spectralGood c (f (t • u))
    rw [map_smul]
    exact spectralGood_smul _ _ _ ht hu
  obtain ⟨x, hx, rfl⟩ := cone_coefficients y hy hL hC
  have ha : 0 ≤ ∑ r, x r * (rayWeights r : ℝ) := by
    simp_rw [rayWeights_cast, mul_sum]
    rw [sum_comm]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc] using hD
  have h17 : (rayWeights 17 : ℝ) = -11 := by norm_num [rayWeights]
  have hsingle (r : Fin 33) (hr : r ≠ 17) : Good (rays r) := by
    have h := candidate_good n i hn hn' hi hi' false r (by simp [rayAllowed, hr])
    simpa only [candidateRay, Bool.false_eq_true, ↓reduceIte, rayNat_cast] using h
  apply halfspace_transfer Good hg0 hgadd hgsmul rays (fun r => (rayWeights r : ℝ)) x hx ha
  · intro r hr
    apply hsingle
    rintro rfl
    linarith
  · intro r s hr hs
    have hr17 : r ≠ 17 := by rintro rfl; linarith
    by_cases hs17 : s = 17
    · subst s
      have hrInt : 0 < rayWeights r := by exact_mod_cast hr
      have h := candidate_good n i hn hn' hi hi' true r (by simp [rayAllowed, hrInt])
      rw [h17, neg_neg]
      have he : (fun j => (candidateRay true r j : ℝ)) =
          (11 : ℝ) • rays r + (rayWeights r : ℝ) • rays 17 := by
        funext j
        simp only [candidateRay, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, rayNat_cast]
        have hcast : ((rayWeights r).toNat : ℝ) = (rayWeights r : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (le_of_lt hrInt)
        rw [hcast]
      rw [← he]
      exact h
    · exact hgadd _ _ (hgsmul _ _ (neg_nonneg.mpr hs.le) (hsingle r hr17))
        (hgsmul _ _ hr.le (hsingle s hs17))

private theorem finite_spectral_bound (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 10)
    (l : Fin (3*n) → ℝ) (ho : Antitone l) (hnonneg : ∀ i, 0 ≤ l i)
    (ht : ∑ i, l i = 1)
    (hL : extend l 0 + extend l 1 + extend l 2 ≤
      extend l (3*n-6) + extend l (3*n-5) + extend l (3*n-4) +
      extend l (3*n-3) + extend l (3*n-2) + extend l (3*n-1))
    (hC : extend l 0 ≤ extend l (3*n-3) + extend l (3*n-2) + extend l (3*n-1))
    (hD : 0 ≤ 49 * extend l (3*n-1) + 36 * extend l (3*n-3) +
      9 * extend l (3*n-6) + 42 * (extend l (3*n-2) - extend l 0) +
      21 * (extend l (3*n-4) - extend l 1) + 18 * (extend l (3*n-5) - extend l 2)) :
    ∑ i, (l i)^2 ≤ (purityNum n : ℝ) / purityDen n := by
    let d := 3*n
    have hd : 12 ≤ d := by dsimp [d]; omega
    let compressed {d : ℕ} (l : Fin d → ℝ) : Fin 9 → ℝ :=
     ![extend l 0-extend l 1,extend l 1-extend l 2,extend l 2-extend l (d-6),
       extend l (d-6)-extend l (d-5),extend l (d-5)-extend l (d-4),
       extend l (d-4)-extend l (d-3),extend l (d-3)-extend l (d-2),
       extend l (d-2)-extend l (d-1),extend l (d-1)]

    let base {d : ℕ} (l : Fin d → ℝ) : Fin d → ℝ :=
      (extend l 0-extend l 1) • step d 1 + (extend l 1-extend l 2) • step d 2 +
      (extend l (d-6)-extend l (d-5)) • step d (d-5) +
      (extend l (d-5)-extend l (d-4)) • step d (d-4) +
      (extend l (d-4)-extend l (d-3)) • step d (d-3) +
      (extend l (d-3)-extend l (d-2)) • step d (d-2) +
      (extend l (d-2)-extend l (d-1)) • step d (d-1) +
      extend l (d-1) • step d d

    have compressed_nonnegative {d : ℕ} (l : Fin d → ℝ) (hd : 12≤d)
        (ho : Antitone l) (hn : ∀ i,0≤l i) : ∀ j,0≤compressed l j := by
      have he : ∀ a b, a≤b → b<d → extend l b≤extend l a := by
        intro a b hab hb
        simp only [extend,dite_eq_left hb,dite_eq_left (lt_of_le_of_lt hab hb)]
        exact ho hab
      intro j
      fin_cases j <;> simp only [compressed,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
      all_goals first
        | apply sub_nonneg.mpr;apply he <;> omega
        | simp only [extend,dite_eq_left (show d-1<d from by omega)];exact hn _

    have middle_mass {d : ℕ} (l : Fin d → ℝ) (hd : 12≤d) :
        (∑ j ∈ Ico 2 (d-6), (extend l j-extend l (j+1))) = compressed l 2 := by
      rw [gap_telescope l _ _ (by omega)]
      simp [compressed]

    have spectrum_split {d : ℕ} (l : Fin d → ℝ) (hd : 12≤d) :
        l = base l + ∑ j ∈ Ico 2 (d-6), (extend l j-extend l (j+1)) • step d (j+1) := by
      let f : ℕ → (Fin d → ℝ) := fun j => (extend l j-extend l (j+1)) • step d (j+1)
      have he : (∑ j : Fin d, spectralGap l j • step d (j.val+1)) = ∑ j ∈ range d,f j := by
        exact Fin.sum_univ_eq_sum_range f d
      conv_lhs => rw [← gap_reconstruct l,he]
      rw [← Nat.Ico_zero_eq_range]
      rw [← sum_Ico_consecutive f (show 0≤2 from by omega) (show 2≤d from by omega)]
      rw [← sum_Ico_consecutive f (show 2≤d-6 from by omega) (show d-6≤d from by omega)]
      rw [sum_Ico_eq_sum_range f 0 2,sum_Ico_eq_sum_range f (d-6) d]
      rw [show d-(d-6)=6 from by omega]
      simp only [sum_range_succ,sum_range_zero,zero_add,Nat.zero_add,f]
      have hd1 : d-6+1=d-5 := by omega
      have hd2 : d-6+2=d-4 := by omega
      have hd3 : d-6+3=d-3 := by omega
      have hd4 : d-6+4=d-2 := by omega
      have hd5 : d-6+5=d-1 := by omega
      have hd6 : d-6+6=d := by omega
      have ht1 : d-5+1=d-4 := by omega
      have ht2 : d-4+1=d-3 := by omega
      have ht3 : d-3+1=d-2 := by omega
      have ht4 : d-2+1=d-1 := by omega
      have ht5 : d-1+1=d := by omega
      simp only [hd1,hd2,hd3,hd4,hd5,hd6,ht1,ht2,ht3,ht4,ht5,show extend l d=0 from by simp [extend],sub_zero]
      dsimp only [base]
      ext k
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring

    have synth_split {d : ℕ} (l : Fin d → ℝ) (i : ℕ) :
        synth (positions d i) (compressed l) = base l + compressed l 2 • step d i := by
      ext k
      simp [synth,positions,compressed,base,Fin.sum_univ_succ]
      ring
    have hD' : 0 ≤ ∑ j, compressed l j * thirdRow j := by
      simp [compressed, thirdRow, Fin.sum_univ_succ]
      linarith
    have hy := compressed_nonnegative l hd ho hnonneg
    have hL' : 0 ≤ ∑ j,compressed l j*firstRow j := by
      simp [compressed,firstRow,Fin.sum_univ_succ]
      linarith
    have hC' : 0 ≤ ∑ j,compressed l j*secondRow j := by
      simp [compressed,secondRow,Fin.sum_univ_succ]
      linarith
    let c := Real.sqrt ((purityNum n : ℝ) / purityDen n)
    have hg : spectralGood c l := by
      have hm : spectralGood c (base l + ∑ j ∈ Ico 2 (d-6), (extend l j-extend l (j+1)) • step d (j+1)) := by
        apply mixture_transfer (spectralGood c) (spectralGood_zero d c)
          (fun x y hx hy => spectralGood_add c x y hx hy)
          (fun t x ht hx => spectralGood_smul c t x ht hx)
          (Ico 2 (d-6)) (by exact ⟨2,by simp only [mem_Ico];omega⟩)
          (fun j => extend l j-extend l (j+1)) (fun j => step d (j+1)) (base l)
        · intro j hj
          have hjd : j < d := by simp only [mem_Ico] at hj;omega
          exact spectralGap_nonneg l ho hnonneg ⟨j,hjd⟩
        · intro j hj
          have hj0 : 3 ≤ j+1 := by simp only [mem_Ico] at hj;omega
          have hj1 : j+1 ≤ d-6 := by simp only [mem_Ico] at hj;omega
          rw [middle_mass l hd,← synth_split l (j+1)]
          exact compressed_good n (j+1) hn hn' hj0 hj1 (compressed l) hy hL' hC' hD'
      rwa [← spectrum_split l hd] at hm
    have hb := spectralGood_square c l (Real.sqrt_nonneg _) (by rw [ht];norm_num) hg
    dsimp only [c] at hb
    rw [ht,Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (purityNum n : ℝ) / purityDen n)] at hb
    simpa using hb

private theorem finite_density_bound (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 7)
    (rho : Matrix (Fin 3 × Fin (3+k)) (Fin 3 × Fin (3+k)) ℂ)
    (hrho : rho.PosSemidef) (htrace : rho.trace = 1) (happt : APPT rho) :
    (rho*rho).trace.re ≤ (purityNum (3+k) : ℝ) / purityDen (3+k) := by
  obtain ⟨l,ho,hl,ht,h1,_,hpur⟩ := spectral_reduction k rho hrho htrace happt
  rw [hpur]
  apply finite_spectral_bound (3+k) (by omega) (by omega) l ho hl ht
  · have h := h1.dotProduct_mulVec_nonneg (![1,1,1] : Fin 3 → ℝ)
    norm_num [K1, boundaryValues, dotProduct, mulVec, Fin.sum_univ_succ] at h
    simp only [extend, dite_eq_left (show 0 < 3*(3+k) by omega),
      dite_eq_left (show 1 < 3*(3+k) by omega), dite_eq_left (show 2 < 3*(3+k) by omega),
      dite_eq_left (show 3*(3+k)-6 < 3*(3+k) by omega), dite_eq_left (show 3*(3+k)-5 < 3*(3+k) by omega),
      dite_eq_left (show 3*(3+k)-4 < 3*(3+k) by omega), dite_eq_left (show 3*(3+k)-3 < 3*(3+k) by omega),
      dite_eq_left (show 3*(3+k)-2 < 3*(3+k) by omega), dite_eq_left (show 3*(3+k)-1 < 3*(3+k) by omega)]
    have hzero : (0 : Fin (3*(3+k))) = ⟨0, by omega⟩ := by apply Fin.ext; simp
    rw [hzero] at h
    simp only [show 3*(3+k)-6 = 3*k+3 by omega, show 3*(3+k)-5 = 3*k+4 by omega,
      show 3*(3+k)-4 = 3*k+5 by omega, show 3*(3+k)-3 = 3*k+6 by omega,
      show 3*(3+k)-2 = 3*k+7 by omega, show 3*(3+k)-1 = 3*k+8 by omega]
    linarith
  · have h := h1.dotProduct_mulVec_nonneg (![1,1,0] : Fin 3 → ℝ)
    norm_num [K1, boundaryValues, dotProduct, mulVec, Fin.sum_univ_succ] at h
    simp only [extend, dite_eq_left (show 0 < 3*(3+k) by omega),
      dite_eq_left (show 3*(3+k)-3 < 3*(3+k) by omega), dite_eq_left (show 3*(3+k)-2 < 3*(3+k) by omega),
      dite_eq_left (show 3*(3+k)-1 < 3*(3+k) by omega)]
    have hzero : (0 : Fin (3*(3+k))) = ⟨0, by omega⟩ := by apply Fin.ext; simp
    rw [hzero] at h
    simp only [show 3*(3+k)-3 = 3*k+6 by omega,
      show 3*(3+k)-2 = 3*k+7 by omega, show 3*(3+k)-1 = 3*k+8 by omega]
    linarith
  · have h := h1.dotProduct_mulVec_nonneg (![7,6,3] : Fin 3 → ℝ)
    norm_num [K1, boundaryValues, dotProduct, mulVec, Fin.sum_univ_succ] at h
    simp only [extend, dite_eq_left (show 0 < 3*(3+k) by omega),
      dite_eq_left (show 1 < 3*(3+k) by omega), dite_eq_left (show 2 < 3*(3+k) by omega),
      dite_eq_left (show 3*(3+k)-6 < 3*(3+k) by omega), dite_eq_left (show 3*(3+k)-5 < 3*(3+k) by omega),
      dite_eq_left (show 3*(3+k)-4 < 3*(3+k) by omega), dite_eq_left (show 3*(3+k)-3 < 3*(3+k) by omega),
      dite_eq_left (show 3*(3+k)-2 < 3*(3+k) by omega), dite_eq_left (show 3*(3+k)-1 < 3*(3+k) by omega)]
    have hzero : (0 : Fin (3*(3+k))) = ⟨0, by omega⟩ := by apply Fin.ext; simp
    rw [hzero] at h
    simp only [show 3*(3+k)-6 = 3*k+3 by omega, show 3*(3+k)-5 = 3*k+4 by omega,
      show 3*(3+k)-4 = 3*k+5 by omega, show 3*(3+k)-3 = 3*k+6 by omega,
      show 3*(3+k)-2 = 3*k+7 by omega, show 3*(3+k)-1 = 3*k+8 by omega]
    linarith

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ n : ℕ, 3 ≤ n →
    (sSup {p : ℝ | ∃ rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
      (rho.PosSemidef ∧ rho.trace = 1) ∧ APPT rho ∧ (rho*rho).trace.re = p} =
      max ((3*(n : ℝ)+8)/(3*(n : ℝ)+2)^2) (3/(8*(n : ℝ)))) ∧
    ∃ rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
      rho = diagonal (fun ij => ((if n ≤ 8 then
        (if ij.1 = 0 ∧ ij.2.val = 0 then 3 else 1) / (3*(n : ℝ)+2)
        else (if ij.1 = 0 then 2 else 1) / (4*(n : ℝ)) : ℝ) : ℂ)) ∧
      (rho.PosSemidef ∧ rho.trace = 1) ∧ APPT rho ∧ (rho*rho).trace.re =
        max ((3*(n : ℝ)+8)/(3*(n : ℝ)+2)^2) (3/(8*(n : ℝ)))
  have density_bound (n : ℕ) (hn : 3 ≤ n)
      (rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ)
      (hrho : rho.PosSemidef) (htrace : rho.trace = 1) (happt : APPT rho) :
      (rho*rho).trace.re ≤ max ((3*(n : ℝ)+8)/(3*(n : ℝ)+2)^2) (3/(8*(n : ℝ))) := by
    obtain ⟨k,rfl⟩ : ∃ k, n=3+k := ⟨n-3,by omega⟩
    by_cases hk0 : k = 0
    · subst k
      convert QutritN3PurityBound.purity_bound rho hrho htrace happt using 1 <;> norm_num
    by_cases hk : k ≤ 7
    · refine le_trans (finite_density_bound k (by omega) hk rho hrho htrace happt) ?_
      unfold purityNum purityDen
      split_ifs
      · push_cast
        exact le_max_left _ _
      · push_cast
        exact le_max_right _ _
    · obtain ⟨l,ho,hl,ht,h1,_,hpur⟩ := spectral_reduction k rho hrho htrace happt
      rw [hpur]
      exact le_trans (UniformSpectralBound.uniform_spectral_bound k (by omega) l ho hl ht h1)
        (le_max_right _ _)
  -- Attainment and the supremum identification follow the pinned upstream proof.
  have pure_attains (n : ℕ) (hn : 0<n) :
      ∃ rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
        rho = diagonal (fun ij => (((if ij.1 = 0 ∧ ij.2.val = 0 then 3 else 1) /
          (3*(n : ℝ)+2) : ℝ) : ℂ)) ∧
        (rho.PosSemidef ∧ rho.trace=1) ∧ APPT rho ∧
        (rho*rho).trace.re=(3*(n : ℝ)+8)/(3*(n : ℝ)+2)^2 := by
    let v : Fin 3 × Fin n → ℂ := Pi.single (0,⟨0,hn⟩) 1
    have hv : ∑ ij, star (v ij)*v ij=1 := by simp [v,Pi.single_apply]
    obtain ⟨ha,hp,ht,hpur⟩ := pure_attainment n v hv
    refine ⟨rhoPure n v,?_,⟨hp,ht⟩,ha,?_⟩
    · have hindex (ij : Fin 3 × Fin n) : ij = (0,⟨0,hn⟩) ↔ ij.1 = 0 ∧ ij.2.val = 0 := by
        constructor
        · intro h
          subst ij
          exact ⟨rfl,rfl⟩
        · rintro ⟨hi,hj⟩
          exact Prod.ext hi (Fin.ext hj)
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i = (0,⟨0,hn⟩)
        · simp [rhoPure, v, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
            Pi.single_apply, ← hindex, hi]
          push_cast
          ring
        · simp [rhoPure, v, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
            Pi.single_apply, ← hindex, hi]
      · by_cases hi : i = (0,⟨0,hn⟩)
        · have hj : j ≠ (0,⟨0,hn⟩) := by intro h; apply hij; exact hi.trans h.symm
          simp [rhoPure, v, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
            Pi.single_apply, hij, hi, hj, eq_comm]
        · simp [rhoPure, v, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
            Pi.single_apply, hij, hi]
    · simpa only [Complex.ofReal_re] using congrArg Complex.re hpur
  have projection_trace_rank {I : Type} [Fintype I] [DecidableEq I]
      (P : Matrix I I ℂ) (hP : P*P=P) : P.trace=(P.rank : ℂ) := by
    have hlin : IsIdempotentElem P.mulVecLin := by
      rw [← Matrix.toLin'_apply']
      change Matrix.toLin' P ∘ₗ Matrix.toLin' P=Matrix.toLin' P
      rw [← Matrix.toLin'_mul, hP]
    have ht := (LinearMap.IsIdempotentElem.isProj_range _ hlin).trace
    have htrace : LinearMap.trace ℂ (I → ℂ) P.mulVecLin=P.trace := by
      rw [← Matrix.toLin'_apply', LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I),
        LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    rw [htrace] at ht
    exact ht
  have projector_attains (n : ℕ) (hn : 0<n) :
      ∃ rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
        rho = diagonal (fun ij => (((if ij.1 = 0 then 2 else 1) /
          (4*(n : ℝ)) : ℝ) : ℂ)) ∧
        (rho.PosSemidef ∧ rho.trace=1) ∧ APPT rho ∧
        (rho*rho).trace.re=3/(8*(n : ℝ)) := by
    let P : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ :=
      diagonal (fun ij => if ij.1=0 then 1 else 0)
    have hH : P.IsHermitian := by
      ext i j
      by_cases hi : i.1=0 <;> by_cases hij : i=j <;>
        simp [P,diagonal,Matrix.conjTranspose_apply,hi,hij,eq_comm]
    have hP : P*P=P := by
      dsimp only [P]
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i.1=0 <;> simp [hi]
    have htrace : P.trace=(n : ℂ) := by
      dsimp only [P]
      rw [trace_diagonal,Fintype.sum_prod_type]
      simp only [Fin.sum_univ_succ]
      simp
    have hr : P.rank=n := by
      have h := projection_trace_rank P hP
      rw [htrace] at h
      exact_mod_cast h.symm
    obtain ⟨ha,hp,ht,hpur⟩ := projector_attainment n hn P hH hP hr
    refine ⟨rhoProjector n P,?_,⟨hp,ht⟩,ha,?_⟩
    · ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i.1 = 0
        · simp [rhoProjector, P, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.add_apply, Matrix.one_apply, hi]
          push_cast
          ring
        · simp [rhoProjector, P, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.add_apply, Matrix.one_apply, hi]
      · simp [rhoProjector, P, Matrix.diagonal_apply, Matrix.smul_apply,
          Matrix.add_apply, Matrix.one_apply, hij]
    · simpa only [Complex.ofReal_re] using congrArg Complex.re hpur
  intro n hn
  have ha : ∃ rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
      rho = diagonal (fun ij => ((if n ≤ 8 then
        (if ij.1 = 0 ∧ ij.2.val = 0 then 3 else 1) / (3*(n : ℝ)+2)
        else (if ij.1 = 0 then 2 else 1) / (4*(n : ℝ)) : ℝ) : ℂ)) ∧
      (rho.PosSemidef ∧ rho.trace=1) ∧ APPT rho ∧ (rho*rho).trace.re=
        max ((3*(n : ℝ)+8)/(3*(n : ℝ)+2)^2) (3/(8*(n : ℝ))) := by
    by_cases h8 : n ≤ 8
    · have hcmp : 3/(8*(n : ℝ)) ≤ (3*(n : ℝ)+8)/(3*(n : ℝ)+2)^2 := by
        interval_cases n <;> norm_num
      simpa only [ite_eq_left h8, max_eq_left hcmp] using pure_attains n (by omega)
    · have hnR : (9 : ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n from by omega)
      have hp1 : (0 : ℝ)<(3*(n : ℝ)+2)^2 := by positivity
      have hp2 : (0 : ℝ)<8*(n : ℝ) := by positivity
      have hcmp : (3*(n : ℝ)+8)/(3*(n : ℝ)+2)^2 ≤ 3/(8*(n : ℝ)) := by
        apply (div_le_div_iff₀ hp1 hp2).mpr
        nlinarith [sq_nonneg ((n : ℝ)-9)]
      simpa only [ite_eq_right h8, max_eq_right hcmp] using projector_attains n (by omega)
  obtain ⟨rho,hrho,hd,happt,hpur⟩ := ha
  have hattain : ∃ rho : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
      (rho.PosSemidef ∧ rho.trace=1) ∧ APPT rho ∧ (rho*rho).trace.re=
        max ((3*(n : ℝ)+8)/(3*(n : ℝ)+2)^2) (3/(8*(n : ℝ))) :=
    ⟨rho,hd,happt,hpur⟩
  refine ⟨?_,rho,hrho,hd,happt,hpur⟩
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨_,hattain⟩
  · intro p ⟨rho,hd,hp,he⟩
    rw [← he]
    exact density_bound n hn rho hd.1 hd.2 hp
  · intro w hw
    exact ⟨_,hattain,hw⟩
