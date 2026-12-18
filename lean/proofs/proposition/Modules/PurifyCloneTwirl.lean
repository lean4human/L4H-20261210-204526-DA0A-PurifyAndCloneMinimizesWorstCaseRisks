import PurifyClonePure

/-!
Random purification of a qubit density `ρ` by a Pauli twirl on the environment:
`ρ ⊗ I/2` is the average of four purifications built from `√ρ`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

noncomputable def PC.pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![1, 0; 0, -1], !![0, 1; -1, 0]]

theorem PC.pauli_unit (k : Fin 4) : PC.pauli k * Matrix.conjTranspose (PC.pauli k) = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [PC.pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply]

/-- The `k`-th twirled purification of `ρ`. -/
noncomputable def PC.psiT (ρ : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 4) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec (fun z : Fin 2 × Fin 2 => (CFC.sqrt ρ * PC.pauli k) z.1 z.2)
    (star (fun z : Fin 2 × Fin 2 => (CFC.sqrt ρ * PC.pauli k) z.1 z.2))

theorem PC.sqrt_conj (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ * Matrix.conjTranspose (CFC.sqrt ρ) = ρ := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

theorem PC.twirl_marg (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (k : Fin 4) :
    (fun a b : Fin 2 => ∑ e : Fin 2, PC.psiT ρ k (a, e) (b, e)) = ρ := by
  have hU : (CFC.sqrt ρ * PC.pauli k) * Matrix.conjTranspose (CFC.sqrt ρ * PC.pauli k) = ρ := by
    rw [Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc (CFC.sqrt ρ), PC.pauli_unit, mul_one,
      PC.sqrt_conj ρ hρ]
  ext a b
  rw [← congrFun (congrFun hU a) b]
  simp only [PC.psiT, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply (M := CFC.sqrt ρ * PC.pauli k),
    Matrix.conjTranspose_apply]

theorem PC.rank_ne_zero {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : A.trace = 1) : A.rank ≠ 0 := by
  intro h0
  have hA : A = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    ext i j
    have := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this
  rw [hA, Matrix.trace_zero] at h
  exact zero_ne_one h

theorem PC.twirl_purif (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (k : Fin 4) : PC.psiT ρ k ∈ PC.purif ρ := by
  have hm := PC.twirl_marg ρ hρ k
  have ht : (PC.psiT ρ k).trace = 1 := by
    rw [← htr, Matrix.trace, Fintype.sum_prod_type, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrFun (congrFun hm a) a
  refine ⟨⟨Matrix.posSemidef_vecMulVec_self_star _, ht⟩, ?_, hm⟩
  exact le_antisymm (Matrix.rank_vecMulVec_le _ _)
    (Nat.one_le_iff_ne_zero.mpr (PC.rank_ne_zero _ ht))

theorem PC.twirl_avg (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) :
    ∑ k : Fin 4, (1 / 4 : ℝ) • PC.psiT ρ k =
      ρ ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hV := fun a b => congrFun (congrFun (PC.sqrt_conj ρ hρ) a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hV
  ext ⟨a, e⟩ ⟨b, f⟩
  rw [Matrix.kroneckerMap_apply, ← hV a b]
  fin_cases e <;> fin_cases f <;>
    simp [PC.psiT, Matrix.sum_apply, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply,
      PC.pauli, Matrix.vecMulVec_apply, Complex.real_smul] <;> ring

theorem PC.twirl_mem (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ρ ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ convexHull ℝ (PC.purif ρ) := by
  rw [← PC.twirl_avg ρ hρ]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num)
    (by simp)
    (fun k _ => subset_convexHull ℝ _ (PC.twirl_purif ρ hρ htr k))
