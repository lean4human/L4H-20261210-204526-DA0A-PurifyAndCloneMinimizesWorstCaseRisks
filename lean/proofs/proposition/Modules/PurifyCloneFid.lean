import Mathlib

/-!
Fidelity estimates used in the purify-and-clone counterexample (n = 1, m = 2, d = r = 2).
Several square-root lemmas follow the TrureTuring file
D5/S3/Quantum/Information/LiTheilHarrowChuangPurifyCloneRefutation.lean
(the-omega-institute/trureturing at 5f1bb01d92f79c036c93b564d2a7931573620ef4, Apache-2.0).
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

/-- Squared Uhlmann fidelity, written exactly as in the frozen target. -/
noncomputable def PC.fid {α : Type} [Fintype α] [DecidableEq α] (X Y : Matrix α α ℂ) : ℝ :=
  (Matrix.trace (CFC.sqrt (CFC.sqrt X * Y * CFC.sqrt X))).re ^ 2

/-- The pure qubit state |0⟩⟨0|. -/
noncomputable def PC.P0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]

theorem PC.trace_re_mono {a : Type} [Fintype a] [DecidableEq a]
    {A B : Matrix a a ℂ} (h : A ≤ B) : A.trace.re ≤ B.trace.re :=
  (Complex.le_def.mp ((Matrix.tracePositiveLinearMap a ℝ ℂ).monotone h)).1

theorem PC.sqrt_sandwich_self {a : Type} [Fintype a] [DecidableEq a]
    (A : Matrix a a ℂ) (hA : A.PosSemidef) :
    CFC.sqrt A * A * CFC.sqrt A = A * A := by
  have hh := CFC.sqrt_mul_sqrt_self A hA.nonneg
  calc
    CFC.sqrt A * A * CFC.sqrt A =
      CFC.sqrt A * (CFC.sqrt A * CFC.sqrt A) * CFC.sqrt A := by rw [hh]
    _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A * CFC.sqrt A) := by
      simp only [mul_assoc]
    _ = A * A := by rw [hh]

open scoped Matrix.Norms.L2Operator in
theorem PC.fid_ge_of_order {a : Type} [Fintype a] [DecidableEq a]
    (A B : Matrix a a ℂ) (hA : A.PosSemidef) (htr : A.trace = 1)
    (t : ℝ) (ht : 0 ≤ t) (hBA : (B - t ^ 2 • A).PosSemidef) :
    t ^ 2 ≤ PC.fid A B := by
  have hs := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hself := PC.sqrt_sandwich_self A hA
  have hpos := hBA.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [hs.isHermitian.eq] at hpos
  have hdiff : CFC.sqrt A * (B - t ^ 2 • A) * CFC.sqrt A =
      CFC.sqrt A * B * CFC.sqrt A - (t • A) * (t • A) := by
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hself, pow_two]
  rw [hdiff] at hpos
  have hle : (t • A) * (t • A) ≤ CFC.sqrt A * B * CFC.sqrt A := Matrix.le_iff.mpr hpos
  have hroot := CFC.sqrt_le_sqrt _ _ hle
  rw [CFC.sqrt_mul_self (t • A) (hA.smul ht).nonneg] at hroot
  have htrace := PC.trace_re_mono hroot
  have hval : (Matrix.trace (t • A)).re = t := by
    simp [Matrix.trace_smul, htr]
  rw [hval] at htrace
  unfold PC.fid
  nlinarith

theorem PC.sqrt_kronecker {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a a ℂ) (B : Matrix b b ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  apply CFC.sqrt_unique
  · rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  · exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))).nonneg

theorem PC.sqrt_real_smul {a : Type} [Fintype a] [DecidableEq a]
    (A : Matrix a a ℂ) (hA : A.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  apply CFC.sqrt_unique
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  · exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).smul
      (Real.sqrt_nonneg c)).nonneg

/-- For a qubit density `E`, `(Re Tr √E)^2 ≤ 2` (Cauchy–Schwarz on the entries of `√E`). -/
theorem PC.trace_sqrt_sq_le_two (E : Matrix (Fin 2) (Fin 2) ℂ) (hE : E.PosSemidef)
    (htr : E.trace = 1) : (Matrix.trace (CFC.sqrt E)).re ^ 2 ≤ 2 := by
  have hSh : (CFC.sqrt E).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian
  have hSS : CFC.sqrt E * CFC.sqrt E = E := CFC.sqrt_mul_sqrt_self E hE.nonneg
  set S := CFC.sqrt E
  have h00 : star (S 0 0) = S 0 0 := hSh.apply 0 0
  have h11 : star (S 1 1) = S 1 1 := hSh.apply 1 1
  have h10 : star (S 1 0) = S 0 1 := hSh.apply 0 1
  have htr2 : (S * S).trace = 1 := by rw [hSS, htr]
  simp only [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diag] at htr2 ⊢
  rw [← h10] at htr2
  have i00 : (S 0 0).im = 0 := by
    have := congrArg Complex.im h00
    simp at this
    linarith
  have i11 : (S 1 1).im = 0 := by
    have := congrArg Complex.im h11
    simp at this
    linarith
  have hre := congrArg Complex.re htr2
  simp [Complex.mul_re, Complex.add_re, i00, i11] at hre
  simp only [Complex.add_re]
  nlinarith [sq_nonneg ((S 0 0).re - (S 1 1).re), sq_nonneg (S 1 0).re, sq_nonneg (S 1 0).im]

theorem PC.P0_psd : PC.P0.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp

theorem PC.P0_trace : PC.P0.trace = 1 := by
  simp [PC.P0, Matrix.trace, Fin.sum_univ_two]

theorem PC.P0_sq : PC.P0 * PC.P0 = PC.P0 := by
  simp [PC.P0, Matrix.diagonal_mul_diagonal]

theorem PC.half_one_psd : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num [Complex.nonneg_iff])

/-- Upper fidelity bound at the pure input: every target `P0 ⊗ E` has fidelity at most `4/5`
with the purify-and-clone one-site output. -/
theorem PC.pc_fid_le (E : Matrix (Fin 2) (Fin 2) ℂ) (hE : E.PosSemidef) (htr : E.trace = 1) :
    PC.fid (PC.P0 ⊗ₖ E)
      (((3 / 5 : ℂ) • PC.P0 + (1 / 5 : ℂ) • 1) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      ≤ 4 / 5 := by
  have hpRoot : CFC.sqrt PC.P0 = PC.P0 := CFC.sqrt_unique PC.P0_sq PC.P0_psd.nonneg
  have hrootG : CFC.sqrt (PC.P0 ⊗ₖ E) = PC.P0 ⊗ₖ CFC.sqrt E := by
    rw [PC.sqrt_kronecker _ _ PC.P0_psd hE, hpRoot]
  have hfirst : PC.P0 * ((3 / 5 : ℂ) • PC.P0 + (1 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      PC.P0 = (4 / 5 : ℂ) • PC.P0 := by
    simp only [mul_add, Matrix.mul_smul, Matrix.smul_mul, PC.P0_sq, mul_one,
      ← add_smul]
    norm_num
  have hsecond : CFC.sqrt E * ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * CFC.sqrt E =
      (1 / 2 : ℂ) • E := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, CFC.sqrt_mul_sqrt_self E hE.nonneg]
  have hsand : CFC.sqrt (PC.P0 ⊗ₖ E) *
      (((3 / 5 : ℂ) • PC.P0 + (1 / 5 : ℂ) • 1) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      * CFC.sqrt (PC.P0 ⊗ₖ E) = (2 / 5 : ℝ) • (PC.P0 ⊗ₖ E) := by
    rw [hrootG, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hfirst, hsecond]
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hG : (PC.P0 ⊗ₖ E).PosSemidef := PC.P0_psd.kronecker hE
  have ht := PC.trace_sqrt_sq_le_two E hE htr
  unfold PC.fid
  rw [hsand, PC.sqrt_real_smul _ hG (2 / 5) (by norm_num), hrootG,
    Matrix.trace_smul, Matrix.trace_kronecker, PC.P0_trace, one_mul]
  simp only [Complex.smul_re, smul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  nlinarith

/-- `1 - ρ` is positive semidefinite for a qubit density `ρ` (it is `Y ρᵀ Yᴴ`). -/
theorem PC.one_sub_psd (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (1 - ρ).PosSemidef := by
  have ht : ρ 0 0 + ρ 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h : 1 - ρ = !![(0 : ℂ), 1; -1, 0] * Matrix.transpose ρ * Matrix.conjTranspose !![(0 : ℂ), 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.vecMul, dotProduct, Matrix.transpose_apply] <;> linear_combination -ht
  rw [h]
  exact hρ.transpose.mul_mul_conjTranspose_same _

/-- Lower fidelity bound for the competitor: `ρ ⊗ I/2` against `((2/3)ρ + I/6) ⊗ I/2`. -/
theorem PC.comp_fid_ge (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    5 / 6 ≤ PC.fid (ρ ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      (((2 / 3 : ℂ) • ρ + (1 / 6 : ℂ) • 1) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have hA : (ρ ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).PosSemidef :=
    hρ.kronecker PC.half_one_psd
  have hAt : (ρ ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = 1 := by
    rw [Matrix.trace_kronecker, htr]
    simp [Matrix.trace]
  have ht : Real.sqrt (5 / 6 : ℝ) ^ 2 = 5 / 6 := Real.sq_sqrt (by norm_num)
  have hdiff : (((2 / 3 : ℂ) • ρ + (1 / 6 : ℂ) • 1) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      - Real.sqrt (5 / 6 : ℝ) ^ 2 • (ρ ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
      ((1 / 6 : ℂ) • (1 - ρ)) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [ht]
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.add_apply, Complex.real_smul]
    ring
  have hpos : ((((2 / 3 : ℂ) • ρ + (1 / 6 : ℂ) • 1) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      - Real.sqrt (5 / 6 : ℝ) ^ 2 • (ρ ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))).PosSemidef := by
    rw [hdiff]
    exact ((PC.one_sub_psd ρ hρ htr).smul (by norm_num [Complex.nonneg_iff])).kronecker
      PC.half_one_psd
  have := PC.fid_ge_of_order _ _ hA hAt (Real.sqrt (5 / 6)) (Real.sqrt_nonneg _) hpos
  rwa [ht] at this
