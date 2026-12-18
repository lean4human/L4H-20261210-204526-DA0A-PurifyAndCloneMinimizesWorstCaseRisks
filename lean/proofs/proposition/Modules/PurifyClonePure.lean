import PurifyCloneOps

/-!
Purifications of the pure input `|0⟩⟨0|`: every element of their convex hull has the
form `|0⟩⟨0| ⊗ E`, and the only unitarily invariant point of the hull of one-copy
tensor powers is `|0⟩⟨0| ⊗ I/2`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

def PC.purif (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  {ψ | (Matrix.PosSemidef ψ ∧ Matrix.trace ψ = 1) ∧ Matrix.rank ψ = 1 ∧
    (fun a b : Fin 2 => ∑ e : Fin 2, ψ (a, e) (b, e)) = ρ}

def PC.randPur (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ) : Prop :=
  Y ∈ convexHull ℝ (PC.tp1 '' PC.purif ρ) ∧
  ∀ U : Matrix (Fin 2) (Fin 2) ℂ, Matrix.conjTranspose U * U = 1 →
    PC.tp1 (fun a b : Fin 2 × Fin 2 => if a.1 = b.1 then U a.2 b.2 else 0) * Y *
      Matrix.conjTranspose (PC.tp1 (fun a b : Fin 2 × Fin 2 => if a.1 = b.1 then U a.2 b.2 else 0))
        = Y

/-- A positive semidefinite matrix with a zero diagonal entry has a zero row and column. -/
theorem PC.zero_line {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {i : n} (h : A i i = 0) (j : n) : A j i = 0 ∧ A i j = 0 := by
  have hq : dotProduct (star (Pi.single i (1 : ℂ))) (Matrix.mulVec A (Pi.single i 1)) = 0 := by
    simpa [Matrix.mulVec_single_one, dotProduct, Pi.single_apply] using h
  have hv := congrFun (hA.dotProduct_mulVec_zero_iff.mp hq) j
  have hji : A j i = 0 := by simpa [Matrix.mulVec_single_one] using hv
  refine ⟨hji, ?_⟩
  rw [← hA.isHermitian.apply i j, hji, star_zero]

theorem PC.purif_P0_struct {ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hψ : ψ ∈ PC.purif PC.P0) :
    ψ.PosSemidef ∧ ∃ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.trace = 1 ∧ ψ = PC.P0 ⊗ₖ σ := by
  obtain ⟨⟨hpsd, -⟩, -, hm⟩ := hψ
  have h11 : ψ (1, 0) (1, 0) + ψ (1, 1) (1, 1) = 0 := by
    simpa [PC.P0, Fin.sum_univ_two] using congrFun (congrFun hm 1) 1
  have h00 : ψ (0, 0) (0, 0) + ψ (0, 1) (0, 1) = 1 := by
    simpa [PC.P0, Fin.sum_univ_two] using congrFun (congrFun hm 0) 0
  obtain ⟨z0, z1⟩ := (add_eq_zero_iff_of_nonneg hpsd.diag_nonneg hpsd.diag_nonneg).mp h11
  have hz : ∀ e : Fin 2, ∀ j, ψ j (1, e) = 0 ∧ ψ (1, e) j = 0 := by
    intro e j
    fin_cases e
    · exact PC.zero_line hpsd z0 j
    · exact PC.zero_line hpsd z1 j
  refine ⟨hpsd, Matrix.of fun e f => ψ (0, e) (0, f), ?_, ?_⟩
  · simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h00
  · ext ⟨a, e⟩ ⟨b, f⟩
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.kroneckerMap_apply, PC.P0, (hz _ _).1, (hz _ _).2]

theorem PC.convex_P0 : Convex ℝ {G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ |
    G.PosSemidef ∧ ∃ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.trace = 1 ∧ G = PC.P0 ⊗ₖ σ} := by
  intro G1 h1 G2 h2 a b ha hb hab
  obtain ⟨p1, σ1, t1, rfl⟩ := h1
  obtain ⟨p2, σ2, t2, rfl⟩ := h2
  refine ⟨(p1.smul ha).add (p2.smul hb), a • σ1 + b • σ2, ?_, ?_⟩
  · have hc : ((a + b : ℝ) : ℂ) = 1 := by rw [hab]; simp
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, t1, t2]
    push_cast at hc
    simpa [Complex.real_smul] using hc
  · ext i j
    simp [Matrix.kroneckerMap_apply, Complex.real_smul]
    ring

theorem PC.hull_P0 {γ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hγ : γ ∈ convexHull ℝ (PC.purif PC.P0)) :
    ∃ E : Matrix (Fin 2) (Fin 2) ℂ, E.PosSemidef ∧ E.trace = 1 ∧ γ = PC.P0 ⊗ₖ E := by
  obtain ⟨hpsd, σ, hσ, rfl⟩ :=
    convexHull_min (fun _ h => PC.purif_P0_struct h) PC.convex_P0 hγ
  refine ⟨σ, ?_, hσ, rfl⟩
  have hsub := hpsd.submatrix (fun e : Fin 2 => ((0 : Fin 2), e))
  convert hsub using 1
  ext e f
  simp [Matrix.kroneckerMap_apply, PC.P0]

theorem PC.tp1_eq {α : Type} (X : Matrix α α ℂ) :
    PC.tp1 X = X.submatrix (Equiv.funUnique (Fin 1) α) (Equiv.funUnique (Fin 1) α) := by
  ext a b
  simp [PC.tp1]

theorem PC.tp1_mul {α : Type} [Fintype α] (X Y : Matrix α α ℂ) :
    PC.tp1 X * PC.tp1 Y = PC.tp1 (X * Y) := by
  rw [PC.tp1_eq, PC.tp1_eq, PC.tp1_eq, Matrix.submatrix_mul_equiv]

theorem PC.tp1_conj {α : Type} (X : Matrix α α ℂ) :
    Matrix.conjTranspose (PC.tp1 X) = PC.tp1 (Matrix.conjTranspose X) := by
  rw [PC.tp1_eq, PC.tp1_eq, Matrix.conjTranspose_submatrix]

theorem PC.tp1_inj {α : Type} {X Y : Matrix α α ℂ} (h : PC.tp1 X = PC.tp1 Y) : X = Y := by
  ext a b
  simpa [PC.tp1] using congrFun (congrFun h (fun _ => a)) (fun _ => b)

theorem PC.hullT_P0 {Y : Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ}
    (hY : Y ∈ convexHull ℝ (PC.tp1 '' PC.purif PC.P0)) :
    ∃ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.trace = 1 ∧ Y = PC.tp1 (PC.P0 ⊗ₖ σ) := by
  have hconv : Convex ℝ {Y : Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ |
      ∃ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.trace = 1 ∧ Y = PC.tp1 (PC.P0 ⊗ₖ σ)} := by
    intro Y1 h1 Y2 h2 a b ha hb hab
    obtain ⟨σ1, t1, rfl⟩ := h1
    obtain ⟨σ2, t2, rfl⟩ := h2
    refine ⟨a • σ1 + b • σ2, ?_, ?_⟩
    · have hc : ((a + b : ℝ) : ℂ) = 1 := by rw [hab]; simp
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, t1, t2]
      push_cast at hc
      simpa [Complex.real_smul] using hc
    · ext i j
      simp [PC.tp1, Matrix.kroneckerMap_apply, Complex.real_smul]
      ring
  refine convexHull_min ?_ hconv hY
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨-, σ, hσ, rfl⟩ := PC.purif_P0_struct hψ
  exact ⟨σ, hσ, rfl⟩

theorem PC.act_eq (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun a b : Fin 2 × Fin 2 => if a.1 = b.1 then U a.2 b.2 else 0) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U := by
  ext a b
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem PC.act_tp1 (U : Matrix (Fin 2) (Fin 2) ℂ) :
    PC.tp1 (fun a b : Fin 2 × Fin 2 => if a.1 = b.1 then U a.2 b.2 else 0) =
      PC.tp1 ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) :=
  congrArg PC.tp1 (PC.act_eq U)

theorem PC.invariant_entry {σ U : Matrix (Fin 2) (Fin 2) ℂ}
    (h : PC.tp1 (fun a b : Fin 2 × Fin 2 => if a.1 = b.1 then U a.2 b.2 else 0) *
      PC.tp1 (PC.P0 ⊗ₖ σ) *
      Matrix.conjTranspose (PC.tp1 (fun a b : Fin 2 × Fin 2 => if a.1 = b.1 then U a.2 b.2 else 0))
        = PC.tp1 (PC.P0 ⊗ₖ σ)) (e f : Fin 2) :
    (U * σ * Matrix.conjTranspose U) e f = σ e f := by
  have h' : PC.tp1 ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) * PC.tp1 (PC.P0 ⊗ₖ σ) *
      Matrix.conjTranspose (PC.tp1 ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U)) =
        PC.tp1 (PC.P0 ⊗ₖ σ) := by
    rw [← PC.act_tp1]
    exact h
  rw [PC.tp1_conj, PC.tp1_mul, PC.tp1_mul] at h'
  have h2 := PC.tp1_inj h'
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul] at h2
  simpa [Matrix.kroneckerMap_apply, PC.P0] using congrFun (congrFun h2 (0, e)) (0, f)

theorem PC.randPur_P0 {Y : Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ}
    (hY : PC.randPur PC.P0 Y) : Y = PC.tp1 PC.G0 := by
  obtain ⟨σ, hσ, rfl⟩ := PC.hullT_P0 hY.1
  have hX := PC.invariant_entry (hY.2 !![0, 1; 1, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]))
  have hZ := PC.invariant_entry (hY.2 !![1, 0; 0, -1] (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]))
  have x00 := hX 0 0
  have z01 := hZ 0 1
  have z10 := hZ 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.vecMul,
    dotProduct] at x00 z01 z10
  have ht : σ 0 0 + σ 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using hσ
  have hs : σ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (1 / 2 : ℂ) * ht - (1 / 2 : ℂ) * x00
    · linear_combination (-1 / 2 : ℂ) * z01
    · linear_combination (-1 / 2 : ℂ) * z10
    · linear_combination (1 / 2 : ℂ) * ht + (1 / 2 : ℂ) * x00
  rw [hs, PC.G0]
