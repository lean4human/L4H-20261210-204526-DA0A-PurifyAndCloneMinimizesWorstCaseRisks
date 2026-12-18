import PurifyCloneFid

/-!
Finite-dimensional operations of the frozen target at d = r = 2, n = 1, m = 2:
tensor powers, the symmetric projector, Werner cloning and one-site marginals.
Output sites `Fin 2 → H` are identified with pairs `H × H` through `piFinTwoEquiv`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

def PC.tp1 {α : Type} (X : Matrix α α ℂ) : Matrix (Fin 1 → α) (Fin 1 → α) ℂ :=
  fun a b => ∏ i : Fin 1, X (a i) (b i)

noncomputable def PC.S : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ :=
  fun a b => (Nat.factorial 2 : ℂ)⁻¹ *
    (∑ π : Equiv.Perm (Fin 2), if (∀ i : Fin 2, a (π i) = b i) then 1 else 0)

def PC.marg (Ξ : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ) (i : Fin 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun a b => ∑ x : Fin 2 → Fin 2 × Fin 2, if x i = a then Ξ x (Function.update x i b) else 0

def PC.appendId (Y : Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ :=
  fun a b =>
    if (∀ j : Fin 2, 1 ≤ j.val → a j = b j) then
      Y (fun i => a (Fin.castLE (by norm_num) i)) (fun i => b (Fin.castLE (by norm_num) i))
    else 0

noncomputable def PC.clone (Y : Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ :=
  (((Nat.choose (2 * 2 + 1 - 1) 1 : ℕ) : ℂ) / ((Nat.choose (2 * 2 + 2 - 1) 2 : ℕ) : ℂ)) •
    (PC.S * PC.appendId Y * PC.S)

/-- Symmetric projector on two copies of `α`. -/
noncomputable def PC.Sym (α : Type) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  fun p q => (1 / 2 : ℂ) * ((if p = q then 1 else 0) + (if p.swap = q then 1 else 0))

def PC.e : (Fin 2 → Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  piFinTwoEquiv (fun _ => Fin 2 × Fin 2)

@[simp] theorem PC.e_symm_zero (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : PC.e.symm p 0 = p.1 :=
  rfl

@[simp] theorem PC.e_symm_one (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : PC.e.symm p 1 = p.2 :=
  rfl

theorem PC.sum_perm2 (f : Equiv.Perm (Fin 2) → ℂ) : ∑ π, f π = f 1 + f (Equiv.swap 0 1) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]

theorem PC.S_transfer : PC.S.submatrix PC.e.symm PC.e.symm = PC.Sym (Fin 2 × Fin 2) := by
  ext p q
  have h1 : (∀ i : Fin 2, PC.e.symm p ((1 : Equiv.Perm (Fin 2)) i) = PC.e.symm q i) ↔ p = q := by
    simp [Fin.forall_fin_two, Prod.ext_iff]
  have h2 : (∀ i : Fin 2, PC.e.symm p ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) i) = PC.e.symm q i)
      ↔ p.swap = q := by
    simp [Fin.forall_fin_two, Prod.ext_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp only [Matrix.submatrix_apply, PC.S, PC.Sym, PC.sum_perm2, Nat.factorial_two, h1, h2]
  norm_num

theorem PC.Sym_mul_apply {α β : Type} [Fintype α] [DecidableEq α] (M : Matrix (α × α) β ℂ)
    (p : α × α) (q : β) : (PC.Sym α * M) p q = (1 / 2 : ℂ) * (M p q + M p.swap q) := by
  simp [Matrix.mul_apply, PC.Sym, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem PC.mul_Sym_apply {α β : Type} [Fintype α] [DecidableEq α] (M : Matrix β (α × α) ℂ)
    (p : β) (q : α × α) : (M * PC.Sym α) p q = (1 / 2 : ℂ) * (M p q + M p q.swap) := by
  simp [Matrix.mul_apply, PC.Sym, mul_add, Finset.sum_add_distrib,
    Prod.swap_eq_iff_eq_swap]
  ring

theorem PC.werner_ptrace {α : Type} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) (a b : α) :
    ∑ c, (PC.Sym α * (X ⊗ₖ (1 : Matrix α α ℂ)) * PC.Sym α) (a, c) (b, c) =
      (1 / 4 : ℂ) * (((Fintype.card α : ℂ) + 2) * X a b +
        (if a = b then 1 else 0) * X.trace) := by
  simp only [PC.mul_Sym_apply, PC.Sym_mul_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.trace, Finset.sum_ite_eq,
    Finset.sum_ite_eq', mul_add]
  split_ifs with h
  · subst h
    ring
  · ring

theorem PC.update_e0 (a b c : Fin 2 × Fin 2) :
    Function.update (PC.e.symm (a, c)) 0 b = PC.e.symm (b, c) := by
  funext i
  fin_cases i <;> simp [Function.update]

theorem PC.update_e1 (a b c : Fin 2 × Fin 2) :
    Function.update (PC.e.symm (c, a)) 1 b = PC.e.symm (c, b) := by
  funext i
  fin_cases i <;> simp [Function.update]

theorem PC.marg0 (Ξ : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ) (a b : Fin 2 × Fin 2) :
    PC.marg Ξ 0 a b = ∑ c, Ξ (PC.e.symm (a, c)) (PC.e.symm (b, c)) := by
  unfold PC.marg
  rw [← PC.e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [PC.update_e0]

theorem PC.marg1 (Ξ : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ) (a b : Fin 2 × Fin 2) :
    PC.marg Ξ 1 a b = ∑ c, Ξ (PC.e.symm (c, a)) (PC.e.symm (c, b)) := by
  unfold PC.marg
  rw [← PC.e.symm.sum_comp, Fintype.sum_prod_type]
  simp [PC.update_e1]

theorem PC.appendId_transfer (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (PC.appendId (PC.tp1 G)).submatrix PC.e.symm PC.e.symm =
      G ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext p q
  have hc : (∀ j : Fin 2, 1 ≤ j.val → PC.e.symm p j = PC.e.symm q j) ↔ p.2 = q.2 := by
    simp [Fin.forall_fin_two]
  simp only [Matrix.submatrix_apply, PC.appendId, PC.tp1, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fin.prod_univ_one, hc]
  split_ifs <;> simp [Fin.castLE]

theorem PC.SAS_transfer (A : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ) :
    (PC.S * A * PC.S).submatrix PC.e.symm PC.e.symm =
      PC.Sym (Fin 2 × Fin 2) * A.submatrix PC.e.symm PC.e.symm * PC.Sym (Fin 2 × Fin 2) := by
  rw [← PC.S_transfer, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem PC.clone_apply (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    PC.clone (PC.tp1 G) (PC.e.symm p) (PC.e.symm q) = (2 / 5 : ℂ) *
      (PC.Sym (Fin 2 × Fin 2) * (G ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
        PC.Sym (Fin 2 × Fin 2)) p q := by
  have h := congrFun (congrFun (PC.SAS_transfer (PC.appendId (PC.tp1 G))) p) q
  rw [PC.appendId_transfer] at h
  simp only [Matrix.submatrix_apply] at h
  rw [← h]
  simp only [PC.clone, Matrix.smul_apply, smul_eq_mul]
  norm_num [Nat.choose]

theorem PC.clone_marg0 (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    PC.marg (PC.clone (PC.tp1 G)) 0 =
      (3 / 5 : ℂ) • G + ((1 / 10 : ℂ) * G.trace) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext a b
  rw [PC.marg0]
  simp only [PC.clone_apply, ← Finset.mul_sum, PC.werner_ptrace, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp [Fintype.card_prod]
  split_ifs <;> ring

/-- The random purification of `|0⟩⟨0|`. -/
noncomputable def PC.G0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  PC.P0 ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem PC.pc_marg :
    PC.marg (PC.clone (PC.tp1 PC.G0)) 0 =
      ((3 / 5 : ℂ) • PC.P0 + (1 / 5 : ℂ) • 1) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [PC.clone_marg0]
  have ht : PC.G0.trace = 1 := by
    rw [PC.G0, Matrix.trace_kronecker, PC.P0_trace]
    simp [Matrix.trace]
  rw [ht]
  ext ⟨a, e⟩ ⟨b, f⟩
  simp [PC.G0, PC.P0, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;> fin_cases e <;> fin_cases f <;> norm_num
