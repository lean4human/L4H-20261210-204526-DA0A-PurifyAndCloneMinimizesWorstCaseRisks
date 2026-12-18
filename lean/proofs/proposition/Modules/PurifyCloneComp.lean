import PurifyCloneTwirl

/-!
Competitor channel at d = r = 2, n = 1, m = 2: the optimal symmetric (Werner) 1 → 2 cloner on
the system qubit, tensored with the maximally entangled environment state on the two copies of
the environment. Its Choi matrix is `J = (1/3) Σ_k |u_k⟩⟨u_k|`, and every output lies in the
symmetric subspace.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

/-- Mirror of the target's `channelOutput` at these dimensions. -/
def PC.chan (J : Matrix ((Fin 2 → Fin 2 × Fin 2) × (Fin 1 → Fin 2))
    ((Fin 2 → Fin 2 × Fin 2) × (Fin 1 → Fin 2)) ℂ)
    (X : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) :
    Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ :=
  fun a b => ∑ i : Fin 1 → Fin 2, ∑ j : Fin 1 → Fin 2, J (a, i) (b, j) * X i j

/-- Kronecker delta on a qubit. -/
def PC.dE (e f : Fin 2) : ℂ := if e = f then 1 else 0

/-- Kraus vectors of the competitor, indexed by `((x₁, x₂), input)`. -/
noncomputable def PC.u (k : Fin 2) (z : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × Fin 2) : ℂ :=
  PC.dE z.1.1.2 z.1.2.2 * PC.Sym (Fin 2) (z.1.1.1, z.1.2.1) (z.2, k)

noncomputable def PC.Jp : Matrix (((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × Fin 2)
    (((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × Fin 2) ℂ :=
  (1 / 3 : ℂ) • ∑ k : Fin 2, Matrix.vecMulVec (PC.u k) (star (PC.u k))

/-- The competitor's Choi matrix on the target's index types. -/
noncomputable def PC.J : Matrix ((Fin 2 → Fin 2 × Fin 2) × (Fin 1 → Fin 2))
    ((Fin 2 → Fin 2 × Fin 2) × (Fin 1 → Fin 2)) ℂ :=
  PC.Jp.submatrix (fun p => (PC.e p.1, p.2 0)) (fun p => (PC.e p.1, p.2 0))

theorem PC.star_u (k : Fin 2) (z : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × Fin 2) :
    star (PC.u k z) = PC.u k z := by
  simp only [PC.u, PC.dE, PC.Sym]
  split_ifs <;> simp

theorem PC.Jp_apply (p q : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × Fin 2) :
    PC.Jp p q = (1 / 3 : ℂ) * ∑ k : Fin 2, PC.u k p * PC.u k q := by
  simp [PC.Jp, Matrix.vecMulVec_apply, PC.star_u]

theorem PC.J_psd : PC.J.PosSemidef :=
  ((Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_vecMulVec_self_star (PC.u k)).smul
    (by norm_num [Complex.nonneg_iff])).submatrix _

theorem PC.sum_fin1 (F : (Fin 1 → Fin 2) → ℂ) :
    ∑ i : Fin 1 → Fin 2, F i = ∑ x : Fin 2, F (fun _ => x) :=
  (Fintype.sum_bijective (fun x : Fin 2 => (fun _ : Fin 1 => x))
    ⟨fun _ _ h => congrFun h 0, fun i => ⟨i 0, funext fun t => congrArg i (Subsingleton.elim 0 t)⟩⟩
    _ F (fun _ => rfl)).symm

theorem PC.chan_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2 → Fin 2 × Fin 2) :
    PC.chan PC.J (PC.tp1 ρ) a b =
      ∑ x : Fin 2, ∑ y : Fin 2, PC.Jp (PC.e a, x) (PC.e b, y) * ρ x y := by
  simp only [PC.chan, PC.J, PC.tp1, Matrix.submatrix_apply, Fin.prod_univ_one, PC.sum_fin1]

theorem PC.Jp_trace (x y : Fin 2) :
    ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), PC.Jp (p, x) (p, y) = if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;>
    simp [PC.Jp_apply, Fintype.sum_prod_type, Fin.sum_univ_two, PC.u, PC.dE, PC.Sym] <;> norm_num

theorem PC.J_trace (i j : Fin 1 → Fin 2) :
    (∑ a : Fin 2 → Fin 2 × Fin 2, PC.J (a, i) (a, j)) = if i = j then 1 else 0 := by
  have hij : i = j ↔ i 0 = j 0 :=
    ⟨fun h => h ▸ rfl, fun h => funext fun t => by rw [← Subsingleton.elim 0 t]; exact h⟩
  calc (∑ a : Fin 2 → Fin 2 × Fin 2, PC.J (a, i) (a, j))
      = ∑ p, PC.Jp (p, i 0) (p, j 0) := Fintype.sum_equiv PC.e _ _ (fun _ => rfl)
    _ = if i 0 = j 0 then 1 else 0 := PC.Jp_trace _ _
    _ = if i = j then 1 else 0 := by
        by_cases h : i = j
        · simp [h]
        · simp [h, mt hij.mpr h]

theorem PC.dE_comm (e f : Fin 2) : PC.dE e f = PC.dE f e := by
  fin_cases e <;> fin_cases f <;> rfl

theorem PC.Sym_swap_left {α : Type} [DecidableEq α] (p q : α × α) :
    PC.Sym α p.swap q = PC.Sym α p q := by
  simp only [PC.Sym, Prod.swap_swap]
  ring

theorem PC.u_swap (k : Fin 2) (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (x : Fin 2) :
    PC.u k (p.swap, x) = PC.u k (p, x) := by
  have h1 : PC.dE p.2.2 p.1.2 = PC.dE p.1.2 p.2.2 := PC.dE_comm _ _
  have h2 : PC.Sym (Fin 2) (p.2.1, p.1.1) (x, k) = PC.Sym (Fin 2) (p.1.1, p.2.1) (x, k) :=
    PC.Sym_swap_left (p.1.1, p.2.1) (x, k)
  show PC.dE p.2.2 p.1.2 * PC.Sym (Fin 2) (p.2.1, p.1.1) (x, k) =
    PC.dE p.1.2 p.2.2 * PC.Sym (Fin 2) (p.1.1, p.2.1) (x, k)
  rw [h1, h2]

theorem PC.Jp_swap_left (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (x y : Fin 2) :
    PC.Jp (p.swap, x) (q, y) = PC.Jp (p, x) (q, y) := by
  simp only [PC.Jp_apply, PC.u_swap]

theorem PC.Jp_swap_right (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (x y : Fin 2) :
    PC.Jp (p, x) (q.swap, y) = PC.Jp (p, x) (q, y) := by
  simp only [PC.Jp_apply, PC.u_swap]

/-- Every competitor output lies in the symmetric subspace. -/
theorem PC.chan_sym (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    PC.S * PC.chan PC.J (PC.tp1 ρ) * PC.S = PC.chan PC.J (PC.tp1 ρ) := by
  ext a b
  have hab := congrFun (congrFun (PC.SAS_transfer (PC.chan PC.J (PC.tp1 ρ))) (PC.e a)) (PC.e b)
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hab
  rw [hab, PC.mul_Sym_apply, PC.Sym_mul_apply, PC.Sym_mul_apply]
  simp only [Matrix.submatrix_apply, PC.chan_apply, Equiv.apply_symm_apply, PC.Jp_swap_left,
    PC.Jp_swap_right]
  ring
