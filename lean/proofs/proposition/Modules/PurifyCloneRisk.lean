import PurifyCloneComp

/-!
One-site marginals of the competitor, mirrors of the target's input set, one-site loss,
worst-case risk and admissibility at d = r = 2, n = 1, m = 2, and the two risk bounds:
purify-and-clone has one-site risk at least `1/5`, while the admissible competitor has
one-site risk at most `1/6`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

@[simp] theorem PC.dE_self (e : Fin 2) : PC.dE e e = 1 := by simp [PC.dE]

@[simp] theorem PC.dE_zero_one : PC.dE 0 1 = 0 := by simp [PC.dE]

@[simp] theorem PC.dE_one_zero : PC.dE 1 0 = 0 := by simp [PC.dE]

theorem PC.dE_sum (e f : Fin 2) : ∑ c : Fin 2, PC.dE e c * PC.dE f c = PC.dE e f := by
  fin_cases e <;> fin_cases f <;> simp [Fin.sum_univ_two]

theorem PC.Sym_sum (a b x y : Fin 2) :
    ∑ c : Fin 2, ∑ k : Fin 2, PC.Sym (Fin 2) (a, c) (x, k) * PC.Sym (Fin 2) (b, c) (y, k) =
      PC.dE a x * PC.dE b y + (1 / 4 : ℂ) * (PC.dE x y * PC.dE a b) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    simp [PC.Sym, Fin.sum_univ_two] <;> norm_num

theorem PC.Jp_marg (a b : Fin 2 × Fin 2) (x y : Fin 2) :
    ∑ c : Fin 2 × Fin 2, PC.Jp ((a, c), x) ((b, c), y) =
      (1 / 3 : ℂ) * PC.dE a.2 b.2 *
        (PC.dE a.1 x * PC.dE b.1 y + (1 / 4 : ℂ) * (PC.dE x y * PC.dE a.1 b.1)) := by
  have hfac : ∑ c : Fin 2 × Fin 2, PC.Jp ((a, c), x) ((b, c), y) =
      (1 / 3 : ℂ) * (∑ c2 : Fin 2, PC.dE a.2 c2 * PC.dE b.2 c2) *
        (∑ c1 : Fin 2, ∑ k : Fin 2,
          PC.Sym (Fin 2) (a.1, c1) (x, k) * PC.Sym (Fin 2) (b.1, c1) (y, k)) := by
    simp only [PC.Jp_apply, PC.u, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [hfac, PC.dE_sum, PC.Sym_sum]

theorem PC.marg_entry (ρ : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2 × Fin 2) :
    ∑ x : Fin 2, ∑ y : Fin 2, (∑ c : Fin 2 × Fin 2, PC.Jp ((a, c), x) ((b, c), y)) * ρ x y =
      (1 / 3 : ℂ) * PC.dE a.2 b.2 *
        (ρ a.1 b.1 + (1 / 4 : ℂ) * PC.dE a.1 b.1 * (ρ 0 0 + ρ 1 1)) := by
  simp only [PC.Jp_marg]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  revert a1 b1
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_two, PC.dE_self, PC.dE_zero_one, PC.dE_one_zero] <;> ring

theorem PC.comp_marg0 (ρ : Matrix (Fin 2) (Fin 2) ℂ) (htr : ρ.trace = 1) :
    PC.marg (PC.chan PC.J (PC.tp1 ρ)) 0 =
      ((2 / 3 : ℂ) • ρ + (1 / 6 : ℂ) • 1) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [Matrix.trace_fin_two] at htr
  ext a b
  rw [PC.marg0]
  simp only [PC.chan_apply, Equiv.apply_symm_apply]
  have hsw : ∑ c : Fin 2 × Fin 2, ∑ x : Fin 2, ∑ y : Fin 2,
        PC.Jp ((a, c), x) ((b, c), y) * ρ x y =
      ∑ x : Fin 2, ∑ y : Fin 2, (∑ c : Fin 2 × Fin 2, PC.Jp ((a, c), x) ((b, c), y)) * ρ x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [hsw, PC.marg_entry, htr]
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, PC.dE]
  split_ifs <;> ring

theorem PC.comp_marg1 (ρ : Matrix (Fin 2) (Fin 2) ℂ) (htr : ρ.trace = 1) :
    PC.marg (PC.chan PC.J (PC.tp1 ρ)) 1 =
      ((2 / 3 : ℂ) • ρ + (1 / 6 : ℂ) • 1) ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [← PC.comp_marg0 ρ htr]
  ext a b
  rw [PC.marg1, PC.marg0]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [PC.chan_apply, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [show ((c, a) : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) = (a, c).swap from rfl,
    show ((c, b) : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) = (b, c).swap from rfl,
    PC.Jp_swap_left, PC.Jp_swap_right]

/-- Mirror of the target's `inputStates` at d = r = 2. -/
def PC.inputStates : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {ρ | (Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1) ∧ Matrix.rank ρ ≤ 2}

/-- Mirror of the target's `oneSiteLoss` at m = 2. -/
noncomputable def PC.oneLoss (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (Ξ : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ) : EReal :=
  ⨅ γ : convexHull ℝ (PC.purif ρ), ⨆ i : Fin 2, ((1 - PC.fid γ.val (PC.marg Ξ i) : ℝ) : EReal)

/-- Mirror of the target's `worstCaseRisk`. -/
noncomputable def PC.risk
    (output : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ) :
    EReal :=
  ⨆ ρ : PC.inputStates, PC.oneLoss ρ.val (output ρ.val)

/-- Mirror of the target's `isAdmissible` at n = 1, m = 2. -/
def PC.admissible (J : Matrix ((Fin 2 → Fin 2 × Fin 2) × (Fin 1 → Fin 2))
    ((Fin 2 → Fin 2 × Fin 2) × (Fin 1 → Fin 2)) ℂ) : Prop :=
  Matrix.PosSemidef J ∧
  (∀ i j : Fin 1 → Fin 2, (∑ a : Fin 2 → Fin 2 × Fin 2, J (a, i) (a, j)) =
    (if i = j then 1 else 0)) ∧
  ∀ ρ ∈ PC.inputStates, PC.S * PC.chan J (PC.tp1 ρ) * PC.S = PC.chan J (PC.tp1 ρ)

theorem PC.J_admissible : PC.admissible PC.J :=
  ⟨PC.J_psd, PC.J_trace, fun ρ _ => PC.chan_sym ρ⟩

/-- Purify-and-clone loses at least `1/5` at the pure input `|0⟩⟨0|`. -/
theorem PC.pc_risk_ge
    (P : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ)
    (hP : ∀ ρ ∈ PC.inputStates, PC.randPur ρ (P ρ)) :
    (((1 : ℝ) - 4 / 5 : ℝ) : EReal) ≤ PC.risk (fun ρ => PC.clone (P ρ)) := by
  have hmem : PC.P0 ∈ PC.inputStates := ⟨⟨PC.P0_psd, PC.P0_trace⟩, Matrix.rank_le_width _⟩
  have hY := PC.randPur_P0 (hP _ hmem)
  unfold PC.risk
  refine le_iSup_of_le ⟨PC.P0, hmem⟩ ?_
  unfold PC.oneLoss
  refine le_iInf fun γ => le_iSup_of_le 0 ?_
  obtain ⟨E, hE, hEtr, hγ⟩ := PC.hull_P0 γ.2
  simp only [hY, PC.pc_marg, hγ]
  exact EReal.coe_le_coe_iff.mpr (by linarith [PC.pc_fid_le E hE hEtr])

/-- The admissible competitor loses at most `1/6` at every input. -/
theorem PC.comp_risk_le :
    PC.risk (fun ρ => PC.chan PC.J (PC.tp1 ρ)) ≤ (((1 : ℝ) - 5 / 6 : ℝ) : EReal) := by
  unfold PC.risk
  refine iSup_le fun ρ => ?_
  obtain ⟨⟨hρ, htr⟩, -⟩ := ρ.2
  unfold PC.oneLoss
  refine iInf_le_of_le ⟨_, PC.twirl_mem ρ.val hρ htr⟩
    (iSup_le (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · simp only [PC.comp_marg0 ρ.val htr]
    exact EReal.coe_le_coe_iff.mpr (by linarith [PC.comp_fid_ge ρ.val hρ htr])
  · simp only [PC.comp_marg1 ρ.val htr]
    exact EReal.coe_le_coe_iff.mpr (by linarith [PC.comp_fid_ge ρ.val hρ htr])
