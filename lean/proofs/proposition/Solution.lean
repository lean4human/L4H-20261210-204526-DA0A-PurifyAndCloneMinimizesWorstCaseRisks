import Target
import PurifyCloneRisk

/-!
Disproof of the frozen target at d = r = 2, n = 1, m = 2.

Every map `P` meets the random-purification condition only with
`P |0⟩⟨0| = |0⟩⟨0| ⊗ I/2` (convex hull of purifications plus Pauli X and Z invariance).
Purify-and-clone then has one-site marginal `((3/5)|0⟩⟨0| + (1/5)I) ⊗ I/2` there, and every
purification target `|0⟩⟨0| ⊗ E` has squared fidelity at most `4/5` with it, so its one-site
worst-case risk is at least `1/5`. The admissible competitor (Werner cloner on the system
qubit, maximally entangled environment) has one-site marginal `((2/3)ρ + (1/6)I) ⊗ I/2`, and
the target `ρ ⊗ I/2` lies in the convex hull of purifications with squared fidelity at least
`5/6`, so its risk is at most `1/6 < 1/5`. Hence purify-and-clone is not one-site optimal.

The counterexample follows the TrureTuring refutation
`D5/S3/Quantum/Information/LiTheilHarrowChuangPurifyCloneRefutation.lean`
(the-omega-institute/trureturing at 5f1bb01d92f79c036c93b564d2a7931573620ef4, Apache-2.0),
of the conjecture of Li, Theil, Harrow and Chuang (arXiv:2605.21457v2).
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

/-- Specialization of the frozen statement to d = r = 2, n = 1, m = 2, one-site risk. -/
theorem PC.extract (hall : wishpool_target_prop) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ,
      (∀ ρ ∈ PC.inputStates, PC.randPur ρ (P ρ)) ∧
      ∀ J, PC.admissible J →
        PC.risk (fun ρ => PC.clone (P ρ)) ≤ PC.risk (fun ρ => PC.chan J (PC.tp1 ρ)) := by
  obtain ⟨P, hP, -, hone⟩ := hall 2 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hP, hone⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hall
  obtain ⟨P, hP, hopt⟩ := PC.extract hall
  have h := (PC.pc_risk_ge P hP).trans ((hopt PC.J PC.J_admissible).trans PC.comp_risk_le)
  have h' := EReal.coe_le_coe_iff.mp h
  norm_num at h'
