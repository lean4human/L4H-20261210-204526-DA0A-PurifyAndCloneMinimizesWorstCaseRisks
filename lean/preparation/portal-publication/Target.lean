import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (d r n m : ℕ), 0 < d → 0 < r → 0 < n → ∀ h : n < m,
      let Square (α : Type) := Matrix α α ℂ
      let A := Fin d
      let E := Fin r
      let H := A × E
      let Input := Fin n → A
      let PurifiedInput := Fin n → H
      let Output := Fin m → H
      let isDensity {α : Type} [Fintype α] [DecidableEq α] (X : Square α) : Prop :=
        Matrix.PosSemidef X ∧ Matrix.trace X = 1
      let inputStates : Set (Square A) :=
        {ρ | isDensity ρ ∧ Matrix.rank ρ ≤ r}
      let tensorPower {α : Type} (k : ℕ) (X : Square α) :
          Square (Fin k → α) :=
        fun a b => ∏ i : Fin k, X (a i) (b i)
      let purifications (ρ : Square A) : Set (Square H) :=
        {ψ | isDensity ψ ∧ Matrix.rank ψ = 1 ∧
          (fun a b : A => ∑ e : E, ψ (a, e) (b, e)) = ρ}
      let jointTargets (k : ℕ) (ρ : Square A) : Set (Square (Fin k → H)) :=
        convexHull ℝ (tensorPower k '' purifications ρ)
      -- The Haar average is the unique invariant point in this orbit's convex hull.
      let isRandomPurification (ρ : Square A) (Y : Square PurifiedInput) : Prop :=
        Y ∈ jointTargets n ρ ∧
        ∀ U : Square E, Matrix.conjTranspose U * U = 1 →
          let action : Square H :=
            fun a b => if a.1 = b.1 then U a.2 b.2 else 0
          let V : Square PurifiedInput := tensorPower n action
          V * Y * Matrix.conjTranspose V = Y
      let S : Square Output :=
        fun a b => (Nat.factorial m : ℂ)⁻¹ *
          (∑ π : Equiv.Perm (Fin m), if (∀ i : Fin m, a (π i) = b i) then 1 else 0)
      let inputSlot : Fin n → Fin m := Fin.castLE (Nat.le_of_lt h)
      let appendIdentity (Y : Square PurifiedInput) : Square Output :=
        fun a b =>
          if (∀ j : Fin m, n ≤ j.val → a j = b j) then
            Y (fun i => a (inputSlot i)) (fun i => b (inputSlot i))
          else 0
      let symDim (k : ℕ) := Nat.choose (d * r + k - 1) k
      let clone (Y : Square PurifiedInput) : Square Output :=
        ((symDim n : ℂ) / (symDim m : ℂ)) • (S * appendIdentity Y * S)
      -- The Choi matrix uses the output index followed by the input index.
      let channelOutput (J : Square (Output × Input)) (X : Square Input) : Square Output :=
        fun a b => ∑ i : Input, ∑ j : Input, J (a, i) (b, j) * X i j
      let isAdmissible (J : Square (Output × Input)) : Prop :=
        Matrix.PosSemidef J ∧
        (∀ i j : Input, (∑ a : Output, J (a, i) (a, j)) = (if i = j then 1 else 0)) ∧
        ∀ ρ ∈ inputStates,
          let Ξ := channelOutput J (tensorPower n ρ)
          S * Ξ * S = Ξ
      let squaredFidelity {α : Type} [Fintype α] [DecidableEq α]
          (X Y : Square α) : ℝ :=
        (Matrix.trace (CFC.sqrt (CFC.sqrt X * Y * CFC.sqrt X))).re ^ 2
      let marginal (Ξ : Square Output) (i : Fin m) : Square H :=
        fun a b => ∑ x : Output, if x i = a then Ξ x (Function.update x i b) else 0
      let allSiteLoss (ρ : Square A) (Ξ : Square Output) : EReal :=
        ⨅ Γ : jointTargets m ρ, ((1 - squaredFidelity Γ.val Ξ : ℝ) : EReal)
      let oneSiteLoss (ρ : Square A) (Ξ : Square Output) : EReal :=
        ⨅ γ : convexHull ℝ (purifications ρ),
          ⨆ i : Fin m, ((1 - squaredFidelity γ.val (marginal Ξ i) : ℝ) : EReal)
      let worstCaseRisk (loss : Square A → Square Output → EReal)
          (output : Square A → Square Output) : EReal :=
        ⨆ ρ : inputStates, loss ρ.val (output ρ.val)
      ∃ P : Square A → Square PurifiedInput,
        (∀ ρ ∈ inputStates, isRandomPurification ρ (P ρ)) ∧
        (let pc : Square A → Square Output := fun ρ => clone (P ρ)
         let optimal (loss : Square A → Square Output → EReal) : Prop :=
           ∀ J : Square (Output × Input), isAdmissible J →
             worstCaseRisk loss pc ≤
               worstCaseRisk loss (fun ρ => channelOutput J (tensorPower n ρ))
         optimal allSiteLoss ∧ optimal oneSiteLoss)
