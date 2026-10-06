module

public import Boltzmann.Molecule.Cutting.Section15GrowthCutPhaseShapes

/-!
# Exact {33A}/{4} counts for one later ordered growth phase

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), page 186.
Only the distinguished activation atom can be paired, and its first pair
removes it permanently. The actual complete replay therefore emits exactly
one {33A} and no {4} for this phase. This is a local full-working-carrier
result, not the full source sequence, its X cleanup, or physical goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Every other original atom survives exactly when it was present and
does not occur in the recorded insertion list. -/
theorem section15GrowthCutPhase_mem_remaining_iff (M : RawIncidence)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom)
    {q : M.Atom} (different : q ≠ m) :
    q ∈ (M.section15GrowthCutPhase m S added).2 ↔ q ∈ S ∧ q ∉ added := by
  induction added generalizing S with
  | nil => simp only [section15GrowthCutPhase, List.not_mem_nil, not_false_eq_true, and_true]
  | cons n rest ih =>
      change q ∈ (M.section15GrowthCutPhase m
        (S \ (M.section15GrowthCutAction m n S).atoms) rest).2 ↔ _
      rw [ih]
      unfold section15GrowthCutAction
      split <;> simp only [ToyMainAction.atoms, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, List.mem_cons, different, or_false, not_or]
      all_goals tauto

/-- The terminal carrier removes exactly the grown base and the one
forced partner, preserving every other original atom. -/
theorem Section15OneBondGrowth.cutPhase_exact_remaining
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation (M.section15X orientation A ∪ A) added B)
    {m : M.Atom} (active : m ∈ M.section15XZero orientation B) :
    (M.section15GrowthCutPhase m
      (Finset.univ \ (M.section15X orientation A ∪ A)) added).2 =
      Finset.univ \ insert m B := by
  have missing := growth.cutPhase_activation_removed path acyclic allC full top bottom noTwo active
  ext q
  by_cases different : q = m
  · subst q
    simp only [missing, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert_self,
      not_true_eq_false, and_false]
  · rw [M.section15GrowthCutPhase_mem_remaining_iff m _ added different, growth.final_eq]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union, List.mem_toFinset, different, false_or, not_or]

private theorem singleton_not_thirtyThreeA (S : Finset M.Atom) (n : M.Atom) :
    ¬ M.PieceIsThirtyThreeA S {n} := by
  intro shape
  have card := M.card_eq_two_of_pieceIsThirtyThree shape.1
  simp only [Finset.card_singleton] at card
  omega

private theorem no_partner_count_zero (m : M.Atom) (S : Finset M.Atom)
    (added : List M.Atom) (missing : m ∉ S) :
    ((M.section15GrowthCutPhase m S added).1.filter
      (fun entry => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)).length = 0 := by
  induction added generalizing S with
  | nil => rfl
  | cons n rest ih =>
      have noPair : ¬ (m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3) :=
        fun h => missing h.1
      have next := ih (S \ {n}) (fun member => missing (Finset.mem_sdiff.mp member).1)
      simp only [section15GrowthCutPhase, section15GrowthCutAction, ite_eq_right noPair]
      rw [List.filter_cons_of_neg (by
        simpa only [ToyMainAction.atoms, decide_eq_true_eq] using singleton_not_thirtyThreeA S n)]
      exact next

/-- The literal control algorithm can emit at most one {33A}, even before
the geometric argument establishing that its selected pair is of A-type. -/
theorem section15GrowthCutPhase_thirtyThreeA_count_le_one (M : RawIncidence)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom) :
    ((M.section15GrowthCutPhase m S added).1.filter
      (fun entry => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)).length ≤ 1 := by
  induction added generalizing S with
  | nil => simp [section15GrowthCutPhase]
  | cons n rest ih =>
      by_cases pair : m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3
      · have tailZero := no_partner_count_zero m (S \ {n, m}) rest (by simp)
        simp only [section15GrowthCutPhase, section15GrowthCutAction, ite_eq_left pair]
        rw [List.filter_cons]
        split
        · change ((M.section15GrowthCutPhase m (S \ {n, m}) rest).1.filter
            (fun entry => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)).length + 1 ≤ 1
          rw [tailZero]
        · change ((M.section15GrowthCutPhase m (S \ {n, m}) rest).1.filter
            (fun entry => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)).length ≤ 1
          rw [tailZero]
          exact Nat.zero_le _
      · simp only [section15GrowthCutPhase, section15GrowthCutAction, ite_eq_right pair]
        rw [List.filter_cons_of_neg (by
          simpa only [ToyMainAction.atoms, decide_eq_true_eq] using singleton_not_thirtyThreeA S n)]
        exact ih (S \ {n})

/-- The same literal complete-molecule replay emits exactly one {33A} and
zero {4}; neither numerical result is an input hypothesis. -/
theorem Section15OneBondGrowth.cutPhase_actual_exact_counts
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation (M.section15X orientation A ∪ A) added B)
    (w : M.Section15TransversalWitness B) {m : M.Atom}
    (active : m ∈ M.section15XZero orientation B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X orientation A ∪ A))
      (Finset.univ \ (M.section15X orientation A ∪ A))).ToyCutIncidenceMap data.incidence) :
    let outputs := (M.section15GrowthCutPhase_actual allC m
      (Finset.univ \ (M.section15X orientation A ∪ A)) added data wf stateMap).outputs
    section15ActualOutputCount (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs = 1 ∧
      section15ActualOutputCount (fun N => N.PieceIsFour Finset.univ Finset.univ) outputs = 0 := by
  have lower := growth.cutPhase_actual_gain path acyclic allC full top bottom noTwo
    w active data wf stateMap
  have outside := ((M.mem_section15XZero orientation B m).mp active).1
  have removed : Disjoint (Finset.univ \ (M.section15X orientation A ∪ A))
      (M.section15X orientation A ∪ A) := Finset.disjoint_left.mpr
    (fun _ member inside => (Finset.mem_sdiff.mp member).2 inside)
  have live : B \ (M.section15X orientation A ∪ A) ⊆
      Finset.univ \ (M.section15X orientation A ∪ A) :=
    Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _)
  have valid := growth.cutPhase_valid_no_four path acyclic allC top bottom outside removed live
  have paired := M.section15GrowthCutPhase_actual_output_shapes path allC m _ added
    (fun entry member => (valid entry member).2.1) data wf stateMap
  have count := section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × ToyMainAction M => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)
    (paired.imp (fun _ _ h => h.2.2.2.1))
  have upper := M.section15GrowthCutPhase_thirtyThreeA_count_le_one m
    (Finset.univ \ (M.section15X orientation A ∪ A)) added
  rw [← count] at upper
  exact ⟨Nat.le_antisymm upper lower.1, lower.2⟩

end
end Boltzmann.Molecule.RawIncidence
