module

public import Boltzmann.Molecule.Cutting.Section15ClosureCutActual

/-!
# Qualified closure cleanup after the genuine activation pair

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
page 186. The growth phase has removed exactly `insert m A`. Starting at
that same original carrier, this constructs the qualified upper-lowest /
lower-highest cleanup and proves its exact actual two-count and survivors.
The mixed-closure printed global-lowest instruction is not identified
with this qualified order. No physical-goodness conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem partner_inside (h : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {m : M.Atom} (active : m ∈ M.section15XZero h A) :
    insert m A ⊆ M.section15X h A ∪ A :=
  Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _
    (M.section15XStage_subset h A 0 active), Finset.subset_union_right⟩

/-- The same chosen finite qualified order, with the partner already absent. -/
def section15ClosureCutAfterPartnerOrder (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {m : M.Atom} (active : m ∈ M.section15XZero h A) : List M.Atom :=
  M.section15ClosureCutOrder h acyclic top bottom w (Finset.subset_insert m A)
    (partner_inside h active)

theorem section15ClosureCutAfterPartnerOrder_spec (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {m : M.Atom} (active : m ∈ M.section15XZero h A) :
    M.Section15ClosureCutRun h A (insert m A)
      (M.section15ClosureCutAfterPartnerOrder h acyclic top bottom w active)
      (M.section15X h A ∪ A) :=
  M.section15ClosureCutOrder_spec h acyclic top bottom w (Finset.subset_insert m A)
    (partner_inside h active)

/-- Literal actual complete-molecule cleanup, retaining its exact original
remainder incidence map. No new cut of the whole working carrier is made. -/
def section15ClosureCutAfterPartner (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {m : M.Atom} (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ insert m A)
      (Finset.univ \ insert m A)).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult (Finset.univ \ (M.section15X h A ∪ A)) :=
  (M.section15ClosureCutAfterPartnerOrder_spec h acyclic top bottom w active).actual
    allC data wf stateMap

private theorem closure_card_difference (h : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {m : M.Atom} (active : m ∈ M.section15XZero h A) :
    (M.section15X h A ∪ A).card - (insert m A).card = (M.section15X h A).card - 1 := by
  have outside := ((M.mem_section15XZero h A m).mp active).1
  have disjoint : Disjoint (M.section15X h A) A :=
    Finset.disjoint_left.mpr (fun _ member old => M.section15X_not_mem h A member old)
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_insert_of_notMem outside]
  omega

private theorem two_excluded (N : RawIncidence) {S A : Finset N.Atom}
    (two : N.PieceIsTwo S A) :
    N.PieceIsElementary S A ∧ ¬ N.PieceIsFour S A ∧
      ¬ N.PieceIsThirtyThree S A ∧ ¬ N.PieceIsFortyFour S A := by
  refine ⟨N.pieceIsElementary_of_pieceIsTwo two, ?_, ?_, ?_⟩
  · rintro ⟨m, mEq, degree⟩
    obtain ⟨n, nEq, nDegree, _⟩ := two
    have equal := Finset.singleton_injective (nEq.symm.trans mEq)
    subst m
    omega
  · intro shape
    have one := N.card_eq_one_of_pieceIsTwo two
    have two := N.card_eq_two_of_pieceIsThirtyThree shape
    omega
  · intro shape
    have one := N.card_eq_one_of_pieceIsTwo two
    have two := N.card_eq_two_of_pieceIsFortyFour shape
    omega

/-- All actual outputs, their exact number, and their shape exclusions
for the very same constructed cleanup after the genuine paired partner. -/
theorem section15ClosureCutAfterPartner_spec (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {m : M.Atom} (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ insert m A)
      (Finset.univ \ insert m A)).ToyCutIncidenceMap data.incidence) :
    let actual := M.section15ClosureCutAfterPartner h acyclic allC top bottom w active data wf stateMap
    actual.outputs.length = (M.section15X h A).card - 1 ∧
      section15ActualOutputCount (fun N => N.PieceIsTwo Finset.univ Finset.univ)
        actual.outputs = (M.section15X h A).card - 1 ∧
      (∀ output ∈ actual.outputs,
        output.incidence.PieceIsTwo Finset.univ Finset.univ ∧
        output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
        ¬ output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ∧
        ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
      actual.remainder.incidence.atomCount = (Finset.univ \ (M.section15X h A ∪ A)).card := by
  let run := M.section15ClosureCutAfterPartnerOrder_spec h acyclic top bottom w active
  let nextWitness := w.insertActivated h top bottom active
  have geometry := run.actual_twos path acyclic allC full top bottom
    (Finset.subset_insert m A) nextWitness data wf stateMap
  have count := run.actual_two_count path acyclic allC full top bottom
    (Finset.subset_insert m A) nextWitness data wf stateMap
  rw [closure_card_difference h active] at count
  have card := run.card_eq (Finset.subset_insert m A)
  have difference := closure_card_difference h active
  have length : (M.section15ClosureCutAfterPartnerOrder h acyclic top bottom w active).length =
      (M.section15X h A).card - 1 := by omega
  dsimp only
  refine ⟨geometry.1.trans length, count, ?_, ?_⟩
  · intro output member
    have two := geometry.2 output member
    exact ⟨two, two_excluded output.incidence two⟩
  · exact M.toyCutMainResult_atomCount _ _

end
end Boltzmann.Molecule.RawIncidence
