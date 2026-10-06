module

public import Boltzmann.Estimates.Prop1217ActualTallyComponents
public import Boltzmann.Estimates.Prop97ActualRecLargeMarkedFreeCutProfiles

/-!
# Exceptional inventory of the same Case B owner output

Transport the two zero exceptional counters of the supplied selected marked
tally through its original general-free carrier map. The retained origins
of the same refinement output then exclude both exceptional shapes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem c12SameOwnerRefinedExceptionalInventory
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (T : M.proposition1217Tally)
    (noB : T.thirtyThreeBCount = 0) (no44 : T.fortyFourCount = 0)
    (output : M.CutMolecule)
    (origins : ∀ Z ∈ output, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents T) :
    ∀ Z ∈ output, ¬ Z.IsThirtyThreeB ∧ ¬ Z.IsFortyFour := by
  have tallyInventory : ∀ Z ∈ q1217TallyComponents T,
      ¬ Z.IsThirtyThreeB ∧ ¬ Z.IsFortyFour := by
    intro Z member
    obtain ⟨sa, atStep, rfl⟩ := List.mem_map.mp member
    constructor
    · intro bad
      have raw := (CutComponent.piece_remainderOf_isThirtyThreeB_iff
        M path acyclic regular sa.1 sa.2).mp bad
      exact (List.countP_eq_zero.mp noB) sa atStep (decide_eq_true raw)
    · intro bad
      have raw := (CutComponent.piece_remainderOf_isFortyFour_iff
        M path acyclic regular sa.1 sa.2).mp bad
      exact (List.countP_eq_zero.mp no44) sa atStep (decide_eq_true raw)
  intro Z member
  constructor
  · intro bad
    obtain ⟨a, b, different, atoms, _bond, _first, _second⟩ := bad.1
    have card : Z.atoms.card = 2 := by rw [atoms, Finset.card_pair different]
    exact (tallyInventory Z (origins Z member (by simpa only [card] using Nat.le_refl 2))).1 bad
  · intro bad
    have card : Z.atoms.card = 2 := by
      obtain ⟨a, b, different, atoms, _bond, _first, _second⟩ := bad
      rw [atoms, Finset.card_pair different]
    exact (tallyInventory Z (origins Z member (by simpa only [card] using Nat.le_refl 2))).2 bad

/-- The same selected tally's zero counters exclude exceptional components
from the same supplied refinement output, using its retained origins. -/
theorem c12_recLarge_same_owner_exceptional_inventory
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let F := generalCutOutputData data wf Y true
    ∀ T : (data.toyCutOutput wf Y true).incidence.proposition1217Tally,
      T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
      let actualT := q97ActualMarkedGeneralFreeTally data wf R empty ordered lower upper X T
      ∀ output : F.incidence.CutMolecule,
        (∀ Z ∈ output, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents actualT) →
        ∀ Z ∈ output, ¬ Z.IsThirtyThreeB ∧ ¬ Z.IsFortyFour := by
  intro Y F T noB no44 actualT output origins
  have readback := q97_actual_marked_general_free_tally_readback data wf R empty
    ordered lower upper X T
  have wfF : F.WellFormed := generalCutOutputData_wellFormed data wf Y true
  have regularF : F.incidence.IsRegular :=
    GeneralCutOutputRegular.generalCutOutputData_isRegular data wf Y regular true
  exact c12SameOwnerRefinedExceptionalInventory wfF.linePathWellFormed wfF.parentAcyclic
    regularF actualT (readback.2.2.2.1.trans noB) (readback.2.2.2.2.1.trans no44)
    output origins

end

end Boltzmann.HardSphere.Proposition97Qualified
