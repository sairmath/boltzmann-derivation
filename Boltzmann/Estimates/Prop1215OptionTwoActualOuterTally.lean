module

public import Boltzmann.Estimates.Prop1215OptionTwoOuterGeometry
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentUpDownComposition

/-!
# The actual outer Option 2 branch, in its printed order

Use the original Definition 12.14 first selection and complementary
above/below sets. Construct the two actual outputs and one UP/DOWN
execution on each. Preserve the same source tally, both literal replay
lists, additive Four count and original component charges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The original Option 2 outer geometry constructs the full actual
UP/DOWN execution on the complement of its first free selection. -/
theorem q1215_option2_actual_outer_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper)
    (Y : Finset data.incidence.Atom) :
    let first := data.incidence.definition1214Option2CutFirst
      wf.linePathWellFormed.bondOrientation R lower upper Y
    let above := definition1214Option2CutAbove R upper
    let fixed := generalCutOutputData data wf firstᶜᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf firstᶜᶜ false
    let atoms := generalCutOutputAtomEquiv data wf firstᶜᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ above)
    let up := generalCutOutputData fixed wfFixed B true
    let down := generalCutOutputData fixed wfFixed Bᶜᶜ false
    let upAtoms := generalCutOutputAtomEquiv fixed wfFixed B true
    let downAtoms := generalCutOutputAtomEquiv fixed wfFixed Bᶜᶜ false
    let upDecode := fun a : up.incidence.Atom => (upAtoms a).val
    let downDecode := fun a : down.incidence.Atom => (downAtoms a).val
    ∃ (upSteps : List (UpState up.incidence × Finset up.incidence.Atom))
        (upFin : UpState up.incidence) (upT : up.incidence.proposition1217Tally)
        (downFin : DownState down.incidence) (t f p : ℕ)
        (downT : down.incidence.proposition1217Tally)
        (P : fixed.incidence.proposition1217Run) (Q T : fixed.incidence.proposition1217Tally)
        (R : data.incidence.proposition1217Tally),
      up.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ upSteps upFin ∧ upFin.remaining = ∅ ∧
      upT.start = Finset.univ ∧ upT.steps = up.incidence.proposition1218UpCutSteps upSteps ∧
      down.incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ downFin t f p ∧ downFin.remaining = ∅ ∧
      downT.start = Finset.univ ∧ downT.fourCount = f ∧
      P.start = Finset.univ ∧ P.remaining = Bᶜ ∧
      P.steps = upT.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image upDecode), sa.2.image upDecode)) ∧
      Q.start = Bᶜ ∧ Q.steps = downT.steps.map (fun sa => (sa.1.image downDecode, sa.2.image downDecode)) ∧
      T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧
      T.fourCount = upT.fourCount + downT.fourCount ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      R.start = firstᶜ ∧ R.steps = T.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = T.fourCount ∧ R.thirtyThreeBCount = 0 ∧ R.fortyFourCount = 0 ∧
      R.fourCount ≤ data.incidence.bondComponentNumber above +
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
            data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ firstᶜ)).card ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro first above
  obtain ⟨_partition, inside, remaining, noTop, noBottom⟩ :=
    q1215_option2_actual_outer_geometry wf.linePathWellFormed full
      wf.linePathWellFormed.bondOrientation R empty ordered lower upper loHi Y
  have lowerGuard : data.incidence.NoCBottomFixedEndIn (firstᶜ \ above) (firstᶜ \ above) := by
    rw [remaining]
    exact noBottom
  exact q1215_actual_current_up_down_source_tally data wf regular noTwo
    firstᶜ above inside noTop lowerGuard

end Boltzmann.HardSphere
