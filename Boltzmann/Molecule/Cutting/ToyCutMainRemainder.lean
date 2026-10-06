module

public import Boltzmann.Molecule.Cutting.ToyCutMainEmptyLinks
public import Boltzmann.Molecule.Cutting.ToyCutEmptyRemainder

/-!
# No complete component remains after the same complete actual main run

The original legal run identifies the final surviving atom set of the
existing macro-first execution. Its actual final state map gives zero
atoms. Independently, the actual execution preserves the explicit source
absence of empty edges. Together these facts eliminate the full native
edge-component carrier of the same remainder. No conclusion about empty
components is inferred from atom count alone, and no different execution
or output list is chosen.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- A supplied complete legal run leaves no actual complete component in
the remainder of its macro-first execution, provided the actual input has
no empty edges. This works for either main-run kind and any initial state. -/
theorem ToyMainRun.toyCut_remainder_empty {M : RawIncidence}
    (hC : M.IsCMolecule) {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin)
    (hfin : fin.up.remaining = ∅)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.up.remaining st.up.remaining).ToyCutIncidenceMap
      data.incidence)
    (hempty : data.incidence.emptyEndEdges = ∅) :
    let actual := M.toyCutMainActions hC st.up.remaining data hdata stateMap
      (steps.map Prod.snd)
    IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 := by
  let actual := M.toyCutMainActions hC st.up.remaining data hdata stateMap
    (steps.map Prod.snd)
  have hatoms : actual.remainder.incidence.atomCount = 0 :=
    (M.toyCutMainResult_atomCount _ actual).trans (by
      rw [run.toyCut_remaining_fold, hfin, Finset.card_empty])
  have noEmpty := (M.toyCutMainActions_emptyEndEdges hC st.up.remaining
    data hdata stateMap (steps.map Prod.snd) hempty).2
  exact ⟨actual.remainder.toy_emptyRemainder_moleculeComponent_isEmpty
      actual.remainderWellFormed hatoms noEmpty,
    actual.remainder.toy_emptyRemainder_moleculeComponent_card
      actual.remainderWellFormed hatoms noEmpty⟩

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- Starting at the original input and its proved initial state map gives
the same actual execution used for Model I output counts, with no complete
component in its final remainder. No Model I shape premise is required. -/
theorem toyCutInitialMainActions_remainder_empty (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    {kind : RawIncidence.ToyMainKind} {U D X : Finset data.incidence.Atom}
    {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun kind U D X data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) (hempty : data.incidence.emptyEndEdges = ∅) :
    let actual := data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 := by
  exact run.toyCut_remainder_empty hC hfin data hdata
    data.incidence.toyCutInitialStateMap hempty

end Boltzmann.Molecule.MoleculeData
