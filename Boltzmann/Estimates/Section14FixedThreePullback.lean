module

public import Boltzmann.Estimates.Prop1217ActualFixedSingletonShapes

/-!
# Pull back the recorded original Three through the actual fixed branch

This is the recursive shape step for the actual Section 14 tally. The
remaining original state and its singleton are pulled through the literal
atom equivalence; no native Three hypothesis is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
noncomputable section

/-- The same original singleton Three survives the actual fixed cut, at
its exact pulled-back state and literal native atom. -/
theorem section14_fixed_three_pullback
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S V : Finset data.incidence.Atom) (inside : V ⊆ S) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let lift := fun A : Finset data.incidence.Atom =>
      Finset.univ.filter (fun a : F.incidence.Atom => decode a ∈ A)
    ∀ a : F.incidence.Atom, decode a ∈ V →
      data.incidence.PieceIsThree V {decode a} →
      F.incidence.PieceIsThree (lift V) {a} := by
  intro F atoms decode lift a member shape
  have selected (b : F.incidence.Atom) : decode b ∈ S := by
    simpa using (atoms b).property
  have nativeState : Finset.univ.filter (fun b : F.incidence.Atom => decode b ∉ S \ V) = lift V := by
    ext b
    simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, selected b, true_and, not_not]
  have originalState : S \ (S \ V) = V := Finset.sdiff_sdiff_eq_self inside
  have contained : ({a} : Finset F.incidence.Atom) ⊆
      Finset.univ.filter (fun b : F.incidence.Atom => decode b ∉ S \ V) := by
    rw [nativeState]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, member⟩)
  have singles := q1217_actual_fixed_singleton_shapes data wf regular S (S \ V) {a} contained
  change (data.incidence.PieceIsTwo (S \ (S \ V)) (({a} : Finset F.incidence.Atom).image decode) → _) ∧ _ at singles
  rw [nativeState, originalState, Finset.image_singleton] at singles
  exact singles.2.1 shape

end
end Boltzmann.HardSphere
