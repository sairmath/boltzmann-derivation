module

public import Boltzmann.Estimates.Section14ActualFixedGoodPair

/-!
# Pull the recorded original good pair through the actual fixed output

The exact remaining state and pair are lifted by the actual atom decoder.
Existing shape and good-pair readers retain the original pair on the SAME
image support. This is the recursive step used by the Section 14 far gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open OvSegment.GeneralCutOriginalFactors
noncomputable section

/-- The SAME original recorded pair and its contact-supported goodness
survive the fixed cut at precisely the lifted remaining state. -/
theorem section14_fixed_pair_pullback
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S V A : Finset data.incidence.Atom) (stateInside : V ⊆ S) (pieceInside : A ⊆ V)
    (shape : data.incidence.PieceIsThirtyThreeA V A) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let lift := fun B : Finset data.incidence.Atom => Finset.univ.filter (fun a : F.incidence.Atom => decode a ∈ B)
    F.incidence.PieceIsThirtyThreeA (lift V) (lift A) ∧
      ∀ (d : ℕ) (epsilon : ℝ) (original : data.incidence.Definition73AtomBranchPresentationFamily)
        (support : Set (Definition94Variables d data.incidence)),
        (∀ state ∈ support, ∀ a, state ∈ (original a).definition73RegularContactStateSet epsilon) →
        (GoodnessContext.mk epsilon support data.links data.layers).IsGoodThirtyThreeA
          ((CutComponent.remainderOf data.incidence V).piece A) →
        let read := fun state : Definition94Variables d data.incidence => generalCutOutputState data wf Sᶜ false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Sᶜ state)
        (GoodnessContext.mk epsilon (read '' support) F.links F.layers).IsGoodThirtyThreeA
          ((CutComponent.remainderOf F.incidence (lift V)).piece (lift A)) := by
  intro F atoms decode lift
  have selected (a : F.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have nativeState : Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ S \ V) = lift V := by
    ext a
    simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, not_not]
  have originalState : S \ (S \ V) = V := Finset.sdiff_sdiff_eq_self stateInside
  have image : (lift A).image decode = A := by
    ext a
    constructor
    · rintro member
      obtain ⟨b, kept, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp kept).2
    · intro member
      let b := atoms.symm ⟨a, by simpa using stateInside (pieceInside member)⟩
      have decoded : decode b = a := congrArg Subtype.val (atoms.apply_symm_apply _)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decoded.symm ▸ member⟩, decoded⟩
  have contained : lift A ⊆ Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ S \ V) := by
    rw [nativeState]
    intro a member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pieceInside (Finset.mem_filter.mp member).2⟩
  have pair := q1217_actual_fixed_thirtyThreeA_iff data wf regular S (S \ V) (lift A) contained
  change (F.incidence.PieceIsThirtyThreeA _ (lift A) ↔
    data.incidence.PieceIsThirtyThreeA (S \ (S \ V)) ((lift A).image decode)) at pair
  rw [nativeState, originalState, image] at pair
  refine ⟨pair.mpr shape, ?_⟩
  intro d epsilon original support contacts good
  have result := section14_actual_fixed_good_thirtyThreeA data wf regular S (S \ V)
    epsilon original support contacts (lift A) contained
  change (GoodnessContext.mk epsilon support data.links data.layers).IsGoodThirtyThreeA
    ((CutComponent.remainderOf data.incidence (S \ (S \ V))).piece ((lift A).image decode)) →
    (GoodnessContext.mk epsilon _ F.links F.layers).IsGoodThirtyThreeA
      ((CutComponent.remainderOf F.incidence (Finset.univ.filter (fun a => decode a ∉ S \ V))).piece (lift A)) at result
  rw [originalState, nativeState, image] at result
  exact result good

end
end Boltzmann.HardSphere
