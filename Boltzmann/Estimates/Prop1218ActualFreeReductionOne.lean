module

public import Boltzmann.Estimates.Prop1218ActualFreeGoodAReflection

/-!
# Original Reduction 1 holds on the actual physical free output

Every later native 33A retains its original classification. Original
Reduction 1 makes that literal original piece good; shape exclusion forces
its Good33A branch. Lift its actual witnesses through the same selected
ports and physical phase reader. Thus native Reduction 1 is derived from
the prescribed original D, rather than supplied as a separate oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Original Reduction 1 supplies every later 33A on the same actual
free output, using the physical read of that same original D. -/
theorem q1218_actual_free_original_reductionOne
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ H : Finset data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset data.incidence.Atom, B ⊆ H →
        data.incidence.PieceIsThirtyThreeA H B → data.incidence.IsGoodPiece H B D) :
    let free := generalCutOutputData data wf A true
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ H B : Finset free.incidence.Atom, B ⊆ H →
      free.incidence.PieceIsThirtyThreeA H B → free.incidence.IsGoodPiece H B nativeD := by
  intro free nativeD H B contained shape
  let atoms := generalCutOutputAtomEquiv data wf A true
  let decode := fun a : free.incidence.Atom => (atoms a).val
  let E := A \ H.image decode
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have state : (Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ E)) = H := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have originalShape := p1218_actual_free_thirtyThreeA data wf regular A E Finset.sdiff_subset B
  rw [state] at originalShape
  have literalShape := originalShape contained shape
  have originalInside : B.image decode ⊆ Finset.univ \ E := by
    intro a member
    obtain ⟨b, bMember, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    have survives : b ∈ Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ E) := by
      rw [state]
      exact contained bMember
    exact (Finset.mem_filter.mp survives).2
  have originalGood := reductionOne (Finset.univ \ E) (Finset.subset_univ _)
    (B.image decode) originalInside literalShape
  have originalGoodA : data.incidence.GoodThirtyThreeA (Finset.univ \ E) (B.image decode) D := by
    by_contra absent
    exact data.incidence.not_isNormalPiece_of_isGoodPiece originalGood
      (Or.inr (Or.inr ⟨literalShape, absent⟩))
  have reflected := q1218_actual_free_goodThirtyThreeA_reflect data wf regular A E
    Finset.sdiff_subset convex D B
  rw [state] at reflected
  exact Or.inr (Or.inl (reflected shape originalGoodA))

end Boltzmann.HardSphere
