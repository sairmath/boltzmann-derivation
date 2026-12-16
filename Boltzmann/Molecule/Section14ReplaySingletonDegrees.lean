module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPieceShapes

/-!
# The Three prefix remains Three under both literal replay maps

Use the existing actual surviving-degree identities at the original
remaining state. This preserves the first-pair prefix used to construct
original free-reference witnesses for Choice 2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section

private theorem readback {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (injective : Function.Injective f) (A : Finset β)
    (selected : ∀ a, f a ∈ A) (V : Finset α) :
    Finset.univ.filter (fun a => f a ∉ A \ V.image f) = V := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected a,
    true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]

/-- Every Three in the supplied native prefix is Three at its literal
free-replay entry on the original input. -/
theorem section14_free_replay_three (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    ∀ (V B : Finset free.incidence.Atom), free.incidence.PieceIsThree V B →
      data.incidence.PieceIsThree (Finset.univ \ (A \ V.image decode)) (B.image decode) := by
  intro free atoms decode V B three
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regFree := generalCutOutputData_isRegular data wf A regular true
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have state := readback decode injective A (fun a => of_decide_eq_true (atoms a).property) V
  obtain ⟨a, singleton, degree⟩ := three
  have member : a ∈ B := by rw [singleton]; exact Finset.mem_singleton_self _
  have same := p1218_actual_free_output_degree_sdiff data wf A (A \ V.image decode) Finset.sdiff_subset a
  rw [state] at same
  have nativeDegree : free.incidence.degreeIn V a = 3 :=
    (free.incidence.pieceDegree_eq_degreeIn wfFree.linePathWellFormed regFree member).symm.trans degree
  refine ⟨decode a, ?_, ?_⟩
  · rw [singleton, Finset.image_singleton]
  · rw [data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
    exact same.symm.trans nativeDegree

/-- The Three prefix on the actual retained output remains Three after
its second, original atom decoding. -/
theorem section14_fixed_replay_three (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (S : Finset data.incidence.Atom) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    ∀ (V B : Finset fixed.incidence.Atom), B ⊆ V → fixed.incidence.PieceIsThree V B →
      data.incidence.PieceIsThree (V.image decode) (B.image decode) := by
  intro fixed atoms decode V B inside three
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  have regFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : fixed.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have state := readback decode injective S selected V
  obtain ⟨a, singleton, degree⟩ := three
  have member : a ∈ B := by rw [singleton]; exact Finset.mem_singleton_self _
  have survives : decode a ∉ S \ V.image decode := fun removed =>
    (Finset.mem_sdiff.mp removed).2 (Finset.mem_image.mpr ⟨a, inside member, rfl⟩)
  have same := p1218_actual_fixed_degree_sdiff data wf regular S (S \ V.image decode) a survives
  have imageInside : V.image decode ⊆ S := by
    intro b inImage
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp inImage
    exact selected c
  rw [state, Finset.sdiff_sdiff_eq_self imageInside] at same
  have nativeDegree : fixed.incidence.degreeIn V a = 3 :=
    (fixed.incidence.pieceDegree_eq_degreeIn wfFixed.linePathWellFormed regFixed member).symm.trans degree
  refine ⟨decode a, ?_, ?_⟩
  · rw [singleton, Finset.image_singleton]
  · rw [data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
    exact same.symm.trans nativeDegree

end
end Boltzmann.Molecule.RawIncidence
