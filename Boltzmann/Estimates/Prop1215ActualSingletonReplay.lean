module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPieceShapes
public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeShapes

/-!
# Exact Three/Four singleton shapes along both literal output replays

At any supplied native state, the actual free replay retains the outside
atoms and the fixed replay uses the literal state image. Their piece
degrees agree with the original degrees, so Three/Four singletons retain
their exact original classification. No phase assumption is involved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- A supplied Three/Four piece of an actual free output remains a
Three/Four singleton in its literal original chronological replay. -/
theorem q1215_actual_free_singleton_replay
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    ∀ (S B : Finset free.incidence.Atom), B ⊆ S →
      (free.incidence.PieceIsThree S B ∨ free.incidence.PieceIsFour S B) →
      data.incidence.PieceIsThree (Finset.univ \ (A \ S.image decode)) (B.image decode) ∨
        data.incidence.PieceIsFour (Finset.univ \ (A \ S.image decode)) (B.image decode) := by
  classical
  intro free atoms decode S B _contained shape
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have state : Finset.univ.filter (fun a => decode a ∉ A \ S.image decode) = S := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have degrees (a : free.incidence.Atom) (member : a ∈ B) :
      free.incidence.pieceDegree S B a =
        data.incidence.pieceDegree (Finset.univ \ (A \ S.image decode)) (B.image decode) (decode a) := by
    rw [free.incidence.pieceDegree_eq_degreeIn
      (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
      (generalCutOutputData_isRegular data wf A regular true) member,
      data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
        (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
    have degree := p1218_actual_free_output_degree_sdiff data wf A (A \ S.image decode) Finset.sdiff_subset a
    rwa [state] at degree
  rcases shape with ⟨a, single, degree⟩ | ⟨a, single, degree⟩
  · exact Or.inl ⟨decode a, by rw [single, Finset.image_singleton],
      (degrees a (by rw [single]; simp)).symm.trans degree⟩
  · exact Or.inr ⟨decode a, by rw [single, Finset.image_singleton],
      (degrees a (by rw [single]; simp)).symm.trans degree⟩

/-- A supplied Three/Four piece of the actual fixed output remains a
Three/Four singleton in its literal original state-and-piece image. -/
theorem q1215_actual_fixed_singleton_replay
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    ∀ (S B : Finset fixed.incidence.Atom), B ⊆ S →
      (fixed.incidence.PieceIsThree S B ∨ fixed.incidence.PieceIsFour S B) →
      data.incidence.PieceIsThree (S.image decode) (B.image decode) ∨
        data.incidence.PieceIsFour (S.image decode) (B.image decode) := by
  classical
  intro fixed atoms decode S B contained shape
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have selected (a : fixed.incidence.Atom) : decode a ∈ A := by simpa using (atoms a).property
  have state : Finset.univ.filter (fun a => decode a ∉ A \ S.image decode) = S := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected a,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have originalState : A \ (A \ S.image decode) = S.image decode := by
    apply Finset.sdiff_sdiff_eq_self
    intro a member
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
    exact selected b
  have degrees (a : fixed.incidence.Atom) (member : a ∈ B) :
      fixed.incidence.pieceDegree S B a =
        data.incidence.pieceDegree (S.image decode) (B.image decode) (decode a) := by
    rw [fixed.incidence.pieceDegree_eq_degreeIn
      (generalCutOutputData_wellFormed data wf Aᶜ false).linePathWellFormed
      (generalCutOutputData_isRegular data wf Aᶜ regular false) member,
      data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
        (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
    have survives : decode a ∉ A \ S.image decode :=
      fun bad => (Finset.mem_sdiff.mp bad).2 (Finset.mem_image.mpr ⟨a, contained member, rfl⟩)
    have degree := p1218_actual_fixed_degree_sdiff data wf regular A (A \ S.image decode) a survives
    rwa [state, originalState] at degree
  rcases shape with ⟨a, single, degree⟩ | ⟨a, single, degree⟩
  · exact Or.inl ⟨decode a, by rw [single, Finset.image_singleton],
      (degrees a (by rw [single]; simp)).symm.trans degree⟩
  · exact Or.inr ⟨decode a, by rw [single, Finset.image_singleton],
      (degrees a (by rw [single]; simp)).symm.trans degree⟩

end Boltzmann.HardSphere
