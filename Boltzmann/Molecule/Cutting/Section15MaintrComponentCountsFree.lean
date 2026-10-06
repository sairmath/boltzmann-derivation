module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCountsSeed
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCut
public import Boltzmann.Molecule.Cutting.Section15TransFinalSweep
public import Boltzmann.Molecule.Cutting.Section15TransFinalCarrier

/-!
# Section 15: original seed witnesses on the actual selected free output

Locked source: arXiv:2408.07818v3, Proposition 15.10 proof, page 184.
The working SELECT2 macro and the actual selected free branch are different
complete molecules. Both are decoded through their constructed original
atom/port/bond maps. The seed connectivity and degrees below are transported
through those maps; no output correspondence is a hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Section15MaintrComponentSelection
variable {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
  (orientation : M.BondOrientationWellFormed)

include orientation

/-- Every decoded selected atom connects inside the actual selected set
to an original mark or to an atom whose whole-current-state degree is three. -/
theorem selected_seed_connected (a : M.AtomIn (entry.selected path allC)) :
    ∃ b : M.AtomIn (entry.selected path allC),
      M.SameBondComponentWithin (entry.selected path allC) a b ∧
        (b.1 ∈ entry.marks ∩ entry.component ∨ M.degreeIn entry.before b.1 = 3) := by
  let N := (M.section15Select2Macro entry.before entry.stateMap entry.wellFormed entry.component).incidence
  let T := M.section15Select2MacroOutput entry.before entry.stateMap path allC entry.wellFormed
    entry.component Finset.inter_subset_left (entry.marks ∩ entry.component)
  let decoder := M.section15Select2MacroAtomEquiv entry.before entry.stateMap path allC
    entry.wellFormed entry.component Finset.inter_subset_left
  have selected : entry.selected path allC = T.image (fun n => (decoder n).val) := rfl
  have imageMember : a.val ∈ T.image (fun n => (decoder n).val) := by
    rw [← selected]
    exact a.2
  obtain ⟨n, member, equal⟩ := Finset.mem_image.mp imageMember
  have seed := N.section15Maintr_SELECT2_seed_connected
    (M.section15Select2MacroOrientation entry.before entry.stateMap entry.wellFormed entry.component)
    Finset.univ (N.section15DegreeThreeAtoms Finset.univ)
    (M.section15Select2MacroSelection entry.before entry.stateMap path allC entry.wellFormed
      entry.component Finset.inter_subset_left (entry.marks ∩ entry.component))
    (Finset.filter_subset _ _) (Finset.subset_univ _) ⟨n, member⟩
  obtain ⟨q, seeded, same⟩ := seed
  let lift : N.AtomIn T → M.AtomIn (entry.selected path allC) := fun r =>
    ⟨(decoder r.1).val, by rw [selected]; exact Finset.mem_image.mpr ⟨r.1, r.2, rfl⟩⟩
  have transport : ∀ x y : N.AtomIn T, N.SameBondComponentWithin T x y →
      M.SameBondComponentWithin (entry.selected path allC) (lift x) (lift y) := by
    intro x y connected
    induction connected with
    | rel x y adjacent =>
      exact Relation.EqvGen.rel _ _ ((M.section15MaintrSelectedState_adjacent entry.before
        entry.stateMap path allC entry.wellFormed entry.component Finset.inter_subset_left
        orientation x.1 y.1).mp adjacent)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have initial : lift ⟨n, member⟩ = a := Subtype.ext equal
  refine ⟨lift q, initial ▸ transport _ _ same, ?_⟩
  rcases Finset.mem_union.mp seeded with degreeThree | marked
  · apply Or.inr
    have degree := (Finset.mem_filter.mp degreeThree).2
    rw [M.section15Select2Macro_degree entry.before entry.stateMap path allC entry.wellFormed
      entry.component Finset.inter_subset_left q.1,
      M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) (decoder q.1).2] at degree
    exact degree
  · exact Or.inl ((M.mem_section15Select2MacroSelection entry.before entry.stateMap path allC
      entry.wellFormed entry.component Finset.inter_subset_left _ q.1).mp marked)

/-- The actual selected free branch's component has an actual mark or a
degree-three atom, with exactly the same current degree as its original atom. -/
theorem free_seed_connected
    (r : (M.section15Select2Macro entry.before entry.stateMap entry.wellFormed
      (entry.selected path allC)).incidence.AtomIn Finset.univ) :
    let F := (M.section15Select2Macro entry.before entry.stateMap entry.wellFormed
      (entry.selected path allC)).incidence
    let marks := M.section15Select2MacroSelection entry.before entry.stateMap path allC
      entry.wellFormed (entry.selected path allC)
      ((entry.selected_subset path allC).trans Finset.inter_subset_left)
      (entry.marks ∩ entry.component)
    ∃ b : F.AtomIn Finset.univ, F.SameBondComponentWithin Finset.univ r b ∧
      (b.1 ∈ marks ∨ F.degreeIn Finset.univ b.1 = 3) := by
  dsimp only
  let B := entry.selected path allC
  have inside : B ⊆ entry.before := (entry.selected_subset path allC).trans Finset.inter_subset_left
  let F := (M.section15Select2Macro entry.before entry.stateMap entry.wellFormed B).incidence
  let decoder := M.section15Select2MacroAtomEquiv entry.before entry.stateMap path allC
    entry.wellFormed B inside
  obtain ⟨b, same, marked⟩ := entry.selected_seed_connected path allC orientation (decoder r.1)
  let q := decoder.symm b
  let lift : M.AtomIn B → F.AtomIn Finset.univ := fun a => ⟨decoder.symm a, Finset.mem_univ _⟩
  have transport : ∀ x y : M.AtomIn B, M.SameBondComponentWithin B x y →
      F.SameBondComponentWithin Finset.univ (lift x) (lift y) := by
    intro x y connected
    induction connected with
    | rel x y adjacent =>
      apply Relation.EqvGen.rel
      apply (M.section15MaintrSelectedState_adjacent entry.before entry.stateMap path allC
        entry.wellFormed B inside orientation (decoder.symm x) (decoder.symm y)).mpr
      simpa only [decoder, Equiv.apply_symm_apply] using adjacent
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have initial : lift (decoder r.1) = r := Subtype.ext (decoder.symm_apply_apply r.1)
  refine ⟨lift b, initial ▸ transport _ _ same, ?_⟩
  rcases marked with mark | three
  · apply Or.inl
    apply (M.mem_section15Select2MacroSelection entry.before entry.stateMap path allC
      entry.wellFormed B inside _ _).mpr
    simpa only [decoder, lift, Equiv.apply_symm_apply] using mark
  · apply Or.inr
    have degree := M.section15Select2Macro_degree entry.before entry.stateMap path allC
      entry.wellFormed B inside (decoder.symm b)
    rw [show (M.section15Select2MacroAtomEquiv entry.before entry.stateMap path allC
      entry.wellFormed B inside (decoder.symm b)).val = b.val from
      congrArg Subtype.val (decoder.apply_symm_apply b),
      M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) b.2] at degree
    exact degree.trans three

end Section15MaintrComponentSelection

/-- Full actual atom components inject into genuine marks when every
component has a mark or a degree-three witness. No native empty-end
component or physical good/bad count is part of this atom-component bound. -/
theorem section15Maintr_full_component_count_le_marks (M : RawIncidence) (marks : Finset M.Atom)
    (witness : ∀ r : M.AtomIn Finset.univ, ∃ b : M.AtomIn Finset.univ,
      M.SameBondComponentWithin Finset.univ r b ∧
        (b.1 ∈ marks ∨ M.degreeIn Finset.univ b.1 = 3)) :
    (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      ∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4)).card ≤ marks.card := by
  let fullComponents := Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
    ∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4)
  have marked (c : ↥fullComponents) : ∃ b : M.AtomIn Finset.univ,
      b.1 ∈ marks ∧ M.atomBondComponent Finset.univ b = c.1 := by
    let r := Quotient.out c.1
    obtain ⟨b, same, either⟩ := witness r
    have component : M.atomBondComponent Finset.univ b = c.1 :=
      ((M.bondComponentMk_eq_iff Finset.univ r b).mpr same).symm.trans (Quotient.out_eq c.1)
    refine ⟨b, ?_, component⟩
    rcases either with mark | three
    · exact mark
    · have member := (M.toy_mem_bondComponentAtoms Finset.univ c.1 b).mpr component
      have four := (Finset.mem_filter.mp c.2).2 b.1 member
      omega
  let mark (c : ↥fullComponents) := Classical.choose (marked c)
  have spec (c : ↥fullComponents) := Classical.choose_spec (marked c)
  let map : ↥fullComponents → M.AtomIn marks := fun c => ⟨(mark c).1, (spec c).1⟩
  have injective : Function.Injective map := by
    intro c e same
    have original : (mark c).val = (mark e).val := congrArg (fun n : M.AtomIn marks => n.val) same
    have atom : mark c = mark e := Subtype.ext original
    exact Subtype.ext ((spec c).2.symm.trans
      ((congrArg (M.atomBondComponent Finset.univ) atom).trans (spec e).2))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective map injective

end
end Boltzmann.Molecule.RawIncidence
