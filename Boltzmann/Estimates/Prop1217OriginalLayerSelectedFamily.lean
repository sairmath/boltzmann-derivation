module

public import Boltzmann.Estimates.Prop1217OriginalPrimitivePairComponent
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectTrace

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem layer_parent_path
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {a b : data.incidence.Atom} (path : Relation.TransGen data.incidence.Parent a b) :
    ∀ ha : a ∈ data.layers.atomsAt layer, ∀ hb : b ∈ data.layers.atomsAt layer,
      data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction path using Relation.TransGen.trans_induction_on with
  | single edge =>
    intro ha hb
    exact Relation.EqvGen.rel _ _ (Or.inl edge)
  | @trans a b c first last ih₁ ih₂ =>
    intro ha hc
    have above := wf.layerWellFormed.atomLayer_le_of_precedes first
    have below := wf.layerWellFormed.atomLayer_le_of_precedes last
    rw [(data.layers.mem_atomsAt layer a).mp ha] at above
    rw [(data.layers.mem_atomsAt layer c).mp hc] at below
    have hb : b ∈ data.layers.atomsAt layer :=
      (data.layers.mem_atomsAt layer b).mpr (Subtype.ext (le_antisymm above below))
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb) (ih₂ hb hc)

private theorem layer_ovAdjacent_same_component
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {a b : data.incidence.Atom} (ha : a ∈ data.layers.atomsAt layer)
    (hb : b ∈ data.layers.atomsAt layer)
    (adjacent : data.incidence.proposition1218OvAdjacentIn Finset.univ a b) :
    data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases adjacent with forward | backward
  · exact layer_parent_path data wf layer (data.incidence.precedes_of_ovParent wf.linePathWellFormed
      (data.incidence.ovParent_of_ovParentIn forward)) ha hb
  · exact Relation.EqvGen.symm _ _ (layer_parent_path data wf layer
      (data.incidence.precedes_of_ovParent wf.linePathWellFormed
        (data.incidence.ovParent_of_ovParentIn backward)) hb ha)

private theorem univ_ovParentIn_of_ovParent (M : RawIncidence) {a b : M.Atom}
    (different : a ≠ b) (parent : M.OvParent a b) : M.OvParentIn Finset.univ a b := by
  obtain ⟨upper, lower, up, low, chain⟩ := parent
  obtain ⟨port, owner, side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp up
  refine ⟨port, owner, side, fun _ _ => Finset.mem_univ _, different.symm,
    Or.inl ⟨side, lower, low, ?_⟩⟩
  rwa [edge]

/-- The original selected restricted-layer components themselves form
the actual SELECT family used to rebase and assemble the real local runs. -/
theorem q1217_original_layer_selected_selectFamily
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (selected : Finset (data.incidence.BondComponent (data.layers.atomsAt layer))) :
    let L := data.layers.atomsAt layer
    let F := selected.image (data.incidence.componentOfClass L)
    data.incidence.proposition1218StageThreeSelectFamily Finset.univ L F := by
  intro L F
  constructor
  · intro A member
    obtain ⟨c, _selected, rfl⟩ := Finset.mem_image.mp member
    refine ⟨?_, data.incidence.componentOfClass_subset L c, ?_⟩
    · refine ⟨(Quotient.out c).val, ?_⟩
      apply (data.incidence.mem_componentOfClass L c _).mpr
      exact ⟨(Quotient.out c).property, Quotient.out_eq c⟩
    · intro a b
      have convert : ∀ x y : data.incidence.AtomIn (data.incidence.componentOfClass L c),
          data.incidence.SameBondComponentWithin (data.incidence.componentOfClass L c) x y →
          data.incidence.proposition1218SameOvComponentWithin Finset.univ
            (data.incidence.componentOfClass L c) x y := by
        intro x y h
        induction h with
        | rel x y adjacent =>
          rcases adjacent with forward | backward
          · exact Relation.EqvGen.rel _ _ (Or.inl (univ_ovParentIn_of_ovParent data.incidence
              (wf.parentAcyclic.parent_ne forward) (data.incidence.ovParent_of_parent forward)))
          · exact Relation.EqvGen.rel _ _ (Or.inr (univ_ovParentIn_of_ovParent data.incidence
              (wf.parentAcyclic.parent_ne backward) (data.incidence.ovParent_of_parent backward)))
        | refl x => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
      exact convert a b (data.incidence.lemma127_isConnectedIn_componentOfClass L c a b)
  · intro A memberA B memberB different
    obtain ⟨c, _selectedA, rfl⟩ := Finset.mem_image.mp memberA
    obtain ⟨c', _selectedB, rfl⟩ := Finset.mem_image.mp memberB
    apply data.incidence.def128_disjoint_componentOfClass L
    intro equal
    exact different (congrArg (data.incidence.componentOfClass L) equal)

/-- No actual current-state Ov bridge joins two distinct original
restricted-layer components. Terminal SELECT status is produced from wf. -/
theorem q1217_original_layer_selected_selectTerminal
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (selected : Finset (data.incidence.BondComponent (data.layers.atomsAt layer))) :
    let L := data.layers.atomsAt layer
    let F := selected.image (data.incidence.componentOfClass L)
    data.incidence.proposition1218StageThreeSelectTerminal Finset.univ L F := by
  intro L F
  rintro ⟨q, _short, ⟨bridge⟩⟩
  obtain ⟨c, _selectedA, left⟩ := Finset.mem_image.mp bridge.left_mem
  obtain ⟨c', _selectedB, right⟩ := Finset.mem_image.mp bridge.right_mem
  let node (i : Fin (q + 1)) : data.incidence.AtomIn L := ⟨bridge.node i, bridge.node_mem i⟩
  have chain : ∀ i : Fin (q + 1), data.incidence.SameBondComponentWithin L (node 0) (node i) := by
    refine Fin.induction ?_ ?_
    · exact Relation.EqvGen.refl _
    · intro i ih
      exact Relation.EqvGen.trans _ _ _ ih (layer_ovAdjacent_same_component data wf layer
        (bridge.node_mem i.castSucc) (bridge.node_mem i.succ) (bridge.adjacent i))
  have first : bridge.node 0 ∈ data.incidence.componentOfClass L c := by
    rw [left]
    exact bridge.first
  have last : bridge.node (Fin.last q) ∈ data.incidence.componentOfClass L c' := by
    rw [right]
    exact bridge.last
  have firstClass := (data.incidence.lemma127_mem_componentOfClass_iff L c (node 0)).mp first
  have lastClass := (data.incidence.lemma127_mem_componentOfClass_iff L c' (node (Fin.last q))).mp last
  have endpoints := data.incidence.lemma127_atomBondComponent_eq L (chain (Fin.last q))
  have equal : c = c' := firstClass.symm.trans (endpoints.trans lastClass)
  apply bridge.distinct
  exact left.symm.trans ((congrArg (data.incidence.componentOfClass L) equal).trans right)

end Boltzmann.HardSphere
