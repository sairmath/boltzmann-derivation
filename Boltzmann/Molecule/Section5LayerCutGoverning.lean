module

public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.LayerCutAtomComponents

/-!
# Actual current-layer readiness in the prescribed collision rule

Source: Definition 3.1(5c), Definition 3.17 and Footnote 6, and the
supported layer composition (5.92)--(5.94), printed pp.26, 30, 58--59,
arXiv:2408.07818v3. Parent-layer monotonicity makes a fixed layer convex
along every directed parent path. The actual ordinary layer cut therefore
preserves and reflects ALL descendants of retained atoms in that layer.
When all lower-layer atoms and the actual selected current-layer atoms
are completed, the original and cut next-C-atom readiness tests agree.

This is a finite physical rule lemma, not an arbitrary gate parameter.
It is restricted to a current-layer atom. It does NOT assert that every
globally enabled atom is in the current layer, nor construct selected
history views, time-restricted trajectories or the full flow composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.Section5LayerCutGoverning
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)

include wellFormed in
/-- The literal layer order is monotone along the complete reflexive
descendant relation, including every intermediate parent edge. -/
theorem descendant_layer_le {ancestor descendant : data.incidence.Atom}
    (path : data.incidence.IsDescendant descendant ancestor) :
    (data.layers.atomLayer descendant).1 ≤ (data.layers.atomLayer ancestor).1 := by
  change Relation.ReflTransGen data.incidence.Parent ancestor descendant at path
  induction path with
  | refl => exact le_rfl
  | tail _ step ih => exact (wellFormed.layerWellFormed.parentLayersMonotone step).trans ih

private theorem parentPath_lift {first last : data.incidence.Atom}
    (path : Relation.ReflTransGen data.incidence.Parent first last)
    (firstMem : first ∈ data.layers.atomsAt layer)
    (lastMem : last ∈ data.layers.atomsAt layer) :
    Relation.ReflTransGen (data.layerCutMoleculeData wellFormed layer).incidence.Parent
      (data.layerCutAtomEquivIdentity layer ⟨first, firstMem⟩)
      (data.layerCutAtomEquivIdentity layer ⟨last, lastMem⟩) := by
  revert firstMem
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => intro _; exact .refl
  | @head first middle step rest ih =>
      intro firstMem
      have middleLower := wellFormed.layerWellFormed.parentLayersMonotone step
      have middleUpper := descendant_layer_le data wellFormed rest
      have firstLayer := (data.layers.mem_atomsAt layer first).mp firstMem
      have lastLayer := (data.layers.mem_atomsAt layer last).mp lastMem
      have middleLayer : data.layers.atomLayer middle = layer := by
        apply Subtype.ext
        rw [firstLayer] at middleLower
        rw [lastLayer] at middleUpper
        exact Nat.le_antisymm middleLower middleUpper
      have middleMem := (data.layers.mem_atomsAt layer middle).mpr middleLayer
      exact (ih middleMem).head
        ((data.layerCutRaw_parent_naming_iff wellFormed layer
          ⟨first, firstMem⟩ ⟨middle, middleMem⟩).mpr step)

/-- The actual named layer cut preserves and reflects the full directed
descendant relation, not merely direct parent adjacency. -/
theorem descendant_naming_iff
    (ancestor descendant : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    (data.layerCutMoleculeData wellFormed layer).incidence.IsDescendant
      (data.layerCutAtomEquivIdentity layer descendant)
      (data.layerCutAtomEquivIdentity layer ancestor) ↔
      data.incidence.IsDescendant descendant.1 ancestor.1 := by
  constructor
  · intro path
    have mapped := Relation.ReflTransGen.lift
      (fun atom => ((data.layerCutAtomEquivIdentity layer).symm atom).1)
      (fun first last edge => data.layerCutRawIncidence_parent_decode wellFormed layer
        (data.layerCutInitialLinkCount layer) first last edge) _ _ path
    change Relation.ReflTransGen data.incidence.Parent
      (((data.layerCutAtomEquivIdentity layer).symm
        (data.layerCutAtomEquivIdentity layer ancestor)).1)
      (((data.layerCutAtomEquivIdentity layer).symm
        (data.layerCutAtomEquivIdentity layer descendant)).1) at mapped
    change Relation.ReflTransGen data.incidence.Parent ancestor.1 descendant.1
    simpa only [Equiv.symm_apply_apply] using mapped
  · intro path
    exact parentPath_lift data wellFormed layer path ancestor.2 descendant.2

/-- The actual global completed set before a current-layer query: all
strictly lower-layer atoms and precisely the named local completed atoms. -/
def completedBeforeLayer
    (localCompleted : AtomSubmolecule (data.layerCutMoleculeData wellFormed layer)) :
    AtomSubmolecule data := by
  classical
  exact (data.incidence.atomFinset.filter
    (fun atom => (data.layers.atomLayer atom).1 < layer.1)) ∪
      localCompleted.image (fun atom => ((data.layerCutAtomEquivIdentity layer).symm atom).1)

/-- Membership of a current-layer atom is exactly membership of its
actual finite-named cut identity in the local completed set. -/
theorem mem_completedBeforeLayer_current_iff
    (localCompleted : AtomSubmolecule (data.layerCutMoleculeData wellFormed layer))
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    atom.1 ∈ completedBeforeLayer data wellFormed layer localCompleted ↔
      data.layerCutAtomEquivIdentity layer atom ∈ localCompleted := by
  classical
  have same := (data.layers.mem_atomsAt layer atom.1).mp atom.2
  rw [completedBeforeLayer, Finset.mem_union, Finset.mem_filter]
  simp only [same, lt_self_iff_false, and_false, false_or, Finset.mem_image]
  constructor
  · rintro ⟨localAtom, member, originalEq⟩
    have nameEq : localAtom = data.layerCutAtomEquivIdentity layer atom := by
      apply (data.layerCutAtomEquivIdentity layer).symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext originalEq
    exact nameEq ▸ member
  · intro member
    exact ⟨data.layerCutAtomEquivIdentity layer atom, member,
      congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).symm_apply_apply atom)⟩

/-- Every strictly lower atom is genuinely in the completed set. -/
theorem mem_completedBeforeLayer_of_lower
    (localCompleted : AtomSubmolecule (data.layerCutMoleculeData wellFormed layer))
    {atom : data.incidence.Atom} (lower : (data.layers.atomLayer atom).1 < layer.1) :
    atom ∈ completedBeforeLayer data wellFormed layer localCompleted := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨data.incidence.mem_atomFinset atom, lower⟩)

/-- The existing Definition-3.17 next-C-atom readiness condition agrees
for every retained current-layer atom under this exact completed-set split. -/
theorem enabledNextCollisionAtom_naming_iff
    (localCompleted : AtomSubmolecule (data.layerCutMoleculeData wellFormed layer))
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    IsEnabledNextCollisionAtom (data.layerCutMoleculeData wellFormed layer) localCompleted
      (data.layerCutAtomEquivIdentity layer atom) ↔
    IsEnabledNextCollisionAtom data
      (completedBeforeLayer data wellFormed layer localCompleted) atom.1 := by
  have kind := data.layerCutRawIncidence_atomKind_naming wellFormed layer
    (data.layerCutInitialLinkCount layer) atom
  constructor
  · intro localReady
    refine ⟨kind ▸ localReady.1, ?_, ?_⟩
    · exact fun member => localReady.2.1
        ((mem_completedBeforeLayer_current_iff data wellFormed layer localCompleted atom).mp member)
    · intro descendant member
      obtain ⟨different, path⟩ := (mem_properDescendantsOf data atom.1 descendant).mp member
      have layerLe := descendant_layer_le data wellFormed path
      have same := (data.layers.mem_atomsAt layer atom.1).mp atom.2
      rw [same] at layerLe
      rcases lt_or_eq_of_le layerLe with lower | sameLayer
      · exact mem_completedBeforeLayer_of_lower data wellFormed layer localCompleted lower
      · have retained : descendant ∈ data.layers.atomsAt layer :=
          (data.layers.mem_atomsAt layer descendant).mpr (Subtype.ext sameLayer)
        apply (mem_completedBeforeLayer_current_iff data wellFormed layer localCompleted
          ⟨descendant, retained⟩).mpr
        apply localReady.2.2
        apply (mem_properDescendantsOf _ _ _).mpr
        refine ⟨?_, (descendant_naming_iff data wellFormed layer atom ⟨descendant, retained⟩).mpr path⟩
        intro equal
        exact different (congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).injective equal))
  · intro ready
    refine ⟨kind.trans ready.1, ?_, ?_⟩
    · exact fun member => ready.2.1
        ((mem_completedBeforeLayer_current_iff data wellFormed layer localCompleted atom).mpr member)
    · intro localDescendant member
      obtain ⟨different, path⟩ := (mem_properDescendantsOf _ _ _).mp member
      let descendant := (data.layerCutAtomEquivIdentity layer).symm localDescendant
      have named : data.layerCutAtomEquivIdentity layer descendant = localDescendant :=
        (data.layerCutAtomEquivIdentity layer).apply_symm_apply localDescendant
      rw [← named] at path
      have originalPath := (descendant_naming_iff data wellFormed layer atom descendant).mp path
      have originalDifferent : descendant.1 ≠ atom.1 := by
        intro equal
        exact different (named.symm.trans (congrArg (data.layerCutAtomEquivIdentity layer)
          (Subtype.ext equal)))
      have globalMem := ready.2.2 ((mem_properDescendantsOf data atom.1 descendant.1).mpr
        ⟨originalDifferent, originalPath⟩)
      have localMem := (mem_completedBeforeLayer_current_iff data wellFormed layer
        localCompleted descendant).mp globalMem
      exact named ▸ localMem

end
end Boltzmann.Molecule.MoleculeData.Section5LayerCutGoverning
