module

public import Boltzmann.Molecule.LayerCutRawRelations

/-!
# Actual parent acyclicity of the finite-named temporal raw incidence

Every actual target ParentVia witness decodes to its very same retained
original edge and the fixed inverse names of its two atoms. An induced
empty slot cannot witness a parent bond because its actual form is
emptyEnd. Original parent and child relations therefore reflect through
the fixed atom decoder, as do nonempty transitive parent paths.

A target parent cycle would give a source parent cycle, contradicting
the original molecule's parentAcyclic field. No target line-path or
acyclicity certificate, full target molecule, or global carrier
isomorphism is assumed. The supplied initial-link count is arbitrary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Every actual target parent edge is exactly one retained original
edge, with its full parent incidence at the fixed decoded endpoint atoms. -/
theorem layerCutRawIncidence_parentVia_decode (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : (data.layerCutRawIncidence h layer linkCount).Edge)
    (parent child : (data.layerCutRawIncidence h layer linkCount).Atom)
    (parentVia : (data.layerCutRawIncidence h layer linkCount).ParentVia edge parent child) :
    ∃ retained : data.LayerIncidentEdge layer,
      (data.layerCutEdgeEquivIdentity layer).symm edge = Sum.inl retained ∧
      data.incidence.ParentVia retained.1
        ((data.layerCutAtomEquivIdentity layer).symm parent).1
        ((data.layerCutAtomEquivIdentity layer).symm child).1 := by
  obtain ⟨cutEdge, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective edge
  cases cutEdge with
  | inl retained =>
      refine ⟨retained, (data.layerCutEdgeEquivIdentity layer).symm_apply_apply _, ?_⟩
      apply (data.layerCutRawIncidence_parentVia_naming_iff h layer linkCount retained
        ((data.layerCutAtomEquivIdentity layer).symm parent)
        ((data.layerCutAtomEquivIdentity layer).symm child)).mp
      simpa only [data.layerCutAtomEquivIdentity_apply_symm] using parentVia
  | inr empty =>
      have bond := parentVia.1
      rw [data.layerCutRawIncidence_edgeForm_naming, data.layerCutEdgeForm_inr] at bond
      exact False.elim (EdgeForm.noConfusion bond)

/-- An actual target parent relation reflects to the original relation
between the exact inverse-named original atoms. -/
theorem layerCutRawIncidence_parent_decode (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (parent child : (data.layerCutRawIncidence h layer linkCount).Atom)
    (relation : (data.layerCutRawIncidence h layer linkCount).Parent parent child) :
    data.incidence.Parent
      ((data.layerCutAtomEquivIdentity layer).symm parent).1
      ((data.layerCutAtomEquivIdentity layer).symm child).1 := by
  rcases relation with ⟨edge, parentVia⟩
  rcases data.layerCutRawIncidence_parentVia_decode h layer linkCount
      edge parent child parentVia with ⟨retained, _, originalParent⟩
  exact ⟨retained.1, originalParent⟩

/-- Child reflection preserves the original child/parent argument order. -/
theorem layerCutRawIncidence_child_decode (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (child parent : (data.layerCutRawIncidence h layer linkCount).Atom)
    (relation : (data.layerCutRawIncidence h layer linkCount).Child child parent) :
    data.incidence.Child
      ((data.layerCutAtomEquivIdentity layer).symm child).1
      ((data.layerCutAtomEquivIdentity layer).symm parent).1 :=
  data.layerCutRawIncidence_parent_decode h layer linkCount parent child relation

/-- Every nonempty actual target parent path maps to an original parent
path with the same decoded endpoints; no target acyclicity is used. -/
theorem layerCutRawIncidence_transGen_parent_decode (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (first last : (data.layerCutRawIncidence h layer linkCount).Atom)
    (path : Relation.TransGen (data.layerCutRawIncidence h layer linkCount).Parent first last) :
    Relation.TransGen data.incidence.Parent
      ((data.layerCutAtomEquivIdentity layer).symm first).1
      ((data.layerCutAtomEquivIdentity layer).symm last).1 :=
  path.lift (fun atom => ((data.layerCutAtomEquivIdentity layer).symm atom).1)
    (fun parent child relation =>
      data.layerCutRawIncidence_parent_decode h layer linkCount parent child relation)

/-- The actual finite-named raw cut incidence inherits parent acyclicity
by reflecting every target cycle to the original molecule. -/
theorem layerCutRawIncidence_parentAcyclic (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).ParentAcyclic := by
  intro atom cycle
  exact h.parentAcyclic ((data.layerCutAtomEquivIdentity layer).symm atom).1
    (data.layerCutRawIncidence_transGen_parent_decode h layer linkCount atom atom cycle)

end Boltzmann.Molecule.MoleculeData
