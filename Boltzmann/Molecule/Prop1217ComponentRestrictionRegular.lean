module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.Cutting.Regular

/-!
# Native regularity of an actual complete-component restriction

Every target fixed end at an O-atom decodes to the same original fixed
end. Original regularity supplies its actual serial free partner. That
partner is incident to the retained atom, so complete-component selection
retains it. The existing incidence, edge-form and seriality maps then
produce the target's native simple pair.

The theorem consumes the existing exact component-restriction realization
and original regularity. It assumes no target regularity, fullness,
absence of empty edges, elementary shape or successful cutting run.
Unselected components and their empty edges remain in the source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

open Classical

noncomputable section

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

/-- The actual restriction to complete components preserves Definition 8.2
regularity, with the original serial free partner retained by incidence. -/
theorem p1217_componentRestriction_isRegular
    (r : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular) :
    target.incidence.IsRegular := by
  intro a kind e fixed
  let aa := r.atomEquiv.symm a
  let ee := r.edgeEquiv.symm e
  obtain ⟨p, atA, atE⟩ := (target.incidence.mem_edgesAtAtom a e).mp fixed.1
  let pp := r.portEquiv.symm p
  have owner : source.incidence.portAtom pp.1 = aa.1 := by
    have same : pp.atom = aa := by
      apply r.atomEquiv.injective
      rw [← r.portAtom_map,
        show r.portEquiv pp = p from r.portEquiv.apply_symm_apply p, atA]
      exact (r.atomEquiv.apply_symm_apply a).symm
    exact congrArg Subtype.val same
  have edge : source.incidence.portEdge pp.1 = ee.1 := by
    have same : pp.edge = ee := by
      apply r.edgeEquiv.injective
      rw [← r.portEdge_map,
        show r.portEquiv pp = p from r.portEquiv.apply_symm_apply p, atE]
      exact (r.edgeEquiv.apply_symm_apply e).symm
    exact congrArg Subtype.val same
  have sourceKind : source.incidence.atomKind aa.1 = .O := by
    have read := r.atomKind_map aa
    rw [show r.atomEquiv aa = a from r.atomEquiv.apply_symm_apply a] at read
    exact read.symm.trans kind
  have sourceFixed : source.incidence.IsFixedEndAt aa.1 ee.1 := by
    refine ⟨(source.incidence.mem_edgesAtAtom _ _).mpr ⟨pp.1, owner, edge⟩, ?_⟩
    have read := r.edgeForm_map ee
    rw [show r.edgeEquiv ee = e from r.edgeEquiv.apply_symm_apply e] at read
    exact read.symm.trans fixed.2
  obtain ⟨f, _fixed, free, serial⟩ := regular aa.1 sourceKind ee.1 sourceFixed
  have retained : f ∈ source.edgesInMoleculeComponents components := by
    rcases serial with forward | backward
    · exact (ComponentRestrictionConstruction.edgeOfEdgeAtRetainedAtom
        components aa f .top forward.2.1).2
    · exact (ComponentRestrictionConstruction.edgeOfEdgeAtRetainedAtom
        components aa f .bottom backward.1).2
  let ff : ComponentRestrictionEdge source components := ⟨f, retained⟩
  refine ⟨r.edgeEquiv ff, fixed.2, (r.edgeForm_map ff).trans free, ?_⟩
  rcases serial with forward | backward
  · exact Or.inl (by
      simpa only [aa, ee, Equiv.apply_symm_apply] using
        (r.serialAt_iff aa ee ff).mpr forward)
  · exact Or.inr (by
      simpa only [aa, ee, Equiv.apply_symm_apply] using
        (r.serialAt_iff aa ff ee).mpr backward)

end

end Boltzmann.Molecule.ComponentRestrictionRealization
