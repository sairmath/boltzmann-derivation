module

public import Boltzmann.Molecule.AtomBearingComponentNoEmpty
public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.Molecule.CompleteComponentLineGraphCarriers
public import Boltzmann.Molecule.Cutting.ToyWholeAtomComponents
public import Boltzmann.Molecule.Cutting.Lemma127Cycle

/-!
# Lemma 12.7 on an actual complete molecule component

Locked source: arXiv:2408.07818v3, Definition 12.8(2) and the proof of
Proposition 12.9(3), printed pages 137--138. The atom set of an actual
complete component is connected by its actual bonds. Prove this through
the canonical singleton component restriction: its complete-component
quotient is a singleton, and an atom-bearing component has no empty edge.
The existing whole atom-bond/component equivalence then gives a path which
the literal restriction parent map decodes back to the original atom set.

This proof is for general mixed C/O incidence with all original fixed ends.
Empty-atom components are included without a nonempty premise. No original
empty component is erased. The second theorem applies the proved Lemma 12.7
to that same component and its literal Definition-3.13 recollision number.
The rank cap remains the output to be supplied by Proposition 12.9(2).
No global thin-layer assembly, forest count, or chapter closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

noncomputable section

private theorem sameBondComponentWithin_decode
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (realization : ComponentRestrictionRealization source target components)
    {a b : target.incidence.AtomIn Finset.univ}
    (same : target.incidence.SameBondComponentWithin Finset.univ a b) :
    source.incidence.SameBondComponentWithin
      (source.atomsInMoleculeComponents components)
      (realization.atomEquiv.symm a.1) (realization.atomEquiv.symm b.1) := by
  induction same with
  | rel a b adjacent =>
      apply Relation.EqvGen.rel _ _
      rcases adjacent with parent | parent
      · apply Or.inl
        apply (realization.parent_iff
          (realization.atomEquiv.symm a.1) (realization.atomEquiv.symm b.1)).mp
        simpa only [Equiv.apply_symm_apply] using parent
      · apply Or.inr
        apply (realization.parent_iff
          (realization.atomEquiv.symm b.1) (realization.atomEquiv.symm a.1)).mp
        simpa only [Equiv.apply_symm_apply] using parent
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second =>
      exact Relation.EqvGen.trans _ _ _ first second

/-- The literal atom set of every actual complete component is connected
by the actual bonds induced on that set. Empty-atom components are covered
vacuously, not removed or ruled out by a nonempty hypothesis. -/
theorem lemma127IsConnectedIn_moleculeComponentAtoms
    {data : MoleculeData} (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent) :
    data.incidence.lemma127IsConnectedIn
      (data.incidence.moleculeComponentAtoms component) := by
  classical
  rw [← data.atomsInMoleculeComponents_singleton component]
  intro a b
  let target := componentRestrictionData data wf {component}
  let realization :=
    ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
      wf {component}
  have hasAtom : (data.incidence.moleculeComponentAtoms component).Nonempty := by
    refine ⟨a.1, ?_⟩
    simpa only [data.atomsInMoleculeComponents_singleton component] using a.2
  have noEmpty : target.incidence.emptyEndEdges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge member
    exact AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge
      data wf component hasAtom edge
      ((target.incidence.mem_emptyEndEdges edge).mp member)
  let ownerEquiv : target.incidence.BondComponent Finset.univ ≃
      {c : data.incidence.MoleculeComponent // c ∈ ({component} : Finset _)} :=
    (target.toyWholeAtomComponentEquiv realization.targetWellFormed noEmpty).trans
      realization.moleculeComponentEquivSelectedSource
  let first : target.incidence.AtomIn Finset.univ :=
    ⟨realization.atomEquiv a, Finset.mem_univ _⟩
  let second : target.incidence.AtomIn Finset.univ :=
    ⟨realization.atomEquiv b, Finset.mem_univ _⟩
  have sameClass : target.incidence.atomBondComponent Finset.univ first =
      target.incidence.atomBondComponent Finset.univ second := by
    apply ownerEquiv.injective
    apply Subtype.ext
    exact (Finset.mem_singleton.mp
      (ownerEquiv (target.incidence.atomBondComponent Finset.univ first)).2).trans
      (Finset.mem_singleton.mp
        (ownerEquiv (target.incidence.atomBondComponent Finset.univ second)).2).symm
  have same := sameBondComponentWithin_decode realization
    (a := first) (b := second)
    ((target.incidence.bondComponentMk_eq_iff Finset.univ first second).mp sameClass)
  simpa only [first, second, Equiv.symm_apply_apply] using same

/-- Lemma 12.7 applied to the SAME actual complete component and its
literal recollision number. The cap is exactly the Proposition 12.9(2)
input for this application; connectivity and cycle extraction are proved. -/
theorem component_treeSplitting
    {data : MoleculeData} (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent) (gamma : ℕ)
    (hrank : data.incidence.moleculeComponentRecollisionNumber
      wf.bondOrientation component ≤ (gamma : ℤ)) :
    Nonempty (data.incidence.TreeSplitting wf.bondOrientation
      (data.incidence.moleculeComponentAtoms component) gamma) := by
  exact data.incidence.cyc127_lemma127 wf.parentAcyclic wf.bondOrientation gamma
    (wf.lemma127IsConnectedIn_moleculeComponentAtoms component) hrank

end

end Boltzmann.Molecule.MoleculeData.WellFormed
