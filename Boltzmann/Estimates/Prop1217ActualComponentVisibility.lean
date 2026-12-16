module

public import Boltzmann.Estimates.Prop1217ActualComponentStateReaders

/-!
# Literal visibility and retention inside complete components

Actual complete-component restriction preserves each directed O-serial
path, including all its intermediate edges. A visible original atom is
retained whenever the owner of its sight port is retained. These facts
construct the complete component of a paired native leaf.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem serialChain_component {M : RawIncidence} {e f : M.Edge}
    (reach : Relation.ReflTransGen M.OSerialNext e f) : M.SameMoleculeComponent e f := by
  induction reach with
  | refl => exact Relation.EqvGen.refl _
  | tail _ step ih =>
      obtain ⟨a, _, serial⟩ := step
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.rel _ _ ⟨a, .bottom, .top, serial.1, serial.2.1⟩)

private theorem component_chain_iff {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (first last : ComponentRestrictionEdge source components) :
    Relation.ReflTransGen target.incidence.OSerialNext (R.edgeEquiv first) (R.edgeEquiv last) ↔
      Relation.ReflTransGen source.incidence.OSerialNext first.val last.val := by
  have next (lower upper : ComponentRestrictionEdge source components) :
      target.incidence.OSerialNext (R.edgeEquiv lower) (R.edgeEquiv upper) ↔
        source.incidence.OSerialNext lower.val upper.val := by
    constructor
    · rintro ⟨a, kind, serial⟩
      let a0 := R.atomEquiv.symm a
      refine ⟨a0.val, ?_, ?_⟩
      · have same := R.atomKind_map a0
        change target.incidence.atomKind (R.atomEquiv (R.atomEquiv.symm a)) = _ at same
        rw [Equiv.apply_symm_apply] at same
        exact same.symm.trans kind
      · apply (R.serialAt_iff a0 lower upper).mp
        simpa only [a0, Equiv.apply_symm_apply] using serial
    · rintro ⟨a, kind, serial⟩
      let a0 := ComponentRestrictionAtom.ofEdgeAt lower a .bottom serial.1
      exact ⟨R.atomEquiv a0, (R.atomKind_map a0).trans kind,
        (R.serialAt_iff a0 lower upper).mpr serial⟩
  have reflect : ∀ {e f : target.incidence.Edge},
      Relation.ReflTransGen target.incidence.OSerialNext e f →
      Relation.ReflTransGen source.incidence.OSerialNext
        (R.edgeEquiv.symm e).val (R.edgeEquiv.symm f).val := by
    intro e f reach
    induction reach with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih =>
        apply ih.tail
        apply (next (R.edgeEquiv.symm _) (R.edgeEquiv.symm _)).mp
        simpa only [Equiv.apply_symm_apply] using step
  have lift : ∀ {e f : source.incidence.Edge},
      Relation.ReflTransGen source.incidence.OSerialNext e f →
      ∀ (he : e ∈ source.edgesInMoleculeComponents components)
        (hf : f ∈ source.edgesInMoleculeComponents components),
      Relation.ReflTransGen target.incidence.OSerialNext
        (R.edgeEquiv ⟨e, he⟩) (R.edgeEquiv ⟨f, hf⟩) := by
    intro e f reach
    induction reach with
    | refl => intro _ _; exact Relation.ReflTransGen.refl
    | @tail middle finish prior step ih =>
        intro he hf
        let last : ComponentRestrictionEdge source components := ⟨finish, hf⟩
        let mid := last.ofSameMoleculeComponent middle
          (Relation.EqvGen.symm _ _ (serialChain_component (Relation.ReflTransGen.single step)))
        exact (ih he mid.property).tail ((next mid last).mpr step)
  constructor
  · intro reach
    simpa only [Equiv.symm_apply_apply] using reflect reach
  · intro reach
    exact lift reach first.property last.property

private theorem component_sees_iff {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (p : ComponentRestrictionPort source components)
    (a : ComponentRestrictionAtom source components) :
    target.incidence.SeesAtom (R.portEquiv p) (R.atomEquiv a) ↔
      source.incidence.SeesAtom p.val a.val := by
  constructor
  · intro sees
    rcases sees with ⟨side, low, incident, reach⟩ | ⟨side, high, incident, reach⟩
    · let low0 := R.edgeEquiv.symm low
      have incidence : source.incidence.EdgeAtAtomOnSide a.val .top low0.val := by
        apply (R.edgeAtAtomOnSide_iff a .top low0).mp
        simpa only [low0, Equiv.apply_symm_apply] using incident
      refine Or.inl ⟨(R.portSide_map p).symm.trans side, low0.val, incidence, ?_⟩
      apply (component_chain_iff R low0 p.edge).mp
      simpa only [low0, Equiv.apply_symm_apply, R.portEdge_map] using reach
    · let high0 := R.edgeEquiv.symm high
      have incidence : source.incidence.EdgeAtAtomOnSide a.val .bottom high0.val := by
        apply (R.edgeAtAtomOnSide_iff a .bottom high0).mp
        simpa only [high0, Equiv.apply_symm_apply] using incident
      refine Or.inr ⟨(R.portSide_map p).symm.trans side, high0.val, incidence, ?_⟩
      apply (component_chain_iff R p.edge high0).mp
      simpa only [high0, Equiv.apply_symm_apply, R.portEdge_map] using reach
  · intro sees
    rcases sees with ⟨side, low, incident, reach⟩ | ⟨side, high, incident, reach⟩
    · let low0 := p.edge.ofSameMoleculeComponent low
        (Relation.EqvGen.symm _ _ (serialChain_component reach))
      refine Or.inl ⟨(R.portSide_map p).trans side, R.edgeEquiv low0,
        (R.edgeAtAtomOnSide_iff a .top low0).mpr incident, ?_⟩
      rw [R.portEdge_map]
      exact (component_chain_iff R low0 p.edge).mpr reach
    · let high0 := p.edge.ofSameMoleculeComponent high (serialChain_component reach)
      refine Or.inr ⟨(R.portSide_map p).trans side, R.edgeEquiv high0,
        (R.edgeAtAtomOnSide_iff a .bottom high0).mpr incident, ?_⟩
      rw [R.portEdge_map]
      exact (component_chain_iff R p.edge high0).mpr reach

/-- Visibility in an actual complete component is precisely original
visibility through its literal inverse port and atom maps. -/
theorem q1217_actual_component_sees_iff
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (p : target.incidence.Port) (a : target.incidence.Atom) :
    target.incidence.SeesAtom p a ↔
      source.incidence.SeesAtom (R.portEquiv.symm p).val (R.atomEquiv.symm a).val := by
  simpa only [Equiv.apply_symm_apply] using component_sees_iff R (R.portEquiv.symm p) (R.atomEquiv.symm a)

/-- Every atom seen from a retained port owner lies in that SAME selected
complete component family; intermediate O edges are retained as well. -/
theorem q1217_actual_component_sees_retained
    (source : MoleculeData) (components : Finset source.incidence.MoleculeComponent)
    (p : source.incidence.Port) (a : source.incidence.Atom)
    (ownerRetained : source.incidence.portAtom p ∈ source.atomsInMoleculeComponents components)
    (sees : source.incidence.SeesAtom p a) :
    a ∈ source.atomsInMoleculeComponents components := by
  let retained := ComponentRestrictionConstruction.portAtRetainedAtom components
    ⟨source.incidence.portAtom p, ownerRetained⟩ p rfl
  rcases sees with ⟨_, low, incident, reach⟩ | ⟨_, high, incident, reach⟩
  · let edge := retained.edge.ofSameMoleculeComponent low
      (Relation.EqvGen.symm _ _ (serialChain_component reach))
    exact (ComponentRestrictionAtom.ofEdgeAt edge a .top incident).property
  · let edge := retained.edge.ofSameMoleculeComponent high (serialChain_component reach)
    exact (ComponentRestrictionAtom.ofEdgeAt edge a .bottom incident).property

end Boltzmann.HardSphere
