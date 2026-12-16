module

public import Boltzmann.Estimates.Prop1217ActualComponentDegreeReaders
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Exact component port forms and degrees after arbitrary deletions

A complete-component restriction retains every atom of every incident
maximal segment. Thus its literal inverse atom map pulls back an arbitrary
original state with exactly the original port forms and degrees. This is
the later-state bridge for the intermediate Two test of paired components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem component_segment_member {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (e : ComponentRestrictionEdge source components)
    (a : ComponentRestrictionAtom source components) :
    R.atomEquiv a ∈ target.incidence.segmentAtoms (R.edgeEquiv e) ↔
      a.val ∈ source.incidence.segmentAtoms e.val := by
  constructor
  · intro member
    obtain ⟨p, owner, same⟩ := (target.incidence.mem_segmentAtoms _ _).mp member
    let p0 := R.portEquiv.symm p
    have oldOwner : source.incidence.portAtom p0.val = a.val := by
      change p0.atom.val = a.val
      apply congrArg Subtype.val
      apply R.atomEquiv.injective
      rw [← R.portAtom_map]
      simpa only [p0, Equiv.apply_symm_apply] using owner
    have oldEdge : (R.edgeEquiv.symm (target.incidence.portEdge p)).val =
        source.incidence.portEdge p0.val := by
      change (R.edgeEquiv.symm (target.incidence.portEdge p)).val = p0.edge.val
      apply congrArg Subtype.val
      apply R.edgeEquiv.injective
      rw [Equiv.apply_symm_apply, ← R.portEdge_map]
      simp only [p0, Equiv.apply_symm_apply]
    have oldSame := R.sameMaximalOvSegment_reflect same
    rw [Equiv.symm_apply_apply, oldEdge] at oldSame
    exact (source.incidence.mem_segmentAtoms _ _).mpr ⟨p0.val, oldOwner, oldSame⟩
  · intro member
    obtain ⟨p, owner, same⟩ := (source.incidence.mem_segmentAtoms _ _).mp member
    have edgeMember := R.edge_mem_of_atom_mem a.property
      ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, owner, rfl, rfl⟩)
    have portMember : p ∈ source.portsInMoleculeComponents components :=
      (source.mem_portsInMoleculeComponents_iff components p).mpr
        ((source.mem_edgesInMoleculeComponents_iff _ _).mp edgeMember)
    let p0 : ComponentRestrictionPort source components := ⟨p, portMember⟩
    refine (target.incidence.mem_segmentAtoms _ _).mpr ⟨R.portEquiv p0, ?_, ?_⟩
    · rw [R.portAtom_map]
      exact congrArg R.atomEquiv (Subtype.ext owner)
    · rw [R.portEdge_map]
      exact R.sameMaximalOvSegment_map e.property p0.edge.property same

private theorem component_segmentIntact {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (B : Finset source.incidence.Atom) (e : ComponentRestrictionEdge source components) :
    target.incidence.SegmentIntact
        (Finset.univ.filter (fun a => (R.atomEquiv.symm a).val ∈ B)) (R.edgeEquiv e) ↔
      source.incidence.SegmentIntact B e.val := by
  classical
  constructor
  · intro intact b member
    obtain ⟨p, owner, same⟩ := (source.incidence.mem_segmentAtoms _ _).mp member
    let retainedEdge := e.ofSameMoleculeComponent (source.incidence.portEdge p)
      (sameMoleculeComponent_of_lineOfEdge_eq R.sourceWellFormed.linePathWellFormed
        (source.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same))
    let retainedAtom := ComponentRestrictionAtom.ofEdgeAt retainedEdge b
      (source.incidence.portSide p)
      ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, owner, rfl, rfl⟩)
    have selected := intact ((component_segment_member R e retainedAtom).mpr member)
    have retained : retainedAtom.val ∈ B := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply] using selected
    exact retained
  · intro intact a member
    have oldMember := (component_segment_member R e (R.atomEquiv.symm a)).mp
      (by simpa only [Equiv.apply_symm_apply] using member)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, intact oldMember⟩

private theorem component_portForm {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (B : Finset source.incidence.Atom) (p : ComponentRestrictionPort source components) :
    target.incidence.portForm
        (Finset.univ.filter (fun a => (R.atomEquiv.symm a).val ∈ B)) (R.portEquiv p) =
      source.incidence.portForm B p.val := by
  classical
  unfold portForm
  rw [R.portEdge_map, component_segmentIntact R B p.edge,
    R.edgeForm_map, R.portAtom_map, R.atomKind_map, R.portSide_map]
  rfl

/-- Every native component port reads the original port form after the
same arbitrary state restriction. This includes both C and O atoms. -/
theorem q1217_actual_component_state_portForm
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (S : Finset source.incidence.Atom) (p : target.incidence.Port) :
    target.incidence.portForm (Finset.univ.filter (fun a => (R.atomEquiv.symm a).val ∈ S)) p =
      source.incidence.portForm S (R.portEquiv.symm p).val := by
  simpa only [Equiv.apply_symm_apply] using component_portForm R S (R.portEquiv.symm p)

/-- Complete-component restriction preserves degree in each pulled-back
original state, including after an intermediate single-atom erase. -/
theorem q1217_actual_component_state_degree
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (S : Finset source.incidence.Atom) (a : target.incidence.Atom) :
    target.incidence.degreeIn (Finset.univ.filter (fun b => (R.atomEquiv.symm b).val ∈ S)) a =
      source.incidence.degreeIn S (R.atomEquiv.symm a).val := by
  let V := Finset.univ.filter (fun b => (R.atomEquiv.symm b).val ∈ S)
  have member (p : target.incidence.Port) :
      p ∈ target.incidence.nonFixedPortsIn V a ↔
        (R.portEquiv.symm p).val ∈ source.incidence.nonFixedPortsIn S (R.atomEquiv.symm a).val := by
    rw [target.incidence.mem_nonFixedPortsIn, source.incidence.mem_nonFixedPortsIn,
      q1217_actual_component_state_portForm R S p, (q1217_actual_component_port_readers R p).1]
    have same : target.incidence.portAtom p = a ↔
        (R.atomEquiv.symm (target.incidence.portAtom p)).val = (R.atomEquiv.symm a).val := by
      constructor
      · exact fun equal => congrArg (fun atom => (R.atomEquiv.symm atom).val) equal
      · exact fun equal => R.atomEquiv.symm.injective (Subtype.ext equal)
    rw [same]
  unfold degreeIn
  apply Finset.card_bij (fun p _ => (R.portEquiv.symm p).val)
  · exact fun p belongs => (member p).mp belongs
  · exact fun p _ q _ equal => R.portEquiv.symm.injective (Subtype.ext equal)
  · intro q belongs
    have owner := ((source.incidence.mem_nonFixedPortsIn _ _ _).mp belongs).1
    let retained := ComponentRestrictionConstruction.portAtRetainedAtom components
      (R.atomEquiv.symm a) q owner
    let p := R.portEquiv retained
    have decoded : (R.portEquiv.symm p).val = q := congrArg Subtype.val (R.portEquiv.symm_apply_apply retained)
    refine ⟨p, (member p).mpr ?_, decoded⟩
    rwa [decoded]

end Boltzmann.HardSphere
