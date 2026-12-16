module

public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.Definition83GeneralCutComponents
public import Boltzmann.Molecule.Cutting.Cut

/-!
# Arbitrary states on actual standalone outputs

A complete-component restriction retains every atom of each incident
maximal ov-segment. Consequently an arbitrary original atom state pulls
back with exactly the same canonical port forms and degrees. The public
results construct the restriction of the actual general-cut output;
neither a state correspondence nor a degree equality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents OvSegment.GeneralCutLinePath

private theorem restriction_segment_member {source target : MoleculeData}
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

private theorem restriction_segmentIntact {source target : MoleculeData}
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
    have selected := intact ((restriction_segment_member R e retainedAtom).mpr member)
    have retained : retainedAtom.val ∈ B := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply] using selected
    exact retained
  · intro intact a member
    have oldMember := (restriction_segment_member R e (R.atomEquiv.symm a)).mp
      (by simpa only [Equiv.apply_symm_apply] using member)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, intact oldMember⟩

private theorem restriction_portForm {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (B : Finset source.incidence.Atom) (p : ComponentRestrictionPort source components) :
    target.incidence.portForm
        (Finset.univ.filter (fun a => (R.atomEquiv.symm a).val ∈ B)) (R.portEquiv p) =
      source.incidence.portForm B p.val := by
  classical
  unfold portForm
  rw [R.portEdge_map, restriction_segmentIntact R B p.edge,
    R.edgeForm_map, R.portAtom_map, R.atomKind_map, R.portSide_map]
  rfl

/-- Pulling an arbitrary state back to the actual standalone output
preserves intactness of every incident maximal segment. -/
theorem p1218_actual_output_state_segmentIntact
    (data : MoleculeData) (wf : data.WellFormed)
    (selection B : Finset data.incidence.Atom) (side : Bool) :
    let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection
    let F := generalCutOutputData data wf selection side
    let atoms := generalCutOutputAtomEquiv data wf selection side
    let ports := generalCutOutputPortEquiv data wf selection side
    ∀ p : F.incidence.Port,
      F.incidence.SegmentIntact (Finset.univ.filter (fun a => (atoms a).val ∈ B))
          (F.incidence.portEdge p) ↔
        N.SegmentIntact B (N.portEdge (ports p).val) := by
  classical
  intro N F atoms ports p
  let R := generalCutOutputRealization data wf selection side
  have edge : F.incidence.portEdge p = R.edgeEquiv (R.portEquiv.symm p).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm p)
  rw [edge]
  exact restriction_segmentIntact R B (R.portEquiv.symm p).edge

/-- Pulling an arbitrary atom state back to either actual standalone
output preserves the port forms of the constructed whole-cut incidence. -/
theorem p1218_actual_output_state_portForm
    (data : MoleculeData) (wf : data.WellFormed)
    (selection B : Finset data.incidence.Atom) (side : Bool) :
    let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection
    let F := generalCutOutputData data wf selection side
    let atoms := generalCutOutputAtomEquiv data wf selection side
    let ports := generalCutOutputPortEquiv data wf selection side
    ∀ p : F.incidence.Port,
      F.incidence.portForm (Finset.univ.filter (fun a => (atoms a).val ∈ B)) p =
        N.portForm B (ports p).val := by
  classical
  let R := generalCutOutputRealization data wf selection side
  intro N F atoms ports p
  have mapped := restriction_portForm R B (R.portEquiv.symm p)
  change F.incidence.portForm (Finset.univ.filter (fun a => (atoms a).val ∈ B))
    (R.portEquiv (R.portEquiv.symm p)) = N.portForm B (ports p).val at mapped
  rwa [Equiv.apply_symm_apply] at mapped

/-- Every retained atom has exactly its constructed whole-cut degree in
any pulled-back state. All its owned source ports are retained. -/
theorem p1218_actual_output_state_degree
    (data : MoleculeData) (wf : data.WellFormed)
    (selection B : Finset data.incidence.Atom) (side : Bool) :
    let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection
    let F := generalCutOutputData data wf selection side
    let atoms := generalCutOutputAtomEquiv data wf selection side
    ∀ a : F.incidence.Atom,
      F.incidence.degreeIn (Finset.univ.filter (fun b => (atoms b).val ∈ B)) a =
        N.degreeIn B (atoms a).val := by
  classical
  intro N F atoms a
  let R := generalCutOutputRealization data wf selection side
  let ports := generalCutOutputPortEquiv data wf selection side
  have owner (p : F.incidence.Port) :
      N.portAtom (ports p).val = (atoms (F.incidence.portAtom p)).val := by
    change (R.portEquiv.symm p).atom.val = (R.atomEquiv.symm (F.incidence.portAtom p)).val
    apply congrArg Subtype.val
    apply R.atomEquiv.injective
    rw [← R.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have membership (p : F.incidence.Port) :
      p ∈ F.incidence.nonFixedPortsIn
          (Finset.univ.filter (fun b => (atoms b).val ∈ B)) a ↔
        (ports p).val ∈ N.nonFixedPortsIn B (atoms a).val := by
    refine (F.incidence.mem_nonFixedPortsIn _ _ _).trans ?_
    refine Iff.trans ?_ (N.mem_nonFixedPortsIn _ _ _).symm
    rw [p1218_actual_output_state_portForm data wf selection B side]
    have ownerIff : F.incidence.portAtom p = a ↔
        N.portAtom (ports p).val = (atoms a).val := by
      constructor
      · intro equal
        exact (owner p).trans (congrArg (fun b => (atoms b).val) equal)
      · intro equal
        exact atoms.injective (Subtype.ext ((owner p).symm.trans equal))
    exact and_congr_left (fun _ => ownerIff)
  apply Finset.card_bij (fun p _ => (ports p).val)
  · intro p member
    exact (membership p).mp member
  · intro p _ q _ equal
    exact ports.injective (Subtype.ext equal)
  · intro q member
    have qOwner := ((N.mem_nonFixedPortsIn B (atoms a).val q).mp member).1
    have selected : decide (data.incidence.portAtom q ∈ selection) = side := by
      change decide (N.portAtom q ∈ selection) = side
      rw [qOwner]
      exact (atoms a).property
    let p := ports.symm ⟨q, selected⟩
    have decoded : (ports p).val = q :=
      congrArg Subtype.val (ports.apply_symm_apply ⟨q, selected⟩)
    refine ⟨p, (membership p).mpr ?_, decoded⟩
    rwa [decoded]

end Boltzmann.Molecule.RawIncidence
