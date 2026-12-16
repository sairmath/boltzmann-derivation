module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts

/-!
# Original segment zones descend to actual output carriers

Canonical component restriction reflects maximal ov-segment membership
to the actual whole cut. Its exact original-class reader then reflects
that membership to the original port's segment, including replacement
edges and skipped O-atoms. Source directional segment-closed zones can
therefore be pulled back through the literal atom decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents OvSegment.GeneralCutLinePath

/-- Every atom on an actual output port's maximal segment decodes to
an atom of that same original port's maximal segment. -/
theorem q1215_actual_output_segment_atoms_original
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) (side : Bool) :
    let output := generalCutOutputData data wf A side
    let atoms := generalCutOutputAtomEquiv data wf A side
    let ports := generalCutOutputPortEquiv data wf A side
    ∀ (p : output.incidence.Port) (a : output.incidence.Atom),
      a ∈ output.incidence.segmentAtoms (output.incidence.portEdge p) →
        (atoms a).val ∈ data.incidence.segmentAtoms (data.incidence.portEdge (ports p).val) := by
  intro output atoms ports p a member
  let R := generalCutOutputRealization data wf A side
  let cut := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A
  have edge (q : output.incidence.Port) :
      (R.edgeEquiv.symm (output.incidence.portEdge q)).val = cut.portEdge (ports q).val := by
    change (R.edgeEquiv.symm (output.incidence.portEdge q)).val = (R.portEquiv.symm q).edge.val
    apply congrArg Subtype.val
    apply R.edgeEquiv.injective
    rw [Equiv.apply_symm_apply, ← R.portEdge_map]
    simp only [Equiv.apply_symm_apply]
    rfl
  obtain ⟨q, owner, same⟩ := (output.incidence.mem_segmentAtoms _ a).mp member
  have rawSame := R.sameMaximalOvSegment_reflect same
  rw [edge p, edge q] at rawSame
  have classes := ActualCutClassReflection.originalClass_eq_of_same
    wf.linePathWellFormed wf.parentAcyclic A rawSame
  rw [ActualCutClassReflection.originalClass_port,
    ActualCutClassReflection.originalClass_port] at classes
  have originalSame := (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp
    (congrArg Subtype.val classes)
  have owners := (p1218_actual_output_literal_decoders data wf A side).2.1
  apply (data.incidence.mem_segmentAtoms _ _).mpr
  refine ⟨(ports q).val, ?_, originalSame⟩
  rw [owners q, owner]

/-- A source zone closed under segments on a chosen side remains
closed on that side in the actual output under literal atom decoding. -/
theorem q1215_actual_output_segment_zone
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (side : Bool) (Z : Finset data.incidence.Atom) (portSide : Side)
    (source : ∀ p : data.incidence.Port, data.incidence.portAtom p ∈ Z →
      data.incidence.portSide p = portSide → data.incidence.segmentAtoms (data.incidence.portEdge p) ⊆ Z) :
    let output := generalCutOutputData data wf A side
    let atoms := generalCutOutputAtomEquiv data wf A side
    let zone := Finset.univ.filter (fun a => (atoms a).val ∈ Z)
    ∀ p : output.incidence.Port, output.incidence.portAtom p ∈ zone →
      output.incidence.portSide p = portSide → output.incidence.segmentAtoms (output.incidence.portEdge p) ⊆ zone := by
  intro output atoms zone p member pSide a onSegment
  let ports := generalCutOutputPortEquiv data wf A side
  obtain ⟨_, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A side
  have oldMember : data.incidence.portAtom (ports p).val ∈ Z := by
    rw [owners p]
    exact (Finset.mem_filter.mp member).2
  have original := q1215_actual_output_segment_atoms_original data wf A side p a onSegment
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    source (ports p).val oldMember ((sides p).symm.trans pSide) original⟩

end Boltzmann.Molecule.RawIncidence
