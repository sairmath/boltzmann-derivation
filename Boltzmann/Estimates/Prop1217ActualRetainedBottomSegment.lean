module

public import Boltzmann.Molecule.Cutting.Prop1215ActualOutputSegmentZones
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry

/-!
# Literal original bottom segments on the actual retained fixed output

An original segment wholly contained in the retained carrier is unaffected
by the cut. Its exact atom membership, original bottom end and nonfixed
ports survive on the SAME actual fixed output. No replacement line, link
relation or independently chosen physical source is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents OvSegment.GeneralCutLinePath OvSegment.AffectedSegmentPorts

private theorem port_edge_reader (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) :
    let cut := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ
    let F := generalCutOutputData data wf Sᶜ false
    let R := generalCutOutputRealization data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ p : F.incidence.Port,
      (R.edgeEquiv.symm (F.incidence.portEdge p)).val = cut.portEdge (ports p).val := by
  intro cut F R ports p
  change (R.edgeEquiv.symm (F.incidence.portEdge p)).val = (R.portEquiv.symm p).edge.val
  apply congrArg Subtype.val
  apply R.edgeEquiv.injective
  rw [Equiv.apply_symm_apply, ← R.portEdge_map]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- On an original intact retained segment, native membership is exactly
membership on that same original segment under the literal atom decoder. -/
theorem q1217_actual_fixed_retained_segment_mem
    (data : MoleculeData) (wf : data.WellFormed) (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ p : F.incidence.Port,
      data.incidence.SegmentIntact S (data.incidence.portEdge (ports p).val) →
      ∀ a : F.incidence.Atom,
        a ∈ F.incidence.segmentAtoms (F.incidence.portEdge p) ↔
          (atoms a).val ∈ data.incidence.segmentAtoms (data.incidence.portEdge (ports p).val) := by
  intro F atoms ports p intact a
  let M := data.incidence
  let R := generalCutOutputRealization data wf Sᶜ false
  have unaffected : ¬ OriginalClassAffected wf.linePathWellFormed Sᶜ
      (M.maximalOvSegmentOf (M.portEdge (ports p).val)) := by
    intro affected
    obtain ⟨b, member, outside⟩ :=
      ((ActualNestedConsumedMask.affected_iff wf.linePathWellFormed Sᶜ
        (M.portEdge (ports p).val)).mp affected).1
    exact (Finset.mem_compl.mp outside) (intact member)
  have carrier := ActualNestedConsumedMask.cut_segmentAtoms wf.linePathWellFormed wf.parentAcyclic
    Sᶜ (ports p).val unaffected
  have law := ActualNestedConsumedMask.restriction_segmentAtoms R (F.incidence.portEdge p) a
  rw [port_edge_reader data wf S p] at law
  change (a ∈ F.incidence.segmentAtoms (F.incidence.portEdge p) ↔
    (atoms a).val ∈ (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ).segmentAtoms
      ((generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ).portEdge (ports p).val)) at law
  rw [carrier] at law
  exact law

private theorem same_segment_reflect
    (data : MoleculeData) (wf : data.WellFormed) (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ p q : F.incidence.Port,
      F.incidence.SameMaximalOvSegment (F.incidence.portEdge p) (F.incidence.portEdge q) →
      data.incidence.SameMaximalOvSegment (data.incidence.portEdge (ports p).val)
        (data.incidence.portEdge (ports q).val) := by
  intro F ports p q same
  let R := generalCutOutputRealization data wf Sᶜ false
  have raw := R.sameMaximalOvSegment_reflect same
  rw [port_edge_reader data wf S p, port_edge_reader data wf S q] at raw
  have classes := ActualCutClassReflection.originalClass_eq_of_same
    wf.linePathWellFormed wf.parentAcyclic Sᶜ raw
  rw [ActualCutClassReflection.originalClass_port, ActualCutClassReflection.originalClass_port] at classes
  exact (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val classes)

/-- A retained bottom segment from the original full molecule supplies its
actual native bottom end, exact carrier and all nonfixed segment ports. -/
theorem q1217_actual_fixed_retained_bottom_segment
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.incidence.IsFull) (S : Finset data.incidence.Atom)
    (e : data.incidence.BottomEnd) (nonempty : data.incidence.edgeForm e.val ≠ .emptyEnd)
    (intact : data.incidence.SegmentIntact S e.val) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    ∃ native : F.incidence.BottomEnd,
      F.incidence.edgeForm native.val = .nonemptyEnd .free ∧
      (∀ a : F.incidence.Atom, a ∈ F.incidence.segmentAtoms native.val ↔
        (atoms a).val ∈ data.incidence.segmentAtoms e.val) ∧
      (∀ p : F.incidence.Port, F.incidence.SameMaximalOvSegment native.val (F.incidence.portEdge p) →
        F.incidence.edgeForm (F.incidence.portEdge p) ≠ .nonemptyEnd .fixed) := by
  intro F atoms
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  obtain ⟨endForm, empty | ⟨p, pMember, pSide⟩⟩ := (M.isBottomEnd_iff e.val).mp e.property
  · exact False.elim (nonempty empty)
  have pEdge : M.portEdge p = e.val := (M.mem_portsOfEdge e.val p).mp pMember
  have originalFree : M.edgeForm e.val = .nonemptyEnd .free := by
    rcases (M.mem_endEdges e.val).mp endForm with free | fixed | empty
    · exact free
    · exact False.elim ((M.isFull_iff_no_fixedEnd.mp full) e.val fixed)
    · exact False.elim (nonempty empty)
  have ownerIn : M.portAtom p ∈ S := intact (pEdge ▸ M.portAtom_mem_segmentAtoms p)
  have selected : decide (M.portAtom p ∈ Sᶜ) = false := by simp only [Finset.mem_compl, ownerIn, not_true_eq_false, decide_false]
  let q := ports.symm ⟨p, selected⟩
  have decoded : (ports q).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
  have qIntact : M.SegmentIntact S (M.portEdge (ports q).val) := by rwa [decoded, pEdge]
  obtain ⟨corr, _, form, _, sameIntact, _, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  have qFree : F.incidence.edgeForm (F.incidence.portEdge q) = .nonemptyEnd .free := by
    rw [form q, sameIntact q qIntact, M.portForm_of_intact qIntact, decoded, pEdge]
    exact originalFree
  have sides := (p1218_actual_output_literal_decoders data wf Sᶜ false).2.2.2.1
  have qBottom : F.incidence.portSide q = .bottom := (sides q).trans ((congrArg M.portSide decoded).trans pSide)
  let native : F.incidence.BottomEnd := ⟨F.incidence.portEdge q,
    (F.incidence.isBottomEnd_iff _).mpr ⟨(F.incidence.mem_endEdges _).mpr (Or.inl qFree),
      Or.inr ⟨q, (F.incidence.mem_portsOfEdge _ _).mpr rfl, qBottom⟩⟩⟩
  refine ⟨native, qFree, ?_, ?_⟩
  · intro a
    have member := q1217_actual_fixed_retained_segment_mem data wf S q qIntact a
    rwa [decoded, pEdge] at member
  · intro r same
    have originalSame := same_segment_reflect data wf S q r same
    have rIntact := (M.segmentIntact_congr S originalSame).mp qIntact
    rw [form r, sameIntact r rIntact, M.portForm_of_intact rIntact]
    exact (M.isFull_iff_no_fixedEnd.mp full) _

end Boltzmann.HardSphere
