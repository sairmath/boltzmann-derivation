module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeTallyReplay
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeLiveSees
public import Boltzmann.Molecule.Cutting.Prop1218CurrentCutLaterState

/-!
# Later elementary geometry on the actual fixed output

The fixed branch of the physical cut represents the original remainder.
Its later degrees, C-fixed sides and live piece bonds use the literal
actual-output atom and port readers. This is the geometry needed to
replay a given fixed-branch tally after the free branch has been exhausted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open OvSegment OvSegment.GeneralCutLinePath OvSegment.AffectedSegmentPorts

/-- A surviving atom of the actual fixed branch has the degree of the
same original atom after precisely the same later deletions. -/
theorem p1218_actual_fixed_degree_sdiff
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    ∀ a : F.incidence.Atom, (atoms a).val ∉ D →
      F.incidence.degreeIn (Finset.univ.filter (fun b => (atoms b).val ∉ D)) a =
        data.incidence.degreeIn (S \ D) (atoms a).val := by
  intro F atoms a survives
  have state : (Finset.univ.filter (fun b : F.incidence.Atom => (atoms b).val ∉ D)) =
      Finset.univ.filter (fun b => (atoms b).val ∈ S \ D) := by
    ext b
    have retained : (atoms b).val ∈ S := by simpa using (atoms b).property
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, retained, true_and]
  rw [state, p1218_actual_output_state_degree data wf Sᶜ (S \ D) false]
  exact p1218_currentCut_degree_sdiff wf.linePathWellFormed wf.parentAcyclic regular S D
    (Finset.mem_sdiff.mpr ⟨by simpa using (atoms a).property, survives⟩)

/-- The literal C-port fixed predicate agrees with the original remainder
at every surviving owner after the same later deletions. -/
theorem p1218_actual_fixed_cPort_fixed_sdiff_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ p : F.incidence.Port, M.portAtom (ports p).val ∉ D →
      M.atomKind (M.portAtom (ports p).val) = .C →
      (F.incidence.portForm (Finset.univ.filter (fun b => (atoms b).val ∉ D)) p =
        .nonemptyEnd .fixed ↔ M.portForm (S \ D) (ports p).val = .nonemptyEnd .fixed) := by
  intro M F atoms ports p survives hC
  have state : (Finset.univ.filter (fun b : F.incidence.Atom => (atoms b).val ∉ D)) =
      Finset.univ.filter (fun b => (atoms b).val ∈ S \ D) := by
    ext b
    have retained : (atoms b).val ∈ S := by simpa using (atoms b).property
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, retained, true_and]
  rw [state, p1218_actual_output_state_portForm data wf Sᶜ (S \ D) false]
  exact p1218_currentCut_cPort_fixed_sdiff_iff wf.linePathWellFormed wf.parentAcyclic S D
    (Finset.mem_sdiff.mpr ⟨by simpa using (ports p).property, survives⟩) hC

/-- A Two singleton on any later state of an actual fixed output keeps
its original degree and fixed-side condition under the literal decoder. -/
theorem p1218_actual_fixed_twoAt
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ a : F.incidence.Atom, decode a ∉ D → F.incidence.PieceIsTwoAt V {a} a →
      M.PieceIsTwoAt (S \ D) {decode a} (decode a) := by
  intro M F atoms decode V a survives two
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  have regF := generalCutOutputData_isRegular data wf Sᶜ regular false
  obtain ⟨kinds, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have degree : M.degreeIn (S \ D) (decode a) = 2 :=
    (p1218_actual_fixed_degree_sdiff data wf regular S D a survives).symm.trans
      ((F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF
        (Finset.mem_singleton_self a)).symm.trans two.1)
  apply M.pieceIsTwoAt_of_degreeIn_two wf.linePathWellFormed wf.parentAcyclic regular
    (Finset.mem_sdiff.mpr ⟨by simpa using (atoms a).property, survives⟩) degree
  intro hC
  have nativeKind : F.incidence.atomKind a = .C := (kinds a).trans hC
  have liftFixed (q : M.Port) (qOwner : M.portAtom q = decode a)
      (qFixed : M.portForm (S \ D) q = .nonemptyEnd .fixed) :
      ∃ p : F.incidence.Port,
        p ∈ F.incidence.fixedPiecePortsAt V {a} a ∧ F.incidence.portSide p = M.portSide q := by
    have selected : decide (M.portAtom q ∈ Sᶜ) = false := by
      rw [qOwner]
      exact (atoms a).property
    let p := ports.symm ⟨q, selected⟩
    have decoded : (ports p).val = q :=
      congrArg Subtype.val (ports.apply_symm_apply ⟨q, selected⟩)
    have owner : F.incidence.portAtom p = a := by
      apply atoms.injective
      apply Subtype.ext
      exact (owners p).symm.trans ((congrArg M.portAtom decoded).trans qOwner)
    have fixed : F.incidence.portForm V p = .nonemptyEnd .fixed := by
      apply (p1218_actual_fixed_cPort_fixed_sdiff_iff data wf S D p
        (by rw [owners, owner]; exact survives) (by rw [owners, owner]; exact hC)).mpr
      rwa [decoded]
    refine ⟨p, ?_, (sides p).trans (congrArg M.portSide decoded)⟩
    rw [F.incidence.fixedPiecePortsAt_eq wfF.linePathWellFormed regF
      (Finset.mem_singleton_self a)]
    exact (F.incidence.mem_fixedPortsIn _ _ _).mpr ⟨owner, fixed⟩
  rcases two.2.1 nativeKind with top | bottom
  · refine ⟨.top, fun q owner fixed => ?_⟩
    obtain ⟨p, member, side⟩ := liftFixed q owner fixed
    exact side.symm.trans (top p member)
  · refine ⟨.bottom, fun q owner fixed => ?_⟩
    obtain ⟨p, member, side⟩ := liftFixed q owner fixed
    exact side.symm.trans (bottom p member)

/-- A live sight line in a later state of the same actual
standalone fixed output is an original live sight line after precisely the
same deletion. The endpoint and port are decoded literally. -/
theorem p1218_actual_fixed_live_seesAtom
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let portsF := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ (p : F.incidence.Port) (a : F.incidence.Atom),
      F.incidence.SegmentIntact
          (Finset.univ.filter (fun b => (atomsF b).val ∉ D))
          (F.incidence.portEdge p) →
      F.incidence.SeesAtom p a →
        M.SegmentIntact (S \ D) (M.portEdge (portsF p).val) ∧
        M.SeesAtom (portsF p).val (atomsF a).val := by
  classical
  intro M F atomsF portsF p a intact sees
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  let N0 := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ
  have bondF := F.incidence.edgeForm_eq_bond_of_seesAtom wfF.linePathWellFormed sees
  obtain ⟨corr, _, form, _, _, sameBond, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  have literal : (corr p).val = (portsF p).val :=
    sameBond p bondF
  have originalBond : M.portForm S (portsF p).val = .bond := by
    have result := (form p).symm.trans bondF
    rwa [literal] at result
  have initialIntact : M.SegmentIntact S (M.portEdge (portsF p).val) :=
    ((M.portForm_eq_bond_iff S (portsF p).val).mp originalBond).1
  have originalSees : M.SeesAtom (portsF p).val
      (atomsF a).val :=
    (p1218_stageFour_fixed_state_intact_sees_iff data wf S
      p a initialIntact).mp sees
  have state : (Finset.univ.filter (fun b : F.incidence.Atom => (atomsF b).val ∉ D)) =
      Finset.univ.filter (fun b => (atomsF b).val ∈ S \ D) := by
    ext b
    have retained : (atomsF b).val ∈ S := by simpa using (atomsF b).property
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, retained, true_and]
  rw [state] at intact
  have wholeIntact : N0.SegmentIntact (S \ D) (N0.portEdge (portsF p).val) :=
    (p1218_actual_output_state_segmentIntact data wf Sᶜ (S \ D) false p).mp intact
  have unaffected : ¬ OriginalClassAffected wf.linePathWellFormed Sᶜ
      (M.maximalOvSegmentOf (M.portEdge (portsF p).val)) := by
    intro affected
    obtain ⟨b, member, outside⟩ :=
      ((ActualNestedConsumedMask.affected_iff wf.linePathWellFormed Sᶜ
        (M.portEdge (portsF p).val)).mp affected).1
    exact (Finset.mem_compl.mp outside) (initialIntact member)
  have carrier : N0.segmentAtoms (N0.portEdge (portsF p).val) =
      M.segmentAtoms (M.portEdge (portsF p).val) :=
    ActualNestedConsumedMask.cut_segmentAtoms wf.linePathWellFormed wf.parentAcyclic Sᶜ
      (portsF p).val unaffected
  refine ⟨?_, originalSees⟩
  change N0.segmentAtoms (N0.portEdge (portsF p).val) ⊆ S \ D at wholeIntact
  rwa [carrier] at wholeIntact


end Boltzmann.Molecule.RawIncidence
