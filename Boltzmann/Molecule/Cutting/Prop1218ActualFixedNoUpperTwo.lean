module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedUDGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo

/-!
# Upper two-connection exclusion on the actual retained molecule

Literal bottom ports retain their original owners and sides. Distinct native
bottom ports decode to distinct original bottom ports, hence distinct lines
at the same atom. Live lower witnesses therefore reflect to the original
current-state two-connection predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- An actual retained upper two-connection is an original current-state
two-connection under the literal atom decoder. -/
theorem p1218_actual_fixed_twoConnection_original
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (U : data.incidence.proposition1217UD) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    ∀ n, fixed.incidence.proposition1218UpperTwoConnection W n →
      data.incidence.proposition1218UpperTwoConnection U (atoms n).val := by
  classical
  intro fixed atoms W n connection
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf U.stateᶜ false
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf U.stateᶜ false
  obtain ⟨upper, p, hp, q, hq, lines, ⟨pIntact, b, hb, pSees⟩, ⟨qIntact, c, hc, qSees⟩⟩ := connection
  have bottom (r : fixed.incidence.Port) (member : r ∈ fixed.incidence.bottomPortsAt n) :
      (ports r).val ∈ M.bottomPortsAt (atoms n).val := by
    obtain ⟨based, side⟩ := (fixed.incidence.mem_bottomPortsAt n r).mp member
    exact (M.mem_bottomPortsAt _ _).mpr ⟨(owner r).trans (congrArg (fun a => (atoms a).val) based),
      (sides r).symm.trans side⟩
  change fixed.incidence.SegmentIntact Finset.univ (fixed.incidence.portEdge p) at pIntact
  change fixed.incidence.SegmentIntact Finset.univ (fixed.incidence.portEdge q) at qIntact
  have first := p1218_actual_fixed_live_seesAtom data wf regular U.state ∅ p b
    (by simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using pIntact) pSees
  have last := p1218_actual_fixed_live_seesAtom data wf regular U.state ∅ q c
    (by simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using qIntact) qSees
  have different : M.lineOfEdge (M.portEdge (ports p).val) ≠ M.lineOfEdge (M.portEdge (ports q).val) := by
    intro equal
    have bp := (M.mem_bottomPortsAt _ _).mp (bottom p hp)
    have bq := (M.mem_bottomPortsAt _ _).mp (bottom q hq)
    have oldPorts := M.port_eq_of_same_atom_side_line wf.linePathWellFormed wf.parentAcyclic
      (bp.1.trans bq.1.symm) (bp.2.trans bq.2.symm) equal
    have same : p = q := ports.injective (Subtype.ext oldPorts)
    exact lines (congrArg (fun r => fixed.incidence.lineOfEdge (fixed.incidence.portEdge r)) same)
  refine ⟨(Finset.mem_filter.mp upper).2, (ports p).val, bottom p hp, (ports q).val, bottom q hq,
    different, ⟨?_, (atoms b).val, (Finset.mem_filter.mp hb).2, first.2⟩,
    ⟨?_, (atoms c).val, (Finset.mem_filter.mp hc).2, last.2⟩⟩
  · simpa only [Finset.sdiff_empty] using first.1
  · simpa only [Finset.sdiff_empty] using last.1

/-- The source upper two-connection exclusion holds on the actual retained
partition, with its native geometry generated from the original UD state. -/
theorem p1218_actual_fixed_no_upperTwo
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (none : data.incidence.proposition1218SourceUpperTwoConnections U = ∅) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    fixed.incidence.proposition1218SourceUpperTwoConnections W = ∅ := by
  classical
  intro fixed W
  obtain ⟨nativeUD, _⟩ := p1218_actual_fixed_partition_isUD data wf regular U ud noTop
  have nativeNoTwo := p1218_actual_output_noTwoOvSegments data wf noTwo U.stateᶜ false
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a member
  have implemented := (proposition1218_sourceUpperTwoConnection_iff
    (generalCutOutputData_wellFormed data wf U.stateᶜ false).linePathWellFormed
    nativeNoTwo W nativeUD.2.2.2.2 a).mp (Finset.mem_filter.mp member).2
  have original := proposition1218_sourceUpperTwoConnection_of_general noTwo
    (p1218_actual_fixed_twoConnection_original data wf regular U a implemented)
  have oldMember : (generalCutOutputAtomEquiv data wf U.stateᶜ false a).val ∈
      data.incidence.proposition1218SourceUpperTwoConnections U := Finset.mem_filter.mpr ⟨original.1, original⟩
  exact Finset.notMem_empty _ (none ▸ oldMember)

end Boltzmann.Molecule.RawIncidence
