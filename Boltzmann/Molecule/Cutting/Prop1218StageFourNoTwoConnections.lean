module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualSource
public import Boltzmann.Molecule.Cutting.Prop1218StageOneSource

/-!
# No upper two-connections along the actual Stage 4 execution

Literal retained bottom ports and their lower witnesses generate original
upper two-connections. Distinct native lines at one atom cannot collapse to
one original line, by uniqueness of an original port at an atom, side and
line. Thus the original Definition 13.12(i) exclusion survives the same
changing-carrier execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- A two-connection in the actual free partition already existed at its
literal original upper atom. No output invariant is supplied as a premise. -/
theorem p1218_stageFour_actual_twoConnection_original
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    ∀ a : free.incidence.Atom, free.incidence.proposition1218UpperTwoConnection W a →
      data.incidence.proposition1218UpperTwoConnection U (atoms a).val := by
  intro free W atoms a connection
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf Aᶜ true
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Aᶜ true
  obtain ⟨upper, p, pBottom, q, qBottom, different, ⟨_, b, bLower, pSees⟩,
    ⟨_, c, cLower, qSees⟩⟩ := connection
  have bottom (r : free.incidence.Port) (member : r ∈ free.incidence.bottomPortsAt a) :
      (ports r).val ∈ M.bottomPortsAt (atoms a).val := by
    obtain ⟨atAtom, side⟩ := (free.incidence.mem_bottomPortsAt a r).mp member
    exact (M.mem_bottomPortsAt _ _).mpr
      ⟨(owner r).trans (congrArg (fun x => (atoms x).val) atAtom), (sides r).symm.trans side⟩
  have originalLines : M.lineOfEdge (M.portEdge (ports p).val) ≠
      M.lineOfEdge (M.portEdge (ports q).val) := by
    intro same
    obtain ⟨topP, serialP⟩ := wf.linePathWellFormed.exists_serialAt_portEdge (bottom p pBottom)
    obtain ⟨topQ, serialQ⟩ := wf.linePathWellFormed.exists_serialAt_portEdge (bottom q qBottom)
    have edges := M.serialAt_edges_eq_of_same_atom_line wf.linePathWellFormed same rfl serialP serialQ
    have portEq : (ports p).val = (ports q).val :=
      wf.linePathWellFormed.eq_port_of_same_edge_on_side edges.1
        ((M.mem_bottomPortsAt _ _).mp (bottom p pBottom)).2
        ((M.mem_bottomPortsAt _ _).mp (bottom q qBottom)).2
    exact different (congrArg (fun r => free.incidence.lineOfEdge (free.incidence.portEdge r))
      (ports.injective (Subtype.ext portEq)))
  refine ⟨(Finset.mem_filter.mp upper).2, (ports p).val, bottom p pBottom,
    (ports q).val, bottom q qBottom, originalLines, ?_, ?_⟩
  · refine ⟨?_, (atoms b).val, (Finset.mem_filter.mp bLower).2, ?_⟩
    · rw [whole]
      exact fun _ _ => Finset.mem_univ _
    · exact (p1218_actual_free_output_seesAtom_iff data wf Aᶜ p b).mp pSees
  · refine ⟨?_, (atoms c).val, (Finset.mem_filter.mp cLower).2, ?_⟩
    · rw [whole]
      exact fun _ _ => Finset.mem_univ _
    · exact (p1218_actual_free_output_seesAtom_iff data wf Aᶜ q c).mp qSees

private theorem no_twoConnections_step
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom)
    (none : data.incidence.proposition1218UpperTwoConnections U = ∅) :
    (generalCutOutputData data wf Aᶜ true).incidence.proposition1218UpperTwoConnections
      (p1218_stageFour_free_partition data wf U whole A) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a member
  have original := p1218_stageFour_actual_twoConnection_original data wf U whole A a
    ((p1218_mem_upperTwoConnections _ a).mp member)
  have originalMember := (p1218_mem_upperTwoConnections U _).mpr original
  rw [none] at originalMember
  exact Finset.notMem_empty _ originalMember

/-- Absence of the implemented upper two-connection predicate is preserved
along precisely the given mixed actual execution. -/
theorem p1218_stageFour_actual_trace_no_twoConnections
    {data last : MoleculeData} {U : data.incidence.proposition1217UD}
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualTrace data U tallies last V n)
    (none : data.incidence.proposition1218UpperTwoConnections U = ∅) :
    last.incidence.proposition1218UpperTwoConnections V = ∅ := by
  induction trace with
  | nil data U => exact none
  | fixed data wf hbond U whole A inside full e boundary tally start rest ih =>
      exact ih (no_twoConnections_step data wf U whole A none)
  | isolated data wf hbond U whole A inside nonempty boundary tally start rest ih =>
      exact ih (no_twoConnections_step data wf U whole A none)

/-- The original source predicate of Definition 13.12(i) remains empty on
the same terminal UD molecule, using the proved source/port equivalence. -/
theorem p1218_stageFour_actual_trace_source_no_twoConnections
    {data last : MoleculeData} {U : data.incidence.proposition1217UD}
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualTrace data U tallies last V n)
    (noTwo : data.incidence.NoTwoOvSegments)
    (wfLast : last.WellFormed) (noTwoLast : last.incidence.NoTwoOvSegments)
    (udLast : last.incidence.proposition1217IsUDMolecule wfLast.linePathWellFormed.bondOrientation V)
    (none : data.incidence.proposition1218SourceUpperTwoConnections U = ∅) :
    last.incidence.proposition1218SourceUpperTwoConnections V = ∅ := by
  have initial : data.incidence.proposition1218UpperTwoConnections U = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    have source := proposition1218_sourceUpperTwoConnection_of_general noTwo
      ((p1218_mem_upperTwoConnections U a).mp member)
    have sourceMember : a ∈ data.incidence.proposition1218SourceUpperTwoConnections U :=
      Finset.mem_filter.mpr ⟨source.1, source⟩
    rw [none] at sourceMember
    exact Finset.notMem_empty _ sourceMember
  rw [proposition1218_sourceUpperTwoConnections_eq wfLast.linePathWellFormed noTwoLast V udLast.2.2.2.2]
  exact p1218_stageFour_actual_trace_no_twoConnections trace initial

end Boltzmann.Molecule.RawIncidence
