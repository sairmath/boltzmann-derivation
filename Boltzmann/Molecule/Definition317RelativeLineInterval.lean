module

public import Boltzmann.Molecule.Definition317RelativeLineBoundary
public import Boltzmann.Molecule.LineTraversalEndpointPosition

/-!
# A relative candidate retains one consecutive block on each original line

A retained atom anywhere on an original traversal supplies a genuine induced
top boundary later in that traversal. Full relative line ownership makes
that boundary unique. Once a retained block ends, no later original atom
on that line can be retained again. This is derived from actual ports,
crossing bonds, inherited ends, and the original duplicate-free edge list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)

private theorem crossing_top_port {bond : ambient.incidence.Edge}
    {parent child : ambient.incidence.Atom}
    (via : ambient.incidence.ParentVia bond parent child)
    (kept : child ∈ completed) (omitted : parent ∉ completed) :
    ∃ port : RetainedSubmoleculePort ambient completed,
      ambient.incidence.portSide port.1 = .top ∧
      ambient.incidence.portEdge port.1 = bond ∧
      AtomSubmoleculeInducedEdgeForm ambient completed bond (.nonemptyEnd .free) := by
  obtain ⟨bottom, top, bottomAtom, bottomSide, bottomEdge, topAtom, topSide, topEdge⟩ :=
    ambient.incidence.exists_ports_of_parentVia via
  refine ⟨⟨top, topAtom ▸ kept⟩, topSide, topEdge, .crossingBond ?_⟩
  refine ⟨via.1, ⟨top, ?_, topAtom ▸ kept⟩, ⟨bottom, ?_, bottomAtom ▸ omitted⟩⟩
  · exact (ambient.incidence.mem_portsOfEdge _ _).mpr topEdge
  · exact (ambient.incidence.mem_portsOfEdge _ _).mpr bottomEdge

private theorem exists_top_boundary_in_tail
    {incoming top : ambient.incidence.Edge} {start : ambient.incidence.Atom}
    (walk : ambient.incidence.LineTraversal incoming start top)
    (topForm : ∃ status, ambient.incidence.edgeForm top = .nonemptyEnd status)
    (someKept : ∃ atom ∈ walk.atoms, atom ∈ completed) :
    ∃ (port : RetainedSubmoleculePort ambient completed) (status : EndStatus),
      ambient.incidence.portSide port.1 = .top ∧
      AtomSubmoleculeInducedEdgeForm ambient completed
        (ambient.incidence.portEdge port.1) (.nonemptyEnd status) ∧
      ambient.incidence.portEdge port.1 ∈ walk.edges.tail := by
  induction walk with
  | @finish incoming top atom serial =>
    obtain ⟨keptAtom, member, kept⟩ := someKept
    have same : keptAtom = atom := by simpa only [RawIncidence.LineTraversal.atoms,
      List.mem_singleton] using member
    subst keptAtom
    obtain ⟨port, portAtom, portSide, portEdge⟩ :=
      (ambient.incidence.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
    obtain ⟨status, form⟩ := topForm
    refine ⟨⟨port, portAtom ▸ kept⟩, status, portSide, ?_, ?_⟩
    · rw [portEdge, ← form]
      exact .inheritedEnd (by simp [form]) ⟨port, portEdge, portAtom ▸ kept⟩
    · simpa only [RawIncidence.LineTraversal.edges, List.tail_cons, List.mem_singleton]
        using portEdge
  | @step incoming bond top child parent serial via rest ih =>
    have lift (witness : ∃ atom ∈ rest.atoms, atom ∈ completed) :
        ∃ (port : RetainedSubmoleculePort ambient completed) (status : EndStatus),
          ambient.incidence.portSide port.1 = .top ∧
          AtomSubmoleculeInducedEdgeForm ambient completed
            (ambient.incidence.portEdge port.1) (.nonemptyEnd status) ∧
          ambient.incidence.portEdge port.1 ∈ (incoming :: rest.edges).tail := by
      obtain ⟨port, status, side, form, member⟩ := ih topForm witness
      exact ⟨port, status, side, form, List.mem_of_mem_tail member⟩
    obtain ⟨atom, member, kept⟩ := someKept
    rcases (List.mem_cons.mp member) with same | later
    · subst atom
      by_cases parentKept : parent ∈ completed
      · exact lift ⟨parent, rest.current_mem_atoms, parentKept⟩
      · obtain ⟨port, side, edge, form⟩ := crossing_top_port via kept parentKept
        refine ⟨port, .free, side, ?_, ?_⟩
        · simpa only [edge] using form
        · change ambient.incidence.portEdge port.1 ∈ rest.edges
          rw [edge]
          exact rest.incoming_mem_edges
    · exact lift ⟨atom, later, kept⟩

include relative in
/-- After an actual induced top boundary, a duplicate-free original
traversal ending at an original nonempty top end contains no retained atom.
The boundary may be a free crossing bond or an inherited free/fixed end. -/
theorem top_boundary_excludes_following_traversal
    (port : RetainedSubmoleculePort ambient completed) (status : EndStatus)
    (side : ambient.incidence.portSide port.1 = .top)
    (boundary : AtomSubmoleculeInducedEdgeForm ambient completed
      (ambient.incidence.portEdge port.1) (.nonemptyEnd status))
    {top : ambient.incidence.Edge} {start : ambient.incidence.Atom}
    (walk : ambient.incidence.LineTraversal (ambient.incidence.portEdge port.1) start top)
    (nodup : walk.edges.Nodup)
    (topForm : ∃ endStatus, ambient.incidence.edgeForm top = .nonemptyEnd endStatus) :
    ∀ atom ∈ walk.atoms, atom ∉ completed := by
  intro atom member kept
  obtain ⟨later, laterStatus, laterSide, laterForm, laterMember⟩ :=
    exists_top_boundary_in_tail walk topForm ⟨atom, member, kept⟩
  have sameLine := walk.lineOfEdge_eq_of_mem_edges rfl (List.mem_of_mem_tail laterMember)
  have sameEdge := relative.boundary_port_edges_eq port later .top side laterSide
    status laterStatus boundary laterForm sameLine.symm
  apply walk.incoming_not_mem_edges_tail_of_nodup nodup
  exact (congrArg (fun edge : ambient.incidence.Edge => edge ∈ walk.edges.tail) sameEdge).mpr laterMember

include relative in
/-- Along an actual original line traversal with nonempty final end,
retained atoms form one consecutive block, possibly empty. Every atom
before and after the block is omitted. The conclusion is an equality of
original atom lists, not a cardinality comparison or an added closure rule. -/
theorem retained_atoms_contiguous
    {incoming top : ambient.incidence.Edge} {start : ambient.incidence.Atom}
    (walk : ambient.incidence.LineTraversal incoming start top)
    (nodup : walk.edges.Nodup)
    (topForm : ∃ status, ambient.incidence.edgeForm top = .nonemptyEnd status) :
    ∃ before kept after : List ambient.incidence.Atom,
      walk.atoms = before ++ kept ++ after ∧
      (∀ atom ∈ before, atom ∉ completed) ∧
      (∀ atom ∈ kept, atom ∈ completed) ∧
      (∀ atom ∈ after, atom ∉ completed) := by
  have fromKept {incoming top : ambient.incidence.Edge} {start : ambient.incidence.Atom}
      (walk : ambient.incidence.LineTraversal incoming start top)
      (nodup : walk.edges.Nodup)
      (topForm : ∃ status, ambient.incidence.edgeForm top = .nonemptyEnd status)
      (startKept : start ∈ completed) :
      ∃ kept after : List ambient.incidence.Atom,
        walk.atoms = kept ++ after ∧
        (∀ atom ∈ kept, atom ∈ completed) ∧
        (∀ atom ∈ after, atom ∉ completed) := by
    induction walk with
    | @finish incoming top atom serial => exact ⟨[atom], [], rfl, by simpa, by simp⟩
    | @step incoming bond top child parent serial via rest ih =>
      have restNodup : rest.edges.Nodup := nodup.of_cons
      by_cases parentKept : parent ∈ completed
      · obtain ⟨kept, after, split, allKept, allOmitted⟩ := ih restNodup topForm parentKept
        exact ⟨child :: kept, after, congrArg (List.cons child) split,
          by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro startKept allKept,
          allOmitted⟩
      · obtain ⟨port, side, edge, form⟩ := crossing_top_port via startKept parentKept
        subst bond
        have restOmitted : ∀ atom ∈ rest.atoms, atom ∉ completed := by
          exact relative.top_boundary_excludes_following_traversal port .free side
            form rest restNodup topForm
        exact ⟨[child], rest.atoms, rfl, by simpa, restOmitted⟩
  induction walk with
  | @finish incoming top atom serial =>
    by_cases member : atom ∈ completed
    · exact ⟨[], [atom], [], rfl, by simp, by simpa, by simp⟩
    · exact ⟨[atom], [], [], rfl, by simpa, by simp, by simp⟩
  | @step incoming bond top child parent serial via rest ih =>
    by_cases member : child ∈ completed
    · obtain ⟨kept, after, split, allKept, allOmitted⟩ :=
        fromKept (.step serial via rest) nodup topForm member
      exact ⟨[], kept, after, split, by simp, allKept, allOmitted⟩
    · obtain ⟨before, kept, after, split, allBefore, allKept, allAfter⟩ := ih nodup.of_cons topForm
      exact ⟨child :: before, kept, after, congrArg (List.cons child) split,
        by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro member allBefore,
        allKept, allAfter⟩

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
