module

public import Boltzmann.Molecule.Definition73AssembledLineTrajectory
public import Boltzmann.Molecule.Definition73LineTraversalEventReaders

/-!
# Actual assembled trajectory readers at every molecular event

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8,
Definition 7.3, Remark 7.4(1), and equation (7.15), printed pages 26--28
and 64--67. An original serial pair determines the actual normalized
particle in the already defined all-line trajectory. Its incoming value
and outgoing right limit are read from the original virtual edge phases
at the literal nonnegative event time, including zero.

The atom's membership in the chosen complete traversal is proved from
actual incidence and exact owned-edge coverage. Nonempty-line status is
also derived, since an empty edge cannot carry the given incidence. No
path-membership, phase-alignment, contact, regular-state, atom-kind,
collision-realization, or total-time-order premise is supplied. Ordered
presentation pairs and their distinct particle labels are derived from
the same original line-path certificate. No physical-indicator or
Proposition 7.5 equality is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Filter Set
open scoped Topology NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem bottom_nonempty_of_serial
    (hpath : M.LinePathWellFormed) {atom : M.Atom} {lower upper : M.Edge}
    (serial : M.SerialAt atom lower upper) :
    M.edgeForm (hpath.lineEnds.bottomEndOf (M.lineOfEdge lower)).1 ≠ .emptyEnd := by
  intro hempty
  have member : lower ∈ M.edgesOfLine (M.lineOfEdge lower) :=
    (M.mem_edgesOfLine _ _).mpr rfl
  rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd _ hempty] at member
  have equal : lower = (hpath.lineEnds.bottomEndOf (M.lineOfEdge lower)).1 := by
    simpa only [Finset.mem_singleton] using member
  exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hempty atom .bottom (equal ▸ serial.1)

private theorem serialAt_of_presentation_pair {atom : M.Atom} {lower upper : M.Port}
    (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

/-- Every original serial branch reads the actual assembled particle at
its event. All required membership in the chosen complete line traversal
is derived from incidence, edge coverage, and the original path certificate. -/
theorem definition73AssembledTrajectory_serial_event
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {atom : M.Atom} {lower upper : M.Edge} (serial : M.SerialAt atom lower upper)
    (hzero : 0 ≤ times atom) :
    hpath.definition73AssembledTrajectory labels phases times ⟨times atom, hzero⟩
        (labels (M.lineOfEdge lower)) =
        Kinetic.freeTransport (times atom) (phases lower) ∧
      Tendsto (fun query : ℝ≥0 ↦
        hpath.definition73AssembledTrajectory labels phases times query
          (labels (M.lineOfEdge lower)))
        (𝓝[>] (⟨times atom, hzero⟩ : ℝ≥0))
        (𝓝 (Kinetic.freeTransport (times atom) (phases upper))) := by
  let line := M.lineOfEdge lower
  have hnonempty := bottom_nonempty_of_serial hpath serial
  have hnonemptyLine : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := hnonempty
  let chosen := hpath.definition73CertifiedLineTraversal line hnonempty
  have htop := (hpath.exists_traversal_of_bottom_not_emptyEnd line hnonempty).1
  have transition := hpath.mem_transitions_of_serialAt line hnonempty htop
    chosen.2.1 chosen.2.2.2.1 chosen.2.2.2.2 rfl serial.2.2.symm serial
  have member := chosen.2.1.atom_mem_atoms_of_mem_transitions transition
  have owner : M.lineOfEdge lower =
      M.lineOfEdge (hpath.lineEnds.bottomEndOf line).1 :=
    (hpath.lineEnds.lineOfEdge_bottomEndOf line).symm
  have hread := chosen.2.1.definition73PhasePath_serial_event_nonnegative hpath
    phases times horder member serial owner hzero
  have reader (query : ℝ≥0) :
      hpath.definition73AssembledTrajectory labels phases times query
          (labels (M.lineOfEdge lower)) =
        chosen.2.1.definition73PhasePath phases times (query : ℝ) := by
    rw [hpath.definition73AssembledTrajectory_line]
    change hpath.definition73LinePhasePath line phases times (query : ℝ) = _
    simp only [definition73LinePhasePath, dite_eq_right hnonemptyLine]
    rfl
  refine ⟨?_, ?_⟩
  · rw [reader]
    exact hread.1
  · have paths : (fun query : ℝ≥0 ↦
          hpath.definition73AssembledTrajectory labels phases times query
            (labels (M.lineOfEdge lower))) =
        (fun query : ℝ≥0 ↦ chosen.2.1.definition73PhasePath phases times (query : ℝ)) :=
      funext reader
    rw [paths]
    exact hread.2

/-- A genuine atom presentation reads its ordered incoming pair and the
joint outgoing phase limit on the actual two assembled particles. The
phases retain the paper's original virtual-position convention. -/
theorem definition73AssembledTrajectory_presentation_event
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (hzero : 0 ≤ times atom) :
    (hpath.definition73AssembledTrajectory labels phases times ⟨times atom, hzero⟩
        (labels (M.lineOfEdge (M.portEdge presentation.bottomFirst))),
      hpath.definition73AssembledTrajectory labels phases times ⟨times atom, hzero⟩
        (labels (M.lineOfEdge (M.portEdge presentation.bottomSecond)))) =
        (Kinetic.freeTransport (times atom) (presentation.incomingPhasePair phases).1,
          Kinetic.freeTransport (times atom) (presentation.incomingPhasePair phases).2) ∧
      Tendsto (fun query : ℝ≥0 ↦
        (hpath.definition73AssembledTrajectory labels phases times query
            (labels (M.lineOfEdge (M.portEdge presentation.bottomFirst))),
          hpath.definition73AssembledTrajectory labels phases times query
            (labels (M.lineOfEdge (M.portEdge presentation.bottomSecond)))))
        (𝓝[>] (⟨times atom, hzero⟩ : ℝ≥0))
        (𝓝 (Kinetic.freeTransport (times atom) (presentation.outgoingPhasePair phases).1,
          Kinetic.freeTransport (times atom) (presentation.outgoingPhasePair phases).2)) := by
  have first := hpath.definition73AssembledTrajectory_serial_event labels phases times horder
    (serialAt_of_presentation_pair presentation.first_serial) hzero
  have second := hpath.definition73AssembledTrajectory_serial_event labels phases times horder
    (serialAt_of_presentation_pair presentation.second_serial) hzero
  exact ⟨Prod.ext first.1 second.1, first.2.prodMk_nhds second.2⟩

/-- The two normalized particle labels of a genuine bottom presentation
are distinct, by actual serial-line uniqueness rather than an extra label
alignment or collision assumption. -/
theorem definition73AssembledTrajectory_presentation_labels_ne
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom) :
    labels (M.lineOfEdge (M.portEdge presentation.bottomFirst)) ≠
      labels (M.lineOfEdge (M.portEdge presentation.bottomSecond)) := by
  let pair : M.BottomPortPair atom :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  intro equal
  exact pair.lineOfPortEdge_ne hpath (labels.injective equal)

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
