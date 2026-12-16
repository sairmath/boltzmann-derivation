module

public import Boltzmann.Estimates.Prop1217ActualUpFirstSegmentShape
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents

/-!
# A complete UP tally with its proved first-segment shapes

Retain the exact recorded execution, its original Four component budget,
and the absence of 33B/44. Every first cut on an intact nonfixed bottom
segment has Three/Four/33A shape by the actual source forest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem step_occurs {M : RawIncidence} {start fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (trace : M.ToyUpRun start steps fin)
    (entry : UpState M × Finset M.Atom) (member : entry ∈ steps) :
    ∃ next, M.UpRun start entry.1 ∧ M.UpStep entry.1 entry.2 next := by
  induction trace with
  | nil _ => exact False.elim (List.not_mem_nil member)
  | cons step _ ih =>
    rcases List.mem_cons.mp member with equal | later
    · subst entry
      exact ⟨_, UpRun.nil _, step⟩
    · obtain ⟨next, runBefore, cut⟩ := ih later
      exact ⟨next, UpRun.cons step runBefore, cut⟩

/-- The shape on an actual recorded tally follows from its legal UP
execution and source forest. No tally-level shape certificate is assumed. -/
theorem q1217_up_tally_first_segment_shape
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond Finset.univ) (noTop : M.NoCTopFixedEnd)
    {steps : List (UpState M × Finset M.Atom)} {fin : UpState M}
    (trace : M.ToyUpRun M.initialUpState steps fin) (T : M.proposition1217Tally)
    (recorded : T.steps = M.proposition1218UpCutSteps steps)
    (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps)
    (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
    (nonfixed : ∀ p : M.Port, M.SameMaximalOvSegment e.val (M.portEdge p) →
      M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed)
    (intact : M.SegmentIntact sa.1 e.val) (hit : (sa.2 ∩ M.segmentAtoms e.val).Nonempty) :
    M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
  rw [recorded, proposition1218UpCutSteps] at member
  obtain ⟨entry, filtered, equal⟩ := List.mem_map.mp member
  have actual := (List.mem_filter.mp filtered).1
  obtain ⟨next, runBefore, step⟩ := step_occurs trace entry actual
  subst sa
  exact q1217_up_forest_first_segment_shape path acyclic regular top bottom noTwo hbond forest
    noTop runBefore step e nonempty nonfixed intact hit

/-- The original terminating UP algorithm constructs one complete tally
with its original component bound and all retained bottom-segment shapes. -/
theorem q1217_exists_up_forest_segment_tally
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond Finset.univ) (noTop : M.NoCTopFixedEnd) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M) (T : M.proposition1217Tally),
      M.ToyUpRun M.initialUpState steps fin ∧ fin.remaining = ∅ ∧ T.start = Finset.univ ∧
      T.steps = M.proposition1218UpCutSteps steps ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
        ∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4)).card ∧
      ∀ sa ∈ T.steps, ∀ e : M.BottomEnd, M.edgeForm e.val ≠ .emptyEnd →
        (∀ p : M.Port, M.SameMaximalOvSegment e.val (M.portEdge p) →
          M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed) →
        M.SegmentIntact sa.1 e.val → (sa.2 ∩ M.segmentAtoms e.val).Nonempty →
        M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
  have initialNoTop : M.NoCTopFixedEndIn Finset.univ Finset.univ := by
    intro p _ kind side
    rw [M.portForm_univ p]
    exact noTop p kind side
  obtain ⟨steps, fin, T, trace, terminal, start, recorded, four, _good⟩ :=
    proposition1218_up_exists_complete_tally path acyclic regular top bottom noTwo Finset.univ initialNoTop
  have invariant := M.p1210_upInvariant_initialUpState
  have mono := M.monoProperty_initialUpState noTop
  obtain ⟨noB, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    path acyclic regular top bottom noTwo trace invariant mono recorded
  have bound := M.toyUpTrace_count_le_full_components path acyclic regular top bottom
    trace.upTrace invariant mono
  refine ⟨steps, fin, T, trace, terminal, start, recorded, noB, no44, ?_, ?_⟩
  · rw [four]
    simpa only [initialUpState, Finset.subset_univ, and_true] using bound
  · intro sa member e nonempty nonfixed intact hit
    exact q1217_up_tally_first_segment_shape path acyclic regular top bottom noTwo hbond forest noTop
      trace T recorded sa member e nonempty nonfixed intact hit

end Boltzmann.HardSphere
