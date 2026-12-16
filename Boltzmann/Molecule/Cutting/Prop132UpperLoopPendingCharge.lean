module

public import Boltzmann.Molecule.Cutting.Prop132LastEndpointCharge
public import Boltzmann.Molecule.Cutting.Prop132PendingAccounting
public import Boltzmann.Molecule.Cutting.Prop132UpperLoopCharge

/-!
# Actual last-endpoint charge throughout the same original upper loop

The source crowded-terminal threshold is frozen at loop entry. Every
later phase state is an actual subset of that entry, so its original
label degrees retain the threshold bound. Literal cleanup contributes
zero edge completions. Canonical replay composes these facts through the
same original rounds and loop.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every actual phase step's completed original edge count is paid by
its own newly lost eligible labels at the original threshold. -/
theorem p132_actual_phase_pending_loss_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U : M.proposition1217UD}
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state)
    {n : M.Atom} (anchor : n ∈ U.upper)
    (choice : if (M.proposition132UpperCandidates U).Nonempty
      then M.IsLowestIn (M.proposition132UpperCandidates U) n else M.IsLowestIn U.upper n)
    {T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperFocusTrace source (M.proposition132UpperFocus U n) U.state steps T)
    {edges : Finset M.Atom} (originalEdges : edges ⊆ M.proposition132LowerTwoConnections source)
    {S : Finset M.Atom} (initial : U.state ⊆ S) {A : ℝ}
    (terminal : ∀ e : M.Edge, M.SegmentIntact S e →
      ((M.proposition132LowerTwoConnections source ∩ M.segmentAtoms e).card : ℝ) < A) :
    ∀ sa ∈ steps,
      ((M.proposition132PendingTwoConnections source edges sa.1 \
        M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card : ℝ) ≤
          A * (M.proposition132BrokenAtCut source sa.1 sa.2 ∩
            M.proposition132ChargeableLabels source sa.1).card := by
  have upperSubset : U.upper ⊆ source.upper := by rw [upper]; exact Finset.inter_subset_left
  intro sa member
  obtain ⟨V, m, state, subset, vUpper, vLower, mUpper, cut, noReverse, noBottom, _⟩ :=
    p132_actual_phase_crossing_degree path acyclic regular noTwo top bottom
      canonical upperSubset lower anchor choice trace sa member
  have sourceUpper : V.upper = source.upper ∩ V.state := by
    rw [vUpper, upper, Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
  have sourceLower : V.lower = source.lower ∩ V.state := by
    rw [vLower, lower, Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
  have bound := p132_completed_two_card_le_threshold_loss path acyclic regular noTwo top bottom
    sourceCanonical.1.2.2.2.2 sourceUpper sourceLower noReverse noBottom mUpper cut originalEdges
    (subset.trans initial) terminal
  simpa only [state] using bound

/-- Actual cleanup has no label loss and hence no completed edge loss,
so the same threshold charge holds on every step of a recorded round. -/
theorem proposition132UpperRoundTrace.pending_loss_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperRoundTrace source U steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state)
    {edges : Finset M.Atom} (originalEdges : edges ⊆ M.proposition132LowerTwoConnections source)
    {S : Finset M.Atom} (initial : U.state ⊆ S) {A : ℝ}
    (terminal : ∀ e : M.Edge, M.SegmentIntact S e →
      ((M.proposition132LowerTwoConnections source ∩ M.segmentAtoms e).card : ℝ) < A) :
    ∀ sa ∈ steps,
      ((M.proposition132PendingTwoConnections source edges sa.1 \
        M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card : ℝ) ≤
          A * (M.proposition132BrokenAtCut source sa.1 sa.2 ∩
            M.proposition132ChargeableLabels source sa.1).card := by
  cases trace with
  | @intro n B W V phaseSteps cuts anchor choice first head phase wUpper wLower cleanup vUpper vLower exhausted =>
      have phaseBound := p132_actual_phase_pending_loss_bound path acyclic regular noTwo top bottom
        sourceCanonical canonical upper lower anchor choice phase originalEdges initial terminal
      obtain ⟨wSubset, wInv⟩ := p132_actual_phase_terminal_invariant path acyclic regular noTwo
        top bottom canonical lower anchor choice phase wUpper wLower
      have sourceUpper : W.upper = source.upper ∩ W.state := by
        rw [wUpper, upper, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
      have sourceLower : W.lower = source.lower ∩ W.state := by
        rw [wLower, lower, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
      have cleanupEmpty := p132_degreeTwoRun_each_label_loss_empty path acyclic regular top bottom
        source cleanup W rfl sourceUpper sourceLower wInv
      intro sa member
      rcases List.mem_append.mp member with inPhase | inCleanup
      · exact phaseBound sa inPhase
      · have labelEmpty := cleanupEmpty sa inCleanup
        have pendingEmpty := p132_pending_loss_empty_of_label_loss_empty source edges labelEmpty
        rw [pendingEmpty, labelEmpty, Finset.empty_inter, Finset.card_empty]
        simp

/-- The same original upper loop carries the actual threshold loss bound
through all phases and literal cleanups, with its fixed original edges. -/
theorem proposition132UpperLoopTrace.pending_loss_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperLoopTrace source U steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    {edges : Finset M.Atom} (originalEdges : edges ⊆ M.proposition132LowerTwoConnections source)
    {S : Finset M.Atom} {A : ℝ}
    (terminal : ∀ e : M.Edge, M.SegmentIntact S e →
      ((M.proposition132LowerTwoConnections source ∩ M.segmentAtoms e).card : ℝ) < A) :
    M.proposition1217IsCanonicalUD hbond U → U.state ⊆ S →
      U.upper = source.upper ∩ U.state → U.lower = source.lower ∩ U.state →
      ∀ sa ∈ steps,
        ((M.proposition132PendingTwoConnections source edges sa.1 \
          M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card : ℝ) ≤
            A * (M.proposition132BrokenAtCut source sa.1 sa.2 ∩
              M.proposition132ChargeableLabels source sa.1).card := by
  induction trace with
  | nil U _ => intro canonical initial upper lower sa member; simp at member
  | @cons U W V roundSteps rest roundTrace tail ih =>
      intro canonical initial upper lower sa member
      rcases List.mem_append.mp member with inRound | inTail
      · exact roundTrace.pending_loss_bound path acyclic regular noTwo top bottom
          sourceCanonical canonical upper lower originalEdges initial terminal sa inRound
      · obtain ⟨wSubset, wUpper, wLower, wCanonical⟩ :=
          roundTrace.canonical path acyclic regular noTwo top bottom canonical lower
        have sourceUpper : W.upper = source.upper ∩ W.state := by
          rw [wUpper, upper, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
        have sourceLower : W.lower = source.lower ∩ W.state := by
          rw [wLower, lower, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
        exact ih wCanonical (wSubset.trans initial) sourceUpper sourceLower sa inTail

end Boltzmann.Molecule.RawIncidence
