module

public import Boltzmann.Molecule.Cutting.Prop132PendingTwoConnections
public import Boltzmann.Molecule.Cutting.Prop132CrowdedForestBudget

/-!
# Charge actual last-endpoint losses by original segment degrees

Every original M2 edge completed at an actual upper step is incident to
one of that step's newly broken chargeable labels. Counting the literal
source incidences bounds these completions by their original degrees.
The actual crowded-terminal test bounds each surviving label's degree
by the original threshold A, producing the local P2 charge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual completed M2 edges are covered by source incidences at the
same step's lost chargeable labels. -/
theorem p132_completed_two_card_le_degree_sum
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD}
    (sourceReverse : ∀ a ∈ source.lower, ∀ b ∈ source.upper, ¬ M.Parent a b)
    (upperID : current.upper = source.upper ∩ current.state)
    (lowerID : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    {m : M.Atom} (upper : m ∈ current.upper) {B : Finset M.Atom}
    (cut : M.proposition132UpperCut source current.state m B)
    {edges : Finset M.Atom} (originalEdges : edges ⊆ M.proposition132LowerTwoConnections source) :
    (M.proposition132PendingTwoConnections source edges current.state \
      M.proposition132PendingTwoConnections source edges (current.state \ B)).card ≤
      ∑ label ∈ M.proposition132BrokenAtCut source current.state B ∩
        M.proposition132ChargeableLabels source current.state, M.proposition132SegmentDegree source label := by
  classical
  let lost := M.proposition132BrokenAtCut source current.state B ∩ M.proposition132ChargeableLabels source current.state
  let incident (label : M.MaximalOvSegment) := (M.proposition132LowerTwoConnections source).filter
    (fun k => label ∈ M.proposition1218StageThreeUpperCrossingSegments source {k})
  have cover : M.proposition132PendingTwoConnections source edges current.state \
      M.proposition132PendingTwoConnections source edges (current.state \ B) ⊆ lost.biUnion incident := by
    intro k finished
    obtain ⟨label, labelLost, atAtom⟩ := p132_completed_two_has_chargeable_endpoint
      path acyclic regular noTwo top bottom sourceReverse upperID lowerID noReverse noBottom upper cut originalEdges finished
    have selected := (Finset.mem_filter.mp (Finset.mem_sdiff.mp finished).1).1
    exact Finset.mem_biUnion.mpr ⟨label, labelLost, Finset.mem_filter.mpr ⟨originalEdges selected, atAtom⟩⟩
  exact (Finset.card_le_card cover).trans Finset.card_biUnion_le

/-- The literal crowded-terminal test bounds the original degree of any
label still intact in that exact state; all segment representatives agree. -/
theorem p132_intact_label_degree_lt
    (source : M.proposition1217UD) {S : Finset M.Atom} {A : ℝ}
    (terminal : ∀ e : M.Edge, M.SegmentIntact S e →
      ((M.proposition132LowerTwoConnections source ∩ M.segmentAtoms e).card : ℝ) < A)
    {label : M.MaximalOvSegment} (member : label ∈ M.proposition132IntactLabels source S) :
    (M.proposition132SegmentDegree source label : ℝ) < A := by
  obtain ⟨original, e, eLabel, intact⟩ := Finset.mem_filter.mp member
  obtain ⟨f, hf, fLabel⟩ := Finset.mem_image.mp original
  obtain ⟨_, originalIntact, _, _, _, upper⟩ := Finset.mem_filter.mp hf
  have same := (p1218_boundary_segmentOf_eq e f).mp (eLabel.trans fLabel.symm)
  have fIntact : M.SegmentIntact S f := (M.segmentIntact_congr S same).mp intact
  rw [← fLabel, p132_segment_degree_eq_seed_card source f originalIntact upper]
  exact terminal f fIntact

/-- At a later actual upper step, the crowded-terminal state bounds the
number of completed original M2 edges by A times the number of actually
lost chargeable labels. -/
theorem p132_completed_two_card_le_threshold_loss
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD}
    (sourceReverse : ∀ a ∈ source.lower, ∀ b ∈ source.upper, ¬ M.Parent a b)
    (upperID : current.upper = source.upper ∩ current.state)
    (lowerID : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    {m : M.Atom} (upper : m ∈ current.upper) {B : Finset M.Atom}
    (cut : M.proposition132UpperCut source current.state m B)
    {edges : Finset M.Atom} (originalEdges : edges ⊆ M.proposition132LowerTwoConnections source)
    {S : Finset M.Atom} (subset : current.state ⊆ S) {A : ℝ}
    (terminal : ∀ e : M.Edge, M.SegmentIntact S e →
      ((M.proposition132LowerTwoConnections source ∩ M.segmentAtoms e).card : ℝ) < A) :
    ((M.proposition132PendingTwoConnections source edges current.state \
      M.proposition132PendingTwoConnections source edges (current.state \ B)).card : ℝ) ≤
        A * (M.proposition132BrokenAtCut source current.state B ∩
          M.proposition132ChargeableLabels source current.state).card := by
  classical
  let lost := M.proposition132BrokenAtCut source current.state B ∩ M.proposition132ChargeableLabels source current.state
  have bounded := p132_completed_two_card_le_degree_sum path acyclic regular noTwo top bottom
    sourceReverse upperID lowerID noReverse noBottom upper cut originalEdges
  calc
    _ ≤ ∑ label ∈ lost, (M.proposition132SegmentDegree source label : ℝ) := by exact_mod_cast bounded
    _ ≤ ∑ _label ∈ lost, A := by
      apply Finset.sum_le_sum
      intro label member
      have before := (Finset.mem_sdiff.mp (Finset.mem_inter.mp member).1).1
      exact (p132_intact_label_degree_lt source terminal (p132_intact_labels_mono source subset before)).le
    _ = A * lost.card := by simp [mul_comm]

end Boltzmann.Molecule.RawIncidence
