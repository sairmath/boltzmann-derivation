module

public import Boltzmann.Molecule.TrajectoryPiecePointwiseFreeFlight
public import Boltzmann.Molecule.Definition73OvSegmentCellNeighborhood
public import Boltzmann.Molecule.Definition73AssembledOvSegmentFreeFlight

/-!
# Actual assembled pointwise free flight away from particle jumps

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7--3.8
and Definition 3.15, printed pages 4, 27--28 and 30--31. Every particle
of the actual regular C/O assembly satisfies the literal pointwise
within-half-line free-flight equation wherever its velocity does not jump.

The original segment-cell partition selects the segment containing the
actual query on that particle's original line. Actual regular O equations
give its full affine phase, and its original ordered representation gives
order connectedness. The query itself certifies nonemptiness and closure
meeting the auxiliary horizon chosen to be that same query. Thus no
restriction on the original real atom times or observation horizon is added.

The no-jump condition excludes equality at the actual C outer boundary,
so the segment cell is a genuine neighborhood of the query. The existing
actual-piece derivative lemma gives equation (1.3), including the one-sided
law at zero. Neither mere half-open membership nor global admissibility
is substituted for this neighborhood proof.

This proves the pointwise motion law of the actual assembly. It does not
identify an enabled-pair predicate, a history oracle or prescribed flow,
remove grazing or singular time ties, or prove the physical indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

/-- Actual regular C/O assembly satisfies the pointwise free-flight law
at every non-jumping particle query, for arbitrary original real atom times. -/
theorem originalFreeFlightAt_definition73AssembledTrajectory_of_not_velocityDiscontinuousAt
    {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2)
    (particle : Fin M.lineCount) (query : ℝ≥0)
    (hnojump : ¬ VelocityDiscontinuousAt
      (hpath.definition73AssembledTrajectory labels state.1 state.2) particle query) :
    OriginalFreeFlightAt
      (hpath.definition73AssembledTrajectory labels state.1 state.2) particle query := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  obtain ⟨segment, properties, _⟩ :=
    hpath.existsUnique_segment_mem_definition73OvSegmentTimeCell state.2 horder
      (labels.symm particle) query
  obtain ⟨edge, member⟩ := segment.nonempty
  have particleEq : labels (M.lineOfEdge edge) = particle :=
    (congrArg labels (properties.1 edge member)).trans (labels.apply_symm_apply particle)
  let piece : TrajectoryLinearPiece gamma query :=
    { particle := labels (M.lineOfEdge edge)
      times := definition73OvSegmentTimeCell state.2 segment
      nonempty := ⟨query, properties.2⟩
      ordConnected := hpath.ordConnected_definition73OvSegmentTimeCell state.2 horder segment
      closureMeetsHorizon := ⟨query, subset_closure properties.2, bot_le, le_rfl⟩
      freeFlight := hpath.particleFreeFlightOn_definition73OvSegmentTimeCell
        labels presentations epsilon state hregular horder segment edge member }
  have noJump : ¬ VelocityDiscontinuousAt gamma (labels (M.lineOfEdge edge)) query := by
    simpa only [particleEq] using hnojump
  have neighborhood := hpath.definition73OvSegmentTimeCell_mem_nhds_of_not_velocityDiscontinuousAt
    labels presentations hepsilon state hregular horder hinjective
    segment edge member query properties.2 noJump
  have actual := piece.originalFreeFlightAt_of_times_mem_nhds query neighborhood
  change OriginalFreeFlightAt gamma (labels (M.lineOfEdge edge)) query at actual
  simpa only [particleEq] using actual

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
