module

public import Boltzmann.Molecule.OriginalEdgePhaseBoundaryNullity
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Actual null frontiers of the original finite phase boxes


The phase boxes in the printed support conditions use individual original
edges, not relative two-edge distances. Their finite intersection has null
frontier for the SAME scheduled regular joint source, by the actual
one-edge anchoring theorem. All original fixed ends and real clocks remain.
No independence, full molecule or finite-source premise is introduced.
The radius is any real number, and an empty edge carrier is allowed.

The joint star/time/ALL-fixed version transports this exact nullity through
the existing homeomorphism and pushforward measure. It is not an ambient
AE restriction to a singular source. No physical splitting-cell support,
relative-phase boundary nullity or unrestricted Delta claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalPhaseBoxFrontierNullity

open Classical MeasureTheory Set HardSphere
open NonfullFixedCoordinateTransfer OriginalEdgePhaseBoundaryNullity

noncomputable section

private theorem finiteIntersection_frontier_null
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (measure : Measure X) (pieces : Finset ι) (events : ι → Set X)
    (null : ∀ i ∈ pieces, measure (frontier (events i)) = 0) :
    measure (frontier (⋂ i ∈ pieces, events i)) = 0 := by
  classical
  revert null
  induction pieces using Finset.induction_on with
  | empty => simp
  | @insert i pieces outside ih =>
      intro null
      rw [Finset.set_biInter_insert]
      exact measure_mono_null ((frontier_inter_subset _ _).trans
        (union_subset_union inter_subset_left inter_subset_right))
        (measure_union_null (null i (Finset.mem_insert_self i pieces))
          (ih (fun j hj => null j (Finset.mem_insert_of_mem hj))))

/-- The frontier of all original position/velocity boxes is source-null,
including terminal and atom-free edges and arbitrary real radii. -/
theorem original_phase_box_frontier_eq_zero
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (centers : M.Edge → Position d) (R : ℝ) :
    schedule.definition73ScheduledRegularJointMeasure presentations epsilon
      (frontier {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ edge : M.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R ∧
          ‖(state.1 edge).2‖ ≤ R}) = 0 := by
  classical
  letI : Fintype M.Edge := Fintype.ofFinite M.Edge
  let measure := schedule.definition73ScheduledRegularJointMeasure (d := d)
    presentations epsilon
  let position : M.Edge → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    fun edge => {state | ‖(state.1 edge).1 - centers edge‖ ≤ R}
  let velocity : M.Edge → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    fun edge => {state | ‖(state.1 edge).2‖ ≤ R}
  have posNull (edge : M.Edge) : measure (frontier (position edge)) = 0 := by
    have continuousReader : Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 edge).1) := by fun_prop
    have subset := (continuousReader.frontier_preimage_subset
      (Metric.closedBall (centers edge) R)).trans
        (Set.preimage_mono Metric.frontier_closedBall_subset_sphere)
    apply measure_mono_null (by
      simpa only [position, Set.preimage_ofPred_eq, Metric.closedBall, Metric.sphere,
        dist_eq_norm] using subset)
    exact originalEdge_position_sphere_eq_zero schedule hpath presentations hd he edge
      (centers edge) R
  have velNull (edge : M.Edge) : measure (frontier (velocity edge)) = 0 := by
    have continuousReader : Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 edge).2) := by fun_prop
    have subset := (continuousReader.frontier_preimage_subset
      (Metric.closedBall (0 : Velocity d) R)).trans
        (Set.preimage_mono Metric.frontier_closedBall_subset_sphere)
    apply measure_mono_null (by
      simpa only [velocity, Set.preimage_ofPred_eq, Metric.closedBall, Metric.sphere,
        dist_eq_norm, sub_zero] using subset)
    simpa only [sub_zero] using
      originalEdge_velocity_sphere_eq_zero schedule hpath presentations hd he edge 0 R
  have jointNull (edge : M.Edge) :
      measure (frontier (position edge ∩ velocity edge)) = 0 :=
    measure_mono_null ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
      (measure_union_null (posNull edge) (velNull edge))
  simpa only [Finset.mem_univ, Set.iInter_true, Set.mem_iInter, Set.mem_inter_iff,
    Set.ofPred_forall, position, velocity, Set.inter_ofPred_eq_sep, Set.mem_ofPred_eq] using
    finiteIntersection_frontier_null measure Finset.univ
      (fun edge => position edge ∩ velocity edge) (fun edge _ => jointNull edge)

/-- The SAME original phase boxes have null frontier in the exact
star/time/ALL-fixed coordinates used by the common-profile limit. -/
theorem nonfull_joint_original_phase_box_frontier_eq_zero
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (centers : M.Edge → Position d) (R : ℝ) :
    nonfullFixedRegularJointMeasure schedule presentations epsilon
      (frontier {input : Definition73RealAssociatedVariables d M ×
          Definition73FixedPhaseConfiguration d M |
        ∀ edge : M.Edge,
          ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).1
            - centers edge‖ ≤ R ∧
          ‖(((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input).1 edge).2‖ ≤ R}) = 0 := by
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let homeomorph := nonfullFixedCoordinateHomeomorph (d := d) (M := M)
  let box : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∀ edge : M.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R ∧
      ‖(state.1 edge).2‖ ≤ R}
  change (schedule.definition73ScheduledRegularJointMeasure presentations epsilon).map chart
    (frontier (chart.symm ⁻¹' box)) = 0
  rw [Measure.map_apply chart.measurable isClosed_frontier.measurableSet]
  change schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    (homeomorph ⁻¹' frontier (homeomorph.symm ⁻¹' box)) = 0
  rw [homeomorph.preimage_frontier]
  have inverseSet : homeomorph ⁻¹' (homeomorph.symm ⁻¹' box) = box := by
    ext state
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
  rw [inverseSet]
  exact original_phase_box_frontier_eq_zero schedule hpath presentations hd he centers R

end

end Boltzmann.Molecule.OriginalPhaseBoxFrontierNullity
