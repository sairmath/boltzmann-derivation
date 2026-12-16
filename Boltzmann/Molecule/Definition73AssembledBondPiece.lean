module

public import Boltzmann.Molecule.Definition73AssembledBondInterval
public import Boltzmann.Molecule.Definition73AssembledCollisionIncidence
public import Boltzmann.Molecule.Definition73AssembledTrajectoryRegularity
public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# The genuine maximal piece on an original assembled parent bond

Locked source: arXiv:2408.07818v3, Definitions 3.1(1c), 3.7--3.8 and
Remark 7.4(1), printed pages 25--28 and 64--65. The exact interval of a
parent bond is (child time, parent time], with the child's event value
excluded and the parent's incoming value included. The actual assembled
trajectory follows the original bond's virtual phase throughout this
entire interval, not only near its endpoints.

Both endpoint atoms are regular C-events. Their genuine velocity jumps
are derived using actual bond incidence and the proved physical
participation equivalence. Extending the free-flight carrier through its
child endpoint contradicts the jump by right and left continuity;
extending beyond its parent gives a full constant-velocity neighborhood
there, again contradicting the actual jump. No maximality or jump is
supplied as a premise.

The parent time is strictly later and nonnegative by the original parent
order and the nonnegative child time. Only the child must be at or before
the observation horizon, because the global carrier's closure then meets
that horizon. The parent need not lie in the window. Child time zero and
child time equal to the horizon are retained. Explicit time injectivity
is not inferred from the whole partial-order domain. No global regularity,
maximal-piece equivalence, topological reduction, physical indicator or
Proposition 7.5 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A genuine original bond has a unique global maximal assembled piece
with its actual line label, full Ioc carrier and exact original virtual
phase. Parent nonnegativity is derived, and only the child needs to lie
at or before the observation horizon. -/
theorem existsUnique_definition73AssembledBondPiece
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hinjective : Function.Injective state.2)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    {edge : M.Edge} {parent child : M.Atom} (bond : M.ParentVia edge parent child)
    (childPresentation : M.Definition73AtomBranchPresentation child)
    (parentPresentation : M.Definition73AtomBranchPresentation parent)
    (hchildC : M.atomKind child = .C) (hparentC : M.atomKind parent = .C)
    (hchildRegular : state ∈ childPresentation.definition73RegularContactStateSet epsilon)
    (hparentRegular : state ∈ parentPresentation.definition73RegularContactStateSet epsilon)
    (hchildNonnegative : 0 ≤ state.2 child) (horizon : ℝ≥0)
    (hchildWithin : (⟨state.2 child, hchildNonnegative⟩ : ℝ≥0) ≤ horizon) :
    let parentTime : ℝ≥0 :=
      ⟨state.2 parent, hchildNonnegative.trans (horder parent child ⟨edge, bond⟩).le⟩
    ∃! piece : MaximalTrajectoryLinearPiece
        (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon,
      piece.1.particle = labels (M.lineOfEdge edge) ∧
        piece.1.times = Ioc (⟨state.2 child, hchildNonnegative⟩ : ℝ≥0) parentTime ∧
          piece.1.virtualPhase = state.1 edge := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  let childTime : ℝ≥0 := ⟨state.2 child, hchildNonnegative⟩
  have hbeforeReal : state.2 child < state.2 parent := horder parent child ⟨edge, bond⟩
  have hparentNonnegative : 0 ≤ state.2 parent := hchildNonnegative.trans hbeforeReal.le
  let parentTime : ℝ≥0 := ⟨state.2 parent, hparentNonnegative⟩
  have hbefore : childTime < parentTime := hbeforeReal
  have reader (query : ℝ≥0) (hquery : query ∈ Ioc childTime parentTime) :
      gamma query (labels (M.lineOfEdge edge)) =
        Kinetic.freeTransport (query : ℝ) (state.1 edge) := by
    have hchild : state.2 child < (query : ℝ) := hquery.1
    have hparent : (query : ℝ) ≤ state.2 parent := hquery.2
    exact hpath.definition73AssembledTrajectory_bond_interval labels
      state.1 state.2 horder bond query hchild hparent
  have childJump : VelocityDiscontinuousAt gamma (labels (M.lineOfEdge edge)) childTime := by
    obtain ⟨other, normal, collision⟩ :=
      (hpath.particleParticipates_definition73AssembledTrajectory_iff_incidence
        labels hepsilon state hinjective horder childPresentation hchildC hchildRegular
        hchildNonnegative (M.lineOfEdge edge) .top).mpr ⟨edge, bond.2.2, rfl⟩
    exact collision.discontinuities.first
  have parentJump : VelocityDiscontinuousAt gamma (labels (M.lineOfEdge edge)) parentTime := by
    obtain ⟨other, normal, collision⟩ :=
      (hpath.particleParticipates_definition73AssembledTrajectory_iff_incidence
        labels hepsilon state hinjective horder parentPresentation hparentC hparentRegular
        hparentNonnegative (M.lineOfEdge edge) .bottom).mpr ⟨edge, bond.2.1, rfl⟩
    exact collision.discontinuities.first
  have parentIn : parentTime ∈ Ioc childTime parentTime := ⟨hbefore, le_rfl⟩
  let piece : TrajectoryLinearPiece gamma horizon :=
    { particle := labels (M.lineOfEdge edge)
      times := Ioc childTime parentTime
      nonempty := ⟨parentTime, parentIn⟩
      ordConnected := ordConnected_Ioc
      closureMeetsHorizon := ⟨childTime, by
        rw [closure_Ioc hbefore.ne]
        change childTime ≤ childTime ∧ childTime ≤ parentTime
        exact ⟨le_rfl, hbefore.le⟩, bot_le, hchildWithin⟩
      freeFlight := particleFreeFlightOn_iff_exists_freeTransport.mpr
        ⟨state.1 edge, fun query hquery ↦ reader query hquery⟩ }
  have maximal : piece.IsMaximal := by
    rw [piece.isMaximal_iff]
    intro larger contains query hquery
    have parentMem : parentTime ∈ larger.times := contains.2
      (show parentTime ∈ piece.times from parentIn)
    obtain ⟨_, velocity, _, hvelocity⟩ := larger.freeFlight
    have hparticle : labels (M.lineOfEdge edge) = larger.particle := contains.1
    change childTime < query ∧ query ≤ parentTime
    constructor
    · by_contra hnot
      have hearlier : query ≤ childTime := le_of_not_gt hnot
      have childMem : childTime ∈ larger.times :=
        larger.ordConnected.out hquery parentMem ⟨hearlier, hbefore.le⟩
      have rightContinuous : ContinuousWithinAt
          (trajectoryVelocity gamma (labels (M.lineOfEdge edge))) (Ici childTime) childTime := by
        rw [hparticle]
        apply (continuousWithinAt_const : ContinuousWithinAt
          (fun _ : ℝ≥0 ↦ velocity) (Ici childTime) childTime).congr_of_eventuallyEq
        · filter_upwards [self_mem_nhdsWithin,
            Filter.Eventually.filter_mono nhdsWithin_le_nhds
              (Iio_mem_nhds hbefore)] with nearby hnearby hupper
          change childTime ≤ nearby at hnearby
          change nearby < parentTime at hupper
          exact hvelocity (larger.ordConnected.out hquery parentMem
            ⟨hearlier.trans hnearby, hupper.le⟩)
        · exact hvelocity childMem
      have leftContinuous : ContinuousWithinAt
          (trajectoryVelocity gamma (labels (M.lineOfEdge edge))) (Iic childTime) childTime :=
        hpath.velocityLeftContinuousAt_definition73AssembledTrajectory
          labels state.1 state.2 (labels (M.lineOfEdge edge)) childTime
      apply childJump
      change ContinuousAt (trajectoryVelocity gamma (labels (M.lineOfEdge edge))) childTime
      simpa only [Iic_union_Ici, continuousWithinAt_univ] using
        leftContinuous.union rightContinuous
    · by_contra hnot
      have hlater : parentTime < query := lt_of_not_ge hnot
      obtain ⟨middle, hchildMiddle, hmiddleParent⟩ := exists_between hbefore
      have middleMem : middle ∈ larger.times := contains.2
        (show middle ∈ piece.times from ⟨hchildMiddle, hmiddleParent.le⟩)
      apply parentJump
      change ContinuousAt (trajectoryVelocity gamma (labels (M.lineOfEdge edge))) parentTime
      rw [hparticle]
      apply (continuousAt_const : ContinuousAt
        (fun _ : ℝ≥0 ↦ velocity) parentTime).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hmiddleParent hlater] with nearby hnearby
      exact hvelocity (larger.ordConnected.out middleMem hquery
        ⟨hnearby.1.le, hnearby.2.le⟩)
  have phase : piece.virtualPhase = state.1 edge := by
    have actual := piece.eq_freeTransport_virtualPhase
      (show parentTime ∈ piece.times from parentIn)
    apply (Kinetic.freeTransportEquiv (parentTime : ℝ)).injective
    exact actual.symm.trans (reader parentTime parentIn)
  refine ⟨⟨piece, maximal⟩, ⟨rfl, rfl, phase⟩, ?_⟩
  intro other properties
  apply Subtype.ext
  exact TrajectoryLinearPiece.ext properties.1 properties.2.1

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
