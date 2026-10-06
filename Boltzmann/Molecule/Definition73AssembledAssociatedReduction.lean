module

public import Boltzmann.Molecule.Definition73AssembledPieceEquivalence
public import Boltzmann.Molecule.Definition73EdgeTimeCellGerms
public import Boltzmann.Molecule.Definition73AssembledAssociatedEvents

/-!
# The actual associated topological reduction of regular C-data

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8 and 3.22,
Remark 3.24, Definition 7.3 and Remark 7.4(1), printed pages 25--28,
32--33 and 64--67. A complete regular C-state in the original whole real
domain D constructs the entire existing AssociatedTopologicalReduction
certificate for its actual inverse-clock assembled trajectory.

The actual maximal-segment/piece equivalence, actual collision-event
bijection, all local admissibility fields, forward side-germ collision
incidences, parent-time order, same-line particle ownership and original
local layer membership are derived. No event or piece correspondence,
phase alignment, maximality or topological-reduction certificate is an
input. All original edges, end statuses, empty lines and labels remain.

The original well-formed molecule, dimension at least two, positive
lowest layer, positive diameter and layer width, complete C-regularity
and explicit injectivity of atom times are retained. Parent order and all
local window bounds come from the original D. The overlap-atom subtype
is empty because the source is C-only; incidental physical overlaps are
not excluded, as the source reduction requires no overlap surjectivity.

The trajectory uses the simultaneous inverse clock change, including
the virtual phases, and its global pieces are not horizon-truncated.
This is an actual associated reduction of this explicitly constructed
trajectory, not identification with prescribed governing dynamics,
the physical indicator, the printed minus input weight or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}
variable (hWF : data.WellFormed) (hd : 2 ≤ d)
variable (hlowest : 1 ≤ data.layers.bounds.ellLo)
variable (labels : NormalizedLineLabeling data.incidence)
variable (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
variable (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
variable (hC : data.incidence.IsCMolecule)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
variable (hinjective : Function.Injective state.2)

/-- The complete actual associated reduction of the inverse-clock
assembly, with the original full certificate and all its fields derived. -/
def definition73AssembledAssociatedReduction :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    AssociatedTopologicalReduction data epsilon
      (hWF.linePathWellFormed.definition73AssembledTrajectory
        labels shifted.1 shifted.2) tau.1 := by
  let hpath := hWF.linePathWellFormed
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  have htimes (atom : data.incidence.Atom) :
      0 ≤ shifted.2 atom ∧ shifted.2 atom ≤ (associatedTransportTime data tau.1 : ℝ) := by
    have bounds := definition73AllEdgeClockOrigin_symm_time_mem_localWindows
      data tau state hD atom
    exact ⟨bounds.2.1.le, bounds.2.2.le⟩
  have hshifted_regular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have hshifted_order : ∀ parent child, data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child parentRelation
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (hD.2 parent child parentRelation) origin
  have hshifted_injective : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  let pieces := hpath.definition73AssembledSegmentPieceEquiv labels presentations
    hepsilon shifted hC hshifted_regular hshifted_order hshifted_injective
    (associatedTransportTime data tau.1) htimes
  have pieceSpec (segment : data.incidence.MaximalOvSegment) :
      (pieces segment).1.particle =
          labels (data.incidence.lineOfEdge (hC.cSkeletonEdgeEquivEdge segment)) ∧
        (pieces segment).1.times =
          definition73EdgeTimeCell shifted.2 (hC.cSkeletonEdgeEquivEdge segment) ∧
        (pieces segment).1.virtualPhase = shifted.1 (hC.cSkeletonEdgeEquivEdge segment) :=
    hpath.definition73AssembledSegmentPieceEquiv_spec labels presentations
      hepsilon shifted hC hshifted_regular hshifted_order hshifted_injective
      (associatedTransportTime data tau.1) htimes segment
  let events := hpath.definition73AssembledAssociatedAtomEvents labels presentations
    tau hepsilon state hC hregular hD hinjective
  have eventTime (atom : data.incidence.Atom) :
      events.eventTime atom = (⟨shifted.2 atom, (htimes atom).1⟩ : ℝ≥0) := by
    apply Subtype.ext
    exact hpath.definition73AssembledAssociatedAtomEvents_eventTime labels presentations
      tau hepsilon state hC hregular hD hinjective atom
  have representativeEq (segment : data.incidence.MaximalOvSegment)
      (edge : data.incidence.Edge) (member : edge ∈ segment.1) :
      hC.cSkeletonEdgeEquivEdge segment = edge := by
    apply (hC.sameMaximalOvSegment_iff_eq _ _).mp
    exact data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment segment
      (hC.cSkeletonEdgeRepresentative_mem segment) member
  refine
    { dimension_at_least_two := hd
      lowestLayerPositive := hlowest
      epsilon_pos := hepsilon
      tau_pos := tau.2
      moleculeWellFormed := hWF
      trajectoryAdmissible :=
        hpath.admissibleTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm_of_realDomain
          labels presentations tau hepsilon state hC hregular hD hinjective
      segmentPieceEquiv := pieces
      events := events
      collision_incidence := ?_
      overlap_incidence := ?_
      parent_time_order := ?_
      sameLine_sameParticle := ?_
      layer_time := ?_ }
  · intro atom segment side incidence
    obtain ⟨edge, member, incidence⟩ := incidence
    have properties := pieceSpec segment
    rw [representativeEq segment edge member] at properties
    have collisionTime : (events.collisionEquiv atom).time =
        (⟨shifted.2 atom.1, (htimes atom.1).1⟩ : ℝ≥0) :=
      (events.collision_time atom).symm.trans (eventTime atom.1)
    change (pieces segment).1.ApproachesTimeFromSide side (events.collisionEquiv atom).time ∧
      ParticleParticipatesInCollisionAt epsilon
        (hpath.definition73AssembledTrajectory labels shifted.1 shifted.2)
        (events.collisionEquiv atom).time (pieces segment).1.particle
    rw [collisionTime]
    constructor
    · exact hpath.approachesTimeFromSide_of_times_eq_definition73EdgeTimeCell
        shifted.2 hshifted_order (fun current ↦ (htimes current).1)
        (pieces segment).1 side incidence properties.2.1
    · rw [properties.1]
      exact (hpath.particleParticipates_definition73AssembledTrajectory_iff_incidence
        labels hepsilon shifted hshifted_injective hshifted_order (presentations atom.1)
        (hC atom.1) (hshifted_regular atom.1) (htimes atom.1).1
        (data.incidence.lineOfEdge edge) side).mpr ⟨edge, incidence, rfl⟩
  · intro atom
    have kind := atom.2
    rw [hC atom.1] at kind
    cases kind
  · intro parent child parentRelation
    rw [eventTime child, eventTime parent]
    exact hshifted_order parent child parentRelation
  · intro first second sameLine
    obtain ⟨firstEdge, firstMember, secondEdge, secondMember, sameOwner⟩ := sameLine
    calc
      (pieces first).1.particle =
          labels (data.incidence.lineOfEdge (hC.cSkeletonEdgeEquivEdge first)) :=
        (pieceSpec first).1
      _ = labels (data.incidence.lineOfEdge (hC.cSkeletonEdgeEquivEdge second)) := by
        rw [representativeEq first firstEdge firstMember,
          representativeEq second secondEdge secondMember, sameOwner]
      _ = (pieces second).1.particle := (pieceSpec second).1.symm
  · exact hpath.definition73AssembledAssociatedAtomEvents_layer_time labels presentations
      tau hepsilon state hC hregular hD hinjective

/-- The constructed reduction keeps the literal original event time minus
the associated local-clock origin as an actual nonnegative event time. -/
theorem definition73AssembledAssociatedReduction_eventTime
    (atom : data.incidence.Atom) :
    ((hWF.definition73AssembledAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hC hregular hD hinjective).events.eventTime atom : ℝ) =
      state.2 atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) := rfl

/-- The actual reduction's segment chart retains its constructed particle,
complete incidence cell and inverse-clock original virtual phase. The
proof-only construction witnesses are derived again, not new premises. -/
theorem definition73AssembledAssociatedReduction_segmentPieceEquiv_spec
    (segment : data.incidence.MaximalOvSegment) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let piece := (hWF.definition73AssembledAssociatedReduction hd hlowest labels
      presentations tau hepsilon state hC hregular hD hinjective).segmentPieceEquiv segment
    let edge := hC.cSkeletonEdgeEquivEdge segment
    piece.1.particle = labels (data.incidence.lineOfEdge edge) ∧
      piece.1.times = definition73EdgeTimeCell shifted.2 edge ∧
        piece.1.virtualPhase = shifted.1 edge := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  have htimes (atom : data.incidence.Atom) :
      0 ≤ shifted.2 atom ∧ shifted.2 atom ≤ (associatedTransportTime data tau.1 : ℝ) := by
    have bounds := definition73AllEdgeClockOrigin_symm_time_mem_localWindows
      data tau state hD atom
    exact ⟨bounds.2.1.le, bounds.2.2.le⟩
  have hshifted_regular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have hshifted_order : ∀ parent child, data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child parentRelation
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (hD.2 parent child parentRelation) origin
  have hshifted_injective : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  exact hWF.linePathWellFormed.definition73AssembledSegmentPieceEquiv_spec
    labels presentations hepsilon shifted hC hshifted_regular hshifted_order
    hshifted_injective (associatedTransportTime data tau.1) htimes segment

end

end Boltzmann.Molecule.MoleculeData.WellFormed
