module

public import Boltzmann.Molecule.Definition73AssembledGeneralPieceEquivalence
public import Boltzmann.Molecule.Definition73SegmentTimeCellGerms
public import Boltzmann.Molecule.Definition73AssembledOverlapIncidence
public import Boltzmann.Molecule.Definition73AssembledGeneralLocalAdmissibility

/-!
# The complete actual associated reduction of regular C/O data

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8 and 3.22,
Remark 3.24, Definition 7.3 and Remark 7.4(1), printed pages 25--28,
32--33 and 64--67. Complete original regular C/O data in the whole real
domain D construct the entire existing AssociatedTopologicalReduction
for their actual inverse-clock assembled trajectory.

All thirteen fields are derived: original well-formedness and positivity,
actual local admissibility, the full original maximal-segment/global-piece
equivalence, actual collision bijection and overlap embedding, BOTH
side-incidence fields, strict parent order, line ownership and local layers.
Every original segment member edge has its exact particle, whole union
cell and inverse-clock virtual phase proved, without a singleton segment
shortcut. Original edge incidence supplies the side germ inside that union.
Overlap participation concerns its actual specified unordered pair;
incidental overlaps are not excluded.

The same explicit time injectivity, regular-contact equations, original
carriers, all end statuses and dimension/layer/diameter hypotheses remain.
Whole D is not strengthened silently to a total order. Complete REGULAR
O-data retain strict incoming sign; arbitrary grazing overlaps are not
declared regular. Every global piece is untruncated, and the clock change
acts on phases and times together. Exact construction readers are included.

This actual reduction belongs to the explicitly constructed trajectory.
It is not yet its identification with prescribed governing dynamics,
the physical-indicator measure identity, removal of singular time ties,
the printed minus input-weight bridge or Proposition 7.5.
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
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
variable (hinjective : Function.Injective state.2)

/-- The complete actual associated reduction of the inverse-clock
assembly, with the original full certificate and all its fields derived. -/
def definition73AssembledGeneralAssociatedReduction :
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
  let pieces := hpath.definition73AssembledGeneralSegmentPieceEquiv labels presentations
    hepsilon shifted hshifted_regular hshifted_order hshifted_injective
    (associatedTransportTime data tau.1) htimes
  have pieceSpec (segment : data.incidence.MaximalOvSegment)
      (edge : data.incidence.Edge) (member : edge ∈ segment.1) :
      (pieces segment).1.particle = labels (data.incidence.lineOfEdge edge) ∧
        (pieces segment).1.times = definition73OvSegmentTimeCell shifted.2 segment ∧
          (pieces segment).1.virtualPhase = shifted.1 edge :=
    hpath.definition73AssembledGeneralSegmentPieceEquiv_spec labels presentations
      hepsilon shifted hshifted_regular hshifted_order hshifted_injective
      (associatedTransportTime data tau.1) htimes segment edge member
  let events := hpath.definition73AssembledGeneralAssociatedAtomEvents labels presentations
    tau hepsilon state hregular hD hinjective
  have eventTime (atom : data.incidence.Atom) :
      events.eventTime atom = (⟨shifted.2 atom, (htimes atom).1⟩ : ℝ≥0) := by
    apply Subtype.ext
    exact hpath.definition73AssembledGeneralAssociatedAtomEvents_eventTime labels presentations
      tau hepsilon state hregular hD hinjective atom
  refine
    { dimension_at_least_two := hd
      lowestLayerPositive := hlowest
      epsilon_pos := hepsilon
      tau_pos := tau.2
      moleculeWellFormed := hWF
      trajectoryAdmissible :=
        hpath.admissibleTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm_of_allRegular_realDomain
          labels presentations tau hepsilon state hregular hD hinjective
      segmentPieceEquiv := pieces
      events := events
      collision_incidence := ?_
      overlap_incidence := ?_
      parent_time_order := ?_
      sameLine_sameParticle := ?_
      layer_time := ?_ }
  · intro atom segment side incidence
    obtain ⟨edge, member, incidence⟩ := incidence
    have properties := pieceSpec segment edge member
    have collisionTime : (events.collisionEquiv atom).time =
        (⟨shifted.2 atom.1, (htimes atom.1).1⟩ : ℝ≥0) :=
      (events.collision_time atom).symm.trans (eventTime atom.1)
    change (pieces segment).1.ApproachesTimeFromSide side (events.collisionEquiv atom).time ∧
      ParticleParticipatesInCollisionAt epsilon
        (hpath.definition73AssembledTrajectory labels shifted.1 shifted.2)
        (events.collisionEquiv atom).time (pieces segment).1.particle
    rw [collisionTime]
    constructor
    · exact hpath.approachesTimeFromSide_of_times_eq_definition73OvSegmentTimeCell
        shifted.2 hshifted_order (fun current ↦ (htimes current).1)
        segment (pieces segment).1 side member incidence properties.2.1
    · rw [properties.1]
      exact (hpath.particleParticipates_definition73AssembledTrajectory_iff_incidence
        labels hepsilon shifted hshifted_injective hshifted_order (presentations atom.1)
        atom.2 (hshifted_regular atom.1) (htimes atom.1).1
        (data.incidence.lineOfEdge edge) side).mpr ⟨edge, incidence, rfl⟩
  · intro atom segment side incidence
    obtain ⟨edge, member, incidence⟩ := incidence
    have properties := pieceSpec segment edge member
    have overlapTime : (events.overlapEmbedding atom).time =
        (⟨shifted.2 atom.1, (htimes atom.1).1⟩ : ℝ≥0) :=
      (events.overlap_time atom).symm.trans (eventTime atom.1)
    change (pieces segment).1.ApproachesTimeFromSide side (events.overlapEmbedding atom).time ∧
      (pieces segment).1.particle ∈ (events.overlapEmbedding atom).pair
    constructor
    · rw [overlapTime]
      exact hpath.approachesTimeFromSide_of_times_eq_definition73OvSegmentTimeCell
        shifted.2 hshifted_order (fun current ↦ (htimes current).1)
        segment (pieces segment).1 side member incidence properties.2.1
    · rw [properties.1]
      exact (hpath.mem_definition73AssembledGeneralOverlap_pair_iff_incidence
        labels presentations tau hepsilon state hregular hD hinjective
        atom (data.incidence.lineOfEdge edge) side).mpr ⟨edge, incidence, rfl⟩
  · intro parent child parentRelation
    rw [eventTime child, eventTime parent]
    exact hshifted_order parent child parentRelation
  · intro first second sameLine
    obtain ⟨firstEdge, firstMember, secondEdge, secondMember, sameOwner⟩ := sameLine
    exact (pieceSpec first firstEdge firstMember).1.trans
      ((congrArg labels sameOwner).trans (pieceSpec second secondEdge secondMember).1.symm)
  · exact hpath.definition73AssembledGeneralAssociatedAtomEvents_layer_time labels presentations
      tau hepsilon state hregular hD hinjective

/-- The constructed reduction keeps the literal original event time minus
the associated local-clock origin as an actual nonnegative event time. -/
theorem definition73AssembledGeneralAssociatedReduction_eventTime
    (atom : data.incidence.Atom) :
    ((hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hregular hD hinjective).events.eventTime atom : ℝ) =
      state.2 atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) := rfl

/-- The actual reduction's segment chart retains its constructed particle,
complete incidence cell and inverse-clock original virtual phase. The
proof-only construction witnesses are derived again, not new premises. -/
theorem definition73AssembledGeneralAssociatedReduction_segmentPieceEquiv_spec
    (segment : data.incidence.MaximalOvSegment)
    (edge : data.incidence.Edge) (member : edge ∈ segment.1) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let piece := (hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
      presentations tau hepsilon state hregular hD hinjective).segmentPieceEquiv segment
    piece.1.particle = labels (data.incidence.lineOfEdge edge) ∧
      piece.1.times = definition73OvSegmentTimeCell shifted.2 segment ∧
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
  exact hWF.linePathWellFormed.definition73AssembledGeneralSegmentPieceEquiv_spec
    labels presentations hepsilon shifted hshifted_regular hshifted_order
    hshifted_injective (associatedTransportTime data tau.1) htimes segment edge member

end

end Boltzmann.Molecule.MoleculeData.WellFormed
