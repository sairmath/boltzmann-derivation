module

public import Boltzmann.HardSphere.Section5ActualAEClusterOverlaps
public import Boltzmann.Molecule.TrajectoryPieceCollisionSideBounds

/-!
# Actual selected AE cluster products reduce to the original mixed molecule

On one original physical-input AE set, actual cluster reductions and the
literal paper O-time realization with its original order factor construct
a complete associated topological reduction of the SAME cluster product
to the ORIGINAL mixed molecule. Original C clocks, O clocks, full maximal
pieces, particle lines and both incidence sides are retained.

C/C and mixed C/O parent inequalities follow from actual one-sided piece
bounds; O/O uses precisely the paper order on the original common segment.
No product reduction, incidence law, flow equality, support equality or
prescribed total dynamics is assumed. This is the geometric reduction
producer on the actual selected AE representatives. No legacy total
partial-dynamics realization appears; existing actual C/piece geometry and
the new O-incidence construction are consumed. The common mixed reduction now accepts body witnesses and body O times.
The original stronger-event statements remain consumers below. The complete
mixed support is supplied here; its output-operator consumer is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)

private def actualEvents
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (collisions : M.molecule.data.incidence.CollisionAtom ≃
      CollisionOccurrenceOn epsilon gamma (associatedTransportTime M.molecule.data tau))
    (overlaps : M.molecule.data.incidence.OverlapAtom ↪
      OverlapOccurrenceOn epsilon gamma (associatedTransportTime M.molecule.data tau)) :
    AssociatedAtomEventCorrespondence M.molecule.data epsilon gamma tau := by
  have isO (atom : M.molecule.data.incidence.Atom)
      (notC : ¬ M.molecule.data.incidence.atomKind atom = .C) :
      M.molecule.data.incidence.atomKind atom = .O := by
    cases kind : M.molecule.data.incidence.atomKind atom <;> simp_all
  let eventTime := fun atom => if kind : M.molecule.data.incidence.atomKind atom = .C
    then (collisions ⟨atom, kind⟩).time else (overlaps ⟨atom, isO atom kind⟩).time
  refine ⟨eventTime, collisions, overlaps, ?_, ?_⟩
  · intro atom
    dsimp only [eventTime]
    rw [dite_eq_left atom.2]
  · intro atom
    have notC : ¬ M.molecule.data.incidence.atomKind atom.1 = .C := by rw [atom.2]; decide
    dsimp only [eventTime]
    rw [dite_eq_right notC]

private theorem parent_order_of_actual_incidence
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d M.molecule.data.incidence.lineCount}
    (pieces : M.molecule.data.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece gamma (associatedTransportTime M.molecule.data tau))
    (events : AssociatedAtomEventCorrespondence M.molecule.data epsilon gamma tau)
    (admissible : AdmissibleTrajectoryOn epsilon gamma
      (associatedReductionTimeWindow M.molecule.data tau))
    (collisionIncidence : ∀ (atom : M.molecule.data.incidence.CollisionAtom)
      (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (pieces segment).1.TouchesCollisionOnSide side (events.collisionEquiv atom))
    (overlapIncidence : ∀ (atom : M.molecule.data.incidence.OverlapAtom)
      (segment : M.molecule.data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (pieces segment).1.TouchesOverlapOnSide side (events.overlapEmbedding atom))
    (overlapTime : Definition57LayerOAtom M → ℝ≥0)
    (overlapRead : ∀ atom : M.molecule.data.incidence.OverlapAtom,
      events.eventTime atom.1 = overlapTime (M.oAtomEquiv atom))
    (order : Definition57OverlapOrderEvent M overlapTime) :
    ∀ {parent child : M.molecule.data.incidence.Atom},
      M.molecule.data.incidence.Parent parent child →
        events.eventTime child < events.eventTime parent := by
  intro parent child relation
  obtain ⟨edge, _, parentIncidence, childIncidence⟩ := relation
  let segment := M.molecule.data.incidence.maximalOvSegmentOf edge
  have parentSide : segment.IncidentAtOnSide parent .bottom :=
    ⟨edge, M.molecule.data.incidence.mem_maximalOvSegmentOf edge, parentIncidence⟩
  have childSide : segment.IncidentAtOnSide child .top :=
    ⟨edge, M.molecule.data.incidence.mem_maximalOvSegmentOf edge, childIncidence⟩
  cases parentKind : M.molecule.data.incidence.atomKind parent with
  | C =>
      let parentC : M.molecule.data.incidence.CollisionAtom := ⟨parent, parentKind⟩
      have parentTouch := collisionIncidence parentC segment .bottom parentSide
      cases childKind : M.molecule.data.incidence.atomKind child with
      | C =>
          let childC : M.molecule.data.incidence.CollisionAtom := ⟨child, childKind⟩
          have childTouch := collisionIncidence childC segment .top childSide
          obtain ⟨query, member⟩ := (pieces segment).1.nonempty
          have lower := (pieces segment).1.collisionTime_lt_of_touchesCollisionOnSide_top
            admissible (events.collisionEquiv childC) childTouch query member
          have upper := (pieces segment).1.le_collisionTime_of_touchesCollisionOnSide_bottom
            (events.collisionEquiv parentC) parentTouch query member
          rw [events.collision_time childC, events.collision_time parentC]
          exact lower.trans_le upper
      | O =>
          let childO : M.molecule.data.incidence.OverlapAtom := ⟨child, childKind⟩
          have childTouch := overlapIncidence childO segment .top childSide
          obtain ⟨query, member, after⟩ := TrajectoryLinearPiece.exists_lt_of_approaches_top childTouch.1
          have upper := (pieces segment).1.le_collisionTime_of_touchesCollisionOnSide_bottom
            (events.collisionEquiv parentC) parentTouch query member
          rw [events.overlap_time childO, events.collision_time parentC]
          exact after.trans_le upper
  | O =>
      let parentO : M.molecule.data.incidence.OverlapAtom := ⟨parent, parentKind⟩
      cases childKind : M.molecule.data.incidence.atomKind child with
      | C =>
          let childC : M.molecule.data.incidence.CollisionAtom := ⟨child, childKind⟩
          have parentTouch := overlapIncidence parentO segment .bottom parentSide
          have childTouch := collisionIncidence childC segment .top childSide
          obtain ⟨query, member, before⟩ := TrajectoryLinearPiece.exists_le_of_approaches_bottom parentTouch.1
          have lower := (pieces segment).1.collisionTime_lt_of_touchesCollisionOnSide_top
            admissible (events.collisionEquiv childC) childTouch query member
          rw [events.collision_time childC, events.overlap_time parentO]
          exact lower.trans_le before
      | O =>
          let childO : M.molecule.data.incidence.OverlapAtom := ⟨child, childKind⟩
          rw [overlapRead childO, overlapRead parentO]
          exact order (M.oAtomEquiv childO) (M.oAtomEquiv parentO)
            (M.molecule.data.incidence.precedes_of_parent ⟨edge, by
              exact M.molecule.wellFormed.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
                parentIncidence childIncidence, parentIncidence, childIncidence⟩)
            ⟨segment, ⟨.top, childSide⟩, ⟨.bottom, parentSide⟩⟩

/-- Actual first-factor cluster witnesses and the literal second-factor
O-time realization/order produce a COMPLETE reduction of the original
canonical physical cluster product to the ORIGINAL mixed molecule. -/
theorem ae_canonicalClusterProduct_associatedReduction
    (globalDeletion : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (htau : 0 < tau) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M globalDeletion labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing),
          Definition57OverlapOrderEvent M times.overlapTime →
          ∃ reduction : AssociatedTopologicalReduction M.molecule.data epsilon
              (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau,
            (∀ edge : M.molecule.data.incidence.Edge,
              (reduction.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
                Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge)) ∧
            (∀ (cluster : Definition57ExactCluster M.molecule)
              (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
              reduction.events.eventTime ((boundary.clusters.realizes cluster).cAtomEquiv atom).1.1 =
                (witnesses cluster).reduction.events.eventTime atom.1) ∧
            (∀ atom : M.molecule.data.incidence.OverlapAtom,
              reduction.events.eventTime atom.1 = times.overlapTime (M.oAtomEquiv atom)) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
    M globalDeletion labelBounds labelInjective
  filter_upwards [ae_physicalClusterProduct_admissible M boundary hd positive Lambda Gamma tau,
    ae_canonicalClusterProduct_collisionEquiv_incidence
      M globalDeletion labelBounds labelInjective hd positive Lambda Gamma tau,
    ae_physicalClusterProduct_overlapEmbedding_incidence M boundary hd positive Lambda Gamma tau]
    with initial admissible collisions overlaps
  intro witnesses indexing times paperOrder
  obtain ⟨collisionMap, collisionRead, collisionIncidence⟩ := collisions witnesses
  obtain ⟨overlapMap, overlapMapRead, overlapIncidence⟩ := overlaps witnesses indexing times
  let pieces := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
  let events := actualEvents M collisionMap overlapMap
  have overlapRead (atom : M.molecule.data.incidence.OverlapAtom) :
      events.eventTime atom.1 = times.overlapTime (M.oAtomEquiv atom) :=
    (events.overlap_time atom).trans (congrArg Prod.fst (overlapMapRead atom))
  have originalLayer (atom : M.molecule.data.incidence.Atom) :
      (M.molecule.data.layers.atomLayer atom).1 = ell := by
    have lower := AtomLayer.lower_le (M.molecule.data.layers.atomLayer atom)
    have upper := AtomLayer.le_upper (M.molecule.data.layers.atomLayer atom)
    have lowest := M.lowestLayer_eq
    have highest := M.highestLayer_eq
    omega
  let reduction : AssociatedTopologicalReduction M.molecule.data epsilon
      (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau :=
    { dimension_at_least_two := hd
      lowestLayerPositive := by rw [M.lowestLayer_eq]; exact M.layer_positive
      epsilon_pos := positive
      tau_pos := htau
      moleculeWellFormed := M.molecule.wellFormed
      trajectoryAdmissible := admissible witnesses
      segmentPieceEquiv := pieces
      events := events
      collision_incidence := collisionIncidence
      overlap_incidence := overlapIncidence
      parent_time_order := parent_order_of_actual_incidence M pieces events (admissible witnesses)
        collisionIncidence overlapIncidence times.overlapTime overlapRead paperOrder
      sameLine_sameParticle := by
        intro first second related
        obtain ⟨firstEdge, firstMember, secondEdge, secondMember, sameLine⟩ := related
        have firstRead := physicalClusterProductSegmentPieceEquiv_particle
          M boundary hd positive Lambda Gamma initial witnesses firstEdge
        have secondRead := physicalClusterProductSegmentPieceEquiv_particle
          M boundary hd positive Lambda Gamma initial witnesses secondEdge
        rw [← M.molecule.data.incidence.eq_maximalOvSegmentOf_of_mem first firstMember] at firstRead
        rw [← M.molecule.data.incidence.eq_maximalOvSegmentOf_of_mem second secondMember] at secondRead
        exact firstRead.trans ((congrArg Identity.equivFin sameLine).trans secondRead.symm)
      layer_time := by
        intro atom
        simp only [associatedLayerTimeWindow, originalLayer atom, M.lowestLayer_eq,
          Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
        cases kind : M.molecule.data.incidence.atomKind atom with
        | C =>
            let collisionAtom : M.molecule.data.incidence.CollisionAtom := ⟨atom, kind⟩
            rw [events.collision_time collisionAtom]
            simpa only [definition57ExactAssociatedTransportTime_eq] using
              (events.collisionEquiv collisionAtom).time_mem_window
        | O =>
            let overlapAtom : M.molecule.data.incidence.OverlapAtom := ⟨atom, kind⟩
            rw [events.overlap_time overlapAtom]
            simpa only [definition57ExactAssociatedTransportTime_eq] using
              (events.overlapEmbedding overlapAtom).time_mem_window }
  refine ⟨reduction, ?_, ?_, overlapRead⟩
  · exact physicalClusterProductSegmentPieceEquiv_particle M boundary hd positive Lambda Gamma initial witnesses
  · intro cluster atom
    exact (events.collision_time ((boundary.clusters.realizes cluster).cAtomEquiv atom).1).trans
      (collisionRead cluster atom)

/-- On one original-input conull set before all paper indexings, the FULL
actual paper weight constructs a reduction of the same product to the
original mixed molecule. O times and their original order are supplied by
the literal raw weight; no mixed support premise is added. -/
theorem ae_canonicalPaperSupport_associatedReduction
    (globalDeletion : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (htau : 0 < tau) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M globalDeletion labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        paperWeight M boundary hd positive Lambda Gamma tau initial indexing ≠ 0 →
        ∃ reduction : AssociatedTopologicalReduction M.molecule.data epsilon
            (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau,
          ∀ edge : M.molecule.data.incidence.Edge,
            (reduction.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
              Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
    M globalDeletion labelBounds labelInjective
  filter_upwards [ae_canonicalClusterProduct_associatedReduction M globalDeletion labelBounds
    labelInjective hd positive Lambda Gamma tau htau] with initial reduced
  intro indexing supported
  have clusterSupport := paperWeight_ne_zero_clusterSupport M boundary hd positive Lambda Gamma tau
    initial indexing supported
  have clusters := (clusterSupportIndicator_ne_zero_iff M boundary hd positive Lambda Gamma tau initial).mp
    clusterSupport
  unfold paperWeight at supported
  split at supported
  next existsTimes =>
    let times := Classical.choice existsTimes
    have ordered : Definition57OverlapOrderEvent M times.overlapTime := by
      by_contra noOrder
      exact (mul_ne_zero_iff.mp supported).2
        ((definition57PropositionIndicator_eq_zero_iff _).mpr noOrder)
    obtain ⟨reduction, particles, _, _⟩ := reduced
      (fun cluster => Classical.choice (clusters cluster)) indexing times ordered
    exact ⟨reduction, particles⟩
  next => exact (supported rfl).elim

end

end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)

/-- The retained stronger-event interface consumes the body reduction. -/
theorem ae_canonicalClusterProduct_associatedReduction
    (globalDeletion : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (htau : 0 < tau) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M globalDeletion labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial,
        ∀ (indexing : Definition57ExactPaperOAtomIndexing M)
          (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing),
          Definition57OverlapOrderEvent M times.overlapTime →
          ∃ reduction : AssociatedTopologicalReduction M.molecule.data epsilon
              (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau,
            (∀ edge : M.molecule.data.incidence.Edge,
              (reduction.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
                Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge)) ∧
            (∀ (cluster : Definition57ExactCluster M.molecule)
              (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
              reduction.events.eventTime ((boundary.clusters.realizes cluster).cAtomEquiv atom).1.1 =
                (witnesses cluster).reduction.events.eventTime atom.1) ∧
            (∀ atom : M.molecule.data.incidence.OverlapAtom,
              reduction.events.eventTime atom.1 = times.overlapTime (M.oAtomEquiv atom)) := by
  filter_upwards [Topological.ae_canonicalClusterProduct_associatedReduction M globalDeletion
    labelBounds labelInjective hd positive Lambda Gamma tau htau] with initial good
  intro witnesses indexing times ordered
  exact good (fun cluster => (witnesses cluster).toTopological) indexing times.toTopological ordered

/-- The retained literal stronger weight uses the common reduction. -/
theorem ae_canonicalPaperSupport_associatedReduction
    (globalDeletion : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (htau : 0 < tau) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
      M globalDeletion labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        paperWeight M boundary hd positive Lambda Gamma tau initial indexing ≠ 0 →
        ∃ reduction : AssociatedTopologicalReduction M.molecule.data epsilon
            (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau,
          ∀ edge : M.molecule.data.incidence.Edge,
            (reduction.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
              Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels
    M globalDeletion labelBounds labelInjective
  filter_upwards [ae_canonicalClusterProduct_associatedReduction M globalDeletion labelBounds
    labelInjective hd positive Lambda Gamma tau htau] with initial reduced
  intro indexing supported
  have clusterSupport := paperWeight_ne_zero_clusterSupport M boundary hd positive Lambda Gamma tau
    initial indexing supported
  have clusters := (clusterSupportIndicator_ne_zero_iff M boundary hd positive Lambda Gamma tau initial).mp
    clusterSupport
  unfold paperWeight at supported
  split at supported
  next existsTimes =>
    let times := Classical.choice existsTimes
    have ordered : Definition57OverlapOrderEvent M times.overlapTime := by
      by_contra noOrder
      exact (mul_ne_zero_iff.mp supported).2
        ((definition57PropositionIndicator_eq_zero_iff _).mpr noOrder)
    obtain ⟨reduction, particles, _, _⟩ := reduced
      (fun cluster => Classical.choice (clusters cluster)) indexing times ordered
    exact ⟨reduction, particles⟩
  next => exact (supported rfl).elim


end
end Boltzmann.HardSphere.Section5ActualAE
