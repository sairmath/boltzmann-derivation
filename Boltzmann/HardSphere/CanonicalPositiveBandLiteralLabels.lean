module

public import Boltzmann.HardSphere.CanonicalPositiveBandHistoryWitness
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# Literal physical labels of the constructed canonical reductions

Locked source: arXiv:2408.07818v3, Definitions 3.1 and 3.6--3.8,
Definitions 3.15--3.17 with COMPLETE Footnote 6, and Definition 4.3,
printed pages 25--30 and 35. The constructed canonical reductions use
the actual assembled segment equivalence. Its original-edge particle
reader survives both the trajectory equality and the prescribed-horizon
equality; no particle permutation is introduced by either transport.

The induced line equivalence therefore equals the literal inverse of the
physical-word line naming. This includes isolated particles and empty
words. The positive view has exactly those labels, independently of its
physical width and positive-band index whenever the displayed band holds.

These are statements about the EXISTING constructed reductions, not an
identification of labels for arbitrary reductions. No additional alignment,
initial-phase separation, noGrid, terminal noncollision, uniqueness of
molecule data, history oracle or zero-layer convention is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Reading a dependent constructor after an equality transport reduces
to its genuine untransported reader, uniformly in both dependent inputs. -/
private theorem eqRec_twoArgs_particleReader
    {I : Sort*} {A : I → Sort*} {B : (index : I) → A index → Sort*}
    {C : I → Sort*} {N : ℕ} {source target : I}
    (equality : source = target)
    (build : (first : A source) → B source first → C source)
    (reader : (index : I) → C index → Fin N) (particle : Fin N)
    (base : ∀ first second, reader source (build first second) = particle)
    (first : A target) (second : B target first) :
    reader target
        ((Eq.ndrec (motive := fun index => (first : A index) → B index first → C index)
          build equality) first second) = particle := by
  cases equality
  exact base first second

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
  {query : ℝ≥0} (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)

/-- Every represented segment of the ACTUAL closed-word reduction has
the literal physical owner of EACH original member edge. -/
theorem strictPastCollisionWordClosedReduction_segmentPiece_particle
    (queryBound : query ≤ (ell : ℝ≥0) * tau.1)
    (segment : (physicalCollisionWordRawIncidence
      regular.strictPastCollisionOrderedPairs).MaximalOvSegment)
    (edge : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Edge)
    (member : edge ∈ segment.1) :
    ((certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryBound).segmentPieceEquiv segment).1.particle =
      regular.strictPastCollisionWordLineLabeling
        ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).lineOfEdge
          edge) := by
  let data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound
  let hpath : data.incidence.LinePathWellFormed :=
    physicalCollisionWordRawIncidence_linePathWellFormed regular.strictPastCollisionOrderedPairs
  let labels : NormalizedLineLabeling data.incidence := regular.strictPastCollisionWordLineLabeling
  let presentations : data.incidence.Definition73AtomBranchPresentationFamily :=
    physicalCollisionWordAtomBranchPresentationFamily regular.strictPastCollisionOrderedPairs
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    certificate.strictPastCollisionWordAssociatedState regular
  have regularState : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    certificate.strictPastCollisionWordAssociatedState_all_mem_regularContactStateSet regular
  have order : ∀ parent child, data.incidence.Parent parent child →
      state.2 child < state.2 parent := regular.strictPastCollisionWordAtomTime_lt_of_parent
  have injective : Function.Injective state.2 :=
    regular.strictPastCollisionWordMoleculeData_realTime_injective ell ellPositive tau queryBound
  have times (atom : data.incidence.Atom) :
      0 ≤ state.2 atom ∧ state.2 atom ≤ (associatedTransportTime data tau.1 : ℝ) := by
    refine ⟨(regular.strictPastCollisionWordAtomTime atom).2, ?_⟩
    have bounded : regular.strictPastCollisionWordAtomTime atom ≤
        associatedTransportTime data tau.1 := by
      rw [regular.strictPastCollisionWordMoleculeData_associatedTransportTime
        ell ellPositive tau queryBound]
      exact (regular.strictPastCollisionWordAtomTime_spec atom).2.le.trans queryBound
    exact (NNReal.coe_le_coe).2 bounded
  unfold strictPastCollisionWordClosedReduction
  apply eqRec_twoArgs_particleReader
    (A := fun trajectory => AssociatedAtomEventCorrespondence data epsilon trajectory tau.1)
    (B := fun _ events => ∀ atom,
      events.eventTime atom = regular.strictPastCollisionWordAtomTime atom)
    (reader := fun trajectory
      (reduction : AssociatedTopologicalReduction data epsilon trajectory tau.1) =>
        (reduction.segmentPieceEquiv segment).1.particle)
    (equality := certificate.strictPastCollisionWordAssembledTrajectory_eq_historyFreeContinuation
      regular)
  intro _events _eventTime
  change (hpath.definition73AssembledGeneralSegmentPieceEquiv labels presentations
    certificate.diameter_positive state regularState order injective
    (associatedTransportTime data tau.1) times segment).1.particle = labels (data.incidence.lineOfEdge edge)
  exact (hpath.definition73AssembledGeneralSegmentPieceEquiv_spec labels presentations
    certificate.diameter_positive state regularState order injective
    (associatedTransportTime data tau.1) times segment edge member).1

/-- The existing associated reduction's induced equivalence is exactly
the inverse physical naming, not just some bijection of equal finite sets. -/
theorem strictPastCollisionWordClosedReduction_lineParticleEquiv
    (queryBound : query ≤ (ell : ℝ≥0) * tau.1) :
    (certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryBound).lineParticleEquiv =
      (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs).symm := by
  let reduction := certificate.strictPastCollisionWordClosedReduction
    regular ell ellPositive tau queryBound
  apply Equiv.ext
  intro line
  let edge := (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  change (reduction.segmentPieceEquiv
    ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).maximalOvSegmentOf
      edge)).1.particle = regular.strictPastCollisionWordLineLabeling line
  exact (certificate.strictPastCollisionWordClosedReduction_segmentPiece_particle
    regular ell ellPositive tau queryBound _ edge
    ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).mem_maximalOvSegmentOf
      edge)).trans
    (congrArg regular.strictPastCollisionWordLineLabeling
      (reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line))

/-- The actual positive-band relayer preserves the same edge's physical
owner through the exact query-horizon equality. -/
theorem strictPastCollisionWordPositiveBandReduction_segmentPiece_particle
    (band : InPrescribedLayerBand ell tau.1 query)
    (segment : (physicalCollisionWordRawIncidence
      regular.strictPastCollisionOrderedPairs).MaximalOvSegment)
    (edge : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Edge)
    (member : edge ∈ segment.1) :
    ((certificate.strictPastCollisionWordPositiveBandReduction
      regular ell ellPositive tau band).segmentPieceEquiv segment).1.particle =
      regular.strictPastCollisionWordLineLabeling
        ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).lineOfEdge
          edge) := by
  have ellPos : 0 < (ell : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ellPositive)
  let width : PositiveLayerWidth :=
    ⟨query / (ell : ℝ≥0), div_pos (band.terminal_pos ellPositive) ellPos⟩
  have horizon : (ell : ℝ≥0) * width.1 = query :=
    mul_div_cancel₀ query (ne_of_gt ellPos)
  let source := regular.strictPastCollisionWordMoleculeData ell ellPositive width horizon.symm.le
  let target := regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau
  let reduction := certificate.strictPastCollisionWordClosedReduction
    regular ell ellPositive width horizon.symm.le
  have sameHorizon : associatedTransportTime source width.1 = query :=
    (regular.strictPastCollisionWordMoleculeData_associatedTransportTime
      ell ellPositive width horizon.symm.le).trans horizon
  unfold strictPastCollisionWordPositiveBandReduction
  apply eqRec_twoArgs_particleReader
    (A := fun terminal => InPrescribedTerminalBand target tau.1 terminal)
    (B := fun terminal _ => ∀ atom, reduction.events.eventTime atom ∈
      prescribedLayerTimeWindow target tau.1 terminal (target.layers.atomLayer atom))
    (reader := fun terminal
      (result : PrescribedTopologicalReduction target epsilon
        (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) tau.1 terminal) =>
        (result.segmentPieceEquiv segment).1.particle)
    (equality := sameHorizon)
  intro _actualBand _actualLayerTimes
  change (reduction.segmentPieceEquiv segment).1.particle =
    regular.strictPastCollisionWordLineLabeling (target.incidence.lineOfEdge edge)
  exact certificate.strictPastCollisionWordClosedReduction_segmentPiece_particle
    regular ell ellPositive width horizon.symm.le segment edge member

/-- The actual prescribed reduction induces the SAME literal physical
line equivalence for every positive band, including boundary queries. -/
theorem strictPastCollisionWordPositiveBandReduction_lineParticleEquiv
    (band : InPrescribedLayerBand ell tau.1 query) :
    (certificate.strictPastCollisionWordPositiveBandReduction
      regular ell ellPositive tau band).lineParticleEquiv =
      (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs).symm := by
  let reduction := certificate.strictPastCollisionWordPositiveBandReduction
    regular ell ellPositive tau band
  apply Equiv.ext
  intro line
  let edge := (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  change (reduction.segmentPieceEquiv
    ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).maximalOvSegmentOf
      edge)).1.particle = regular.strictPastCollisionWordLineLabeling line
  exact (certificate.strictPastCollisionWordPositiveBandReduction_segmentPiece_particle
    regular ell ellPositive tau band _ edge
    ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).mem_maximalOvSegmentOf
      edge)).trans
    (congrArg regular.strictPastCollisionWordLineLabeling
      (reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line))

/-- The constructed history view uses the original physical naming;
no external label-agreement premise is needed. -/
theorem strictPastCollisionWordPositiveBandView_particleLabelEquiv
    (band : InPrescribedLayerBand ell tau.1 query) :
    (certificate.strictPastCollisionWordPositiveBandView
      regular ell ellPositive tau band).particleLabelEquiv =
      (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs).symm :=
  certificate.strictPastCollisionWordPositiveBandReduction_lineParticleEquiv
    regular ell ellPositive tau band

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
