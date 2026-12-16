module

public import Boltzmann.HardSphere.CanonicalPositiveBandLiteralLabels

/-!
# Exact piece descriptors of the existing canonical positive-band reduction

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17 with COMPLETE Footnote 6, Definition 4.3, and Definition 7.3
with Remark 7.4(1), printed pages 27--30, 35, and 64. The represented
piece has its full original segment time carrier and the actual member
edge's inverse-clock phase. These are readers of the EXISTING constructed
positive-band reduction, not a replacement piece equivalence.

The assembled segment specification survives the actual trajectory
equality and the actual query-horizon equality. Its time set is the full
union of the original member-edge cells, not an intersection with the
query window. Its virtual phase is the actual canonical edge phase for
EVERY edge in the segment. The literal particle reader is already supplied
by `CanonicalPositiveBandLiteralLabels`.

Empty lines and initial gaps remain included. The trajectory is the
history-free continuation of the incoming closed history, not the original
unrestricted future. The positive-band and positive-index hypotheses are
unchanged; no zero-time construction, noGrid, terminal noncollision, supplied
descriptor alignment, local oracle acceptance, or operator closure is
asserted or assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- A descriptor with an independent codomain survives an equality
transport of the genuine constructor and its two dependent inputs. -/
private theorem eqRec_twoArgs_descriptorReader
    {I : Sort*} {A : I → Sort*} {B : (index : I) → A index → Sort*}
    {C : I → Sort*} {Value : Sort*} {source target : I}
    (equality : source = target)
    (build : (first : A source) → B source first → C source)
    (reader : (index : I) → C index → Value) (value : Value)
    (base : ∀ first second, reader source (build first second) = value)
    (first : A target) (second : B target first) :
    reader target
        ((Eq.ndrec (motive := fun index => (first : A index) → B index first → C index)
          build equality) first second) = value := by
  cases equality
  exact base first second

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
  {query : ℝ≥0} (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)

/-- The closed-word reduction uses the assembled piece with its exact
full carrier and the actual phase of any original member edge. -/
private theorem strictPastCollisionWordClosedReduction_segmentPiece_descriptors
    (queryBound : query ≤ (ell : ℝ≥0) * tau.1)
    (segment : (physicalCollisionWordRawIncidence
      regular.strictPastCollisionOrderedPairs).MaximalOvSegment)
    (edge : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Edge)
    (member : edge ∈ segment.1) :
    (((certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryBound).segmentPieceEquiv segment).1.times,
      ((certificate.strictPastCollisionWordClosedReduction
        regular ell ellPositive tau queryBound).segmentPieceEquiv segment).1.virtualPhase) =
      (definition73OvSegmentTimeCell
        (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) segment,
        certificate.strictPastCollisionWordEdgePhases regular edge) := by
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
  apply eqRec_twoArgs_descriptorReader
    (A := fun trajectory => AssociatedAtomEventCorrespondence data epsilon trajectory tau.1)
    (B := fun _ events => ∀ atom,
      events.eventTime atom = regular.strictPastCollisionWordAtomTime atom)
    (reader := fun trajectory
      (reduction : AssociatedTopologicalReduction data epsilon trajectory tau.1) =>
        ((reduction.segmentPieceEquiv segment).1.times,
          (reduction.segmentPieceEquiv segment).1.virtualPhase))
    (equality := certificate.strictPastCollisionWordAssembledTrajectory_eq_historyFreeContinuation
      regular)
  intro _events _eventTime
  change
    ((hpath.definition73AssembledGeneralSegmentPieceEquiv labels presentations
      certificate.diameter_positive state regularState order injective
      (associatedTransportTime data tau.1) times segment).1.times,
      (hpath.definition73AssembledGeneralSegmentPieceEquiv labels presentations
        certificate.diameter_positive state regularState order injective
        (associatedTransportTime data tau.1) times segment).1.virtualPhase) =
      (definition73OvSegmentTimeCell state.2 segment, state.1 edge)
  have actual := hpath.definition73AssembledGeneralSegmentPieceEquiv_spec labels presentations
    certificate.diameter_positive state regularState order injective
    (associatedTransportTime data tau.1) times segment edge member
  exact Prod.ext actual.2.1 actual.2.2

/-- Relayering to the actual positive band preserves both descriptors,
including the full time set outside the closed query window. -/
private theorem strictPastCollisionWordPositiveBandReduction_segmentPiece_descriptors
    (band : InPrescribedLayerBand ell tau.1 query)
    (segment : (physicalCollisionWordRawIncidence
      regular.strictPastCollisionOrderedPairs).MaximalOvSegment)
    (edge : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Edge)
    (member : edge ∈ segment.1) :
    (((certificate.strictPastCollisionWordPositiveBandReduction
      regular ell ellPositive tau band).segmentPieceEquiv segment).1.times,
      ((certificate.strictPastCollisionWordPositiveBandReduction
        regular ell ellPositive tau band).segmentPieceEquiv segment).1.virtualPhase) =
      (definition73OvSegmentTimeCell
        (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) segment,
        certificate.strictPastCollisionWordEdgePhases regular edge) := by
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
  apply eqRec_twoArgs_descriptorReader
    (A := fun terminal => InPrescribedTerminalBand target tau.1 terminal)
    (B := fun terminal _ => ∀ atom, reduction.events.eventTime atom ∈
      prescribedLayerTimeWindow target tau.1 terminal (target.layers.atomLayer atom))
    (reader := fun terminal
      (result : PrescribedTopologicalReduction target epsilon
        (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) tau.1 terminal) =>
        ((result.segmentPieceEquiv segment).1.times,
          (result.segmentPieceEquiv segment).1.virtualPhase))
    (equality := sameHorizon)
  intro _actualBand _actualLayerTimes
  change ((reduction.segmentPieceEquiv segment).1.times,
      (reduction.segmentPieceEquiv segment).1.virtualPhase) =
    (definition73OvSegmentTimeCell
      (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) segment,
      certificate.strictPastCollisionWordEdgePhases regular edge)
  exact certificate.strictPastCollisionWordClosedReduction_segmentPiece_descriptors
    regular ell ellPositive width horizon.symm.le segment edge member

/-- The existing positive-band reduction's assigned piece has exactly
the complete original segment time carrier, with no horizon truncation. -/
theorem strictPastCollisionWordPositiveBandReduction_segmentPiece_times
    (band : InPrescribedLayerBand ell tau.1 query)
    (segment : (physicalCollisionWordRawIncidence
      regular.strictPastCollisionOrderedPairs).MaximalOvSegment) :
    ((certificate.strictPastCollisionWordPositiveBandReduction
      regular ell ellPositive tau band).segmentPieceEquiv segment).1.times =
      definition73OvSegmentTimeCell
        (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) segment := by
  obtain ⟨edge, member⟩ := segment.nonempty
  exact congrArg Prod.fst
    (certificate.strictPastCollisionWordPositiveBandReduction_segmentPiece_descriptors
      regular ell ellPositive tau band segment edge member)

/-- The existing positive-band reduction's assigned piece has the
actual inverse-clock phase of EACH original member edge. -/
theorem strictPastCollisionWordPositiveBandReduction_segmentPiece_virtualPhase
    (band : InPrescribedLayerBand ell tau.1 query)
    (segment : (physicalCollisionWordRawIncidence
      regular.strictPastCollisionOrderedPairs).MaximalOvSegment)
    (edge : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Edge)
    (member : edge ∈ segment.1) :
    ((certificate.strictPastCollisionWordPositiveBandReduction
      regular ell ellPositive tau band).segmentPieceEquiv segment).1.virtualPhase =
      certificate.strictPastCollisionWordEdgePhases regular edge := by
  exact congrArg Prod.snd
    (certificate.strictPastCollisionWordPositiveBandReduction_segmentPiece_descriptors
      regular ell ellPositive tau band segment edge member)

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
