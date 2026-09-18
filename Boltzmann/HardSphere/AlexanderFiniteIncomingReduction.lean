import Boltzmann.HardSphere.AlexanderWordSelfParse
import Boltzmann.HardSphere.AlexanderIncomingContinuationCertificate
import Boltzmann.HardSphere.AlexanderPrescribedObservationView
import Boltzmann.HardSphere.AlexanderTruncatedUnconditionalBound

/-!
# Constructed C-reductions for arbitrary finite incoming physical histories

An arbitrary actual modified certificate with finite incoming collisions
constructs its OWN well-formed source molecule and full literal word parse.
The established physical prefix APIs then supply the genuine maximal-piece
equivalence and side incidence, with original particle labels. No ambient
source, reduction, parse or semantic oracle is assumed.

The whole original closed history is preserved by the proved stopped free
continuation; a terminal outgoing reflection is not retained. The unchanged
Definition 4.3 positive-history consumer is filled. For actual concrete
truncated certificates even the finite-carrier input is derived internally.
This does not assert first-band zero-layer soundness, arbitrary layer/link
uniqueness, or equality with the printed governing rule.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.HardSphere

open Set Boltzmann.Molecule

set_option maxHeartbeats 1000000

/-- Every finite incoming physical history in a positive prescribed band
constructs a genuine existing C-reduction with correct physical labels.
The only finiteness condition is on the STRICT incoming carrier. The source
molecule, its well-formedness, word, parse and physical equivalences are
constructed, not supplied as additional certificates. -/
theorem ModifiedDynamicsCertificate.finiteIncoming_exists_incomingHistoryReduction
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    {T : ℝ≥0} (finite : (collisionTimes ε certificate.trajectory ∩ Iio T).Finite)
    (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0) (duration : 0 < tau)
    (band : InPrescribedLayerBand ell tau T) :
    ∃ (stopped : ModifiedDynamicsCertificate ε (alexanderIncomingStoppedGoverningProperty Pro T) Z)
        (view : Definition43PositiveCMoleculePrefixView N),
      TrajectoryPrefixEquivalent T stopped.trajectory certificate.trajectory ∧
      collisionTimes ε stopped.trajectory = collisionTimes ε certificate.trajectory ∩ Iio T ∧
      ∃ reduction : PrescribedTopologicalReduction view.data ε stopped.trajectory tau T,
        Definition43PositiveParticleLabelAgreement view reduction := by
  have positiveIndex : 0 < (ell : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one positive)
  have positiveTime : 0 < T := (mul_pos positiveIndex duration).trans_le band.1
  obtain ⟨stopped, history, carrier⟩ := certificate.exists_incomingFreeContinuation positiveTime finite
  have allFinite : (collisionTimes ε stopped.trajectory).Finite := by rwa [carrier]
  obtain ⟨word, actual, _length⟩ := exists_actualBackwardCollisionWord_of_finite (T + 1)
    (allFinite.inter_of_left (Iio (T + 1)))
  let source : MoleculeData := AlexanderWordIncidence.observationMolecule actual ell positive tau
  have sourceWellFormed : source.WellFormed :=
    AlexanderWordIncidence.observationMoleculeWellFormed actual ell positive tau
  have parsed : AlexanderPrescribedWordParse source (AlexanderWordIncidence.lineLabels word)
      word Finset.univ := AlexanderWordIncidence.selfParse word actual ell positive tau
  have eventBefore (t : ℝ≥0) (event : Boltzmann.HardSphere.CollisionAt ε stopped.trajectory t) : t < T := by
    have member : t ∈ collisionTimes ε stopped.trajectory := event
    rw [carrier] at member
    exact member.2
  have after : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  have exactLaw : ∀ t, Boltzmann.HardSphere.CollisionAt ε stopped.trajectory t → (t < T + 1 ↔ t ≤ T) := by
    intro t event
    exact ⟨fun _ => (eventBefore t event).le, fun _ => (eventBefore t event).trans after⟩
  let view : Definition43PositiveCMoleculePrefixView N :=
    AlexanderPrescribedPrefix.observationPrefixView (data := source)
      (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
      actual parsed sourceWellFormed ell positive tau
  let reduction : PrescribedTopologicalReduction view.data ε stopped.trajectory tau T :=
    AlexanderPrescribedPrefix.observationPrescribedReduction (data := source)
      (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
      stopped actual parsed sourceWellFormed ell positive tau exactLaw after duration band
  exact ⟨stopped, view, history, carrier, reduction,
    AlexanderPrescribedPrefix.observationPrescribedReduction_particleLabelAgreement
      (data := source) (labels := AlexanderWordIncidence.lineLabels word) (completed := Finset.univ)
      stopped actual parsed sourceWellFormed ell positive tau exactLaw after duration band⟩

/-- The unchanged complete positive-history consumer is inhabited for ANY
actual modified history with finite strict incoming events. No ambient
molecule, source parse, reduction or label-agreement hypothesis remains. -/
theorem ModifiedDynamicsCertificate.finiteIncoming_exists_positiveHistoryWitness
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    {T : ℝ≥0} (finite : (collisionTimes ε certificate.trajectory ∩ Iio T).Finite)
    (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0) (duration : 0 < tau)
    (band : InPrescribedLayerBand ell tau T) :
    ∃ view : Definition43PositiveCMoleculePrefixView N,
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers view)) := by
  obtain ⟨stopped, view, history, _carrier, reduction, labels⟩ :=
    certificate.finiteIncoming_exists_incomingHistoryReduction finite ell positive tau duration band
  exact ⟨view, ⟨Definition43HistoryReductionWitness.positiveLayers
    view stopped.trajectory stopped.admissible history reduction labels⟩⟩

/-- For the concrete physical truncated rule, incoming finiteness is
DERIVED from its unconditional collision bound. Thus every actual positive-
band history fills the existing semantic reduction witness with no source,
parse, reduction, finite-count or exceptional-set premise. -/
theorem ModifiedDynamicsCertificate.truncatedHistory_exists_positiveHistoryWitness
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (ell : ℕ) (positive : 1 ≤ ell) (tau T : ℝ≥0)
    (duration : 0 < tau) (band : InPrescribedLayerBand ell tau T) :
    ∃ view : Definition43PositiveCMoleculePrefixView N,
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers view)) :=
  certificate.finiteIncoming_exists_positiveHistoryWitness
    ((certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1.inter_of_left (Iio T))
    ell positive tau duration band

end Boltzmann.HardSphere
