module

public import Boltzmann.Main.Section14ActualCompletePointwiseNativeRecursion
public import Boltzmann.Main.Section14ActualFullSourceLeadingResidualContactCover
public import Boltzmann.Molecule.Definition73ScheduledWholeDomainTieNullity

/-!
# The same complete native recursion with a pointwise covered source residual

The actual model and current layer determine the earlier T parameters. On
the true rho-zero and particle-cap branch, the published original contact
cover and whole-domain clock-tie nullity supply two null source sets. Their
measurable outer hull is corrected to the original signed regular input.
This changes neither the original joint density almost everywhere nor its
whole input Q, and cannot increase the signed regular residual. Every state
with a remaining leading residual has an original qualified new contact and
injective original atom times.

The corrected density is integrated directly against the same constructed
single-root kernel. Its row is measurable. The true joint law, kernel Fubini
and physical root chart give whole-phase AE equality with the old measurable
row; public old-row L1 then supplies its L1. Each leading class keeps every
original permutation and its q! once. Other classes use the existing class
source. The whole free term and finite complete class sum define the new
pointwise recursion from literal f0.toReal, and agree with the same actual
approximation on the physical grid. There is no output mk, fixed-fiber AE
restriction, every-root numerical bound, or Bol-rate conclusion.

Consumer: the own-root insertion/error estimates for this same complete G.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section5ActualAE.Topological Section5ActualMeasurableLayerApproximation
open Section14ActualCompletePointwiseNativeStep Section14ActualCompletePointwiseNativeRecursion
open Section14ActualFullSourceLeadingResidualContactCover Section14ActualLeadingFullSourceBridge
open Section14ActualMixedMaskedJointReadback
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped BigOperators NNReal ENNReal ProbabilityTheory

noncomputable section

variable (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
  (M : Definition57ExactF ⟨p.Lambda current.1, p.Gamma⟩ current.1 1)
  (two : 2 ≤ p.Lambda current.1)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition57ExactFRemark513NormalizedRepresentative ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 M).1)

private def sourceLeading : Prop :=
  M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0 ∧
    M.1.data.incidence.lineCount < p.Lambda current.1

/-- The literal original new-contact event: two original edges with
different line owners, the original absolute clock, all old clocks avoided,
and the genuine qualified contact of the original whole raw state. -/
def actualCompletePointwiseCoveredNativeContact {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : Prop :=
  ∃ edges : Fin 2 → M.1.data.incidence.Edge,
    M.1.data.incidence.lineOfEdge (edges 0) ≠ M.1.data.incidence.lineOfEdge (edges 1) ∧
      ∃ query : ℝ≥0, (∀ atom, (query : ℝ) ≠ state.2 atom) ∧
        ActualContactORegularExtensionMajorant.qualifiedContactAt M.1.data edges p.epsilon p.tau state query

private def coverFailure {d : ℕ} (hd : 2 ≤ d) :
    Set (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers p.tau ∧
    |actualMixedOrbitMask M two supported permutation hd p.epsilon_positive p.tau state -
      overlapAtomSign M.1.data| ≠ 0 ∧
    ¬ actualCompletePointwiseCoveredNativeContact p current M state}

private def tieFailure {d : ℕ} :
    Set (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers p.tau ∧
    ¬ Function.Injective state.2}

private theorem sourceBad_null {d : ℕ} (hd : 2 ≤ d)
    (hasAtom : Nonempty M.1.data.incidence.Atom) (leading : sourceLeading p current M)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations p.epsilon
      (coverFailure p current M two supported permutation hd ∪ tieFailure p current M) = 0 := by
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations p.epsilon
  have agreement : Definition57320ExactTParameterAgreement
      ⟨p.Lambda current.1, p.Gamma⟩ current.1 (p.tParameters current) := ⟨rfl, rfl, rfl⟩
  have cap : M.1.data.incidence.lineCount < (p.tParameters current).clusterCap := leading.2
  have cover := ae_imp_of_ae_restrict
    (ae_actualFullSourceLeading_residual_qualifiedContact M two supported permutation agreement
      hasAtom leading.1 cap hd p.epsilon_positive p.tau schedule presentations)
  have coverNull : mu (coverFailure p current M two supported permutation hd) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [cover] with state read
    rintro ⟨domain, mismatch, absent⟩
    exact absent (read domain mismatch)
  have tieNull : mu (tieFailure p current M) = 0 :=
    schedule.definition73ScheduledRegularJointMeasure_wholeDomain_tie_null
      M.1.wellFormed.linePathWellFormed presentations
      (lt_of_lt_of_le (by decide : 0 < 2) hd) p.epsilon_positive M.1.data.layers p.tau
  apply le_antisymm
  · calc
      mu (coverFailure p current M two supported permutation hd ∪ tieFailure p current M) ≤
          mu (coverFailure p current M two supported permutation hd) + mu (tieFailure p current M) :=
        measure_union_le _ _
      _ = 0 := by rw [coverNull, tieNull, zero_add]
  · exact bot_le

private def correctOnNull {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (bad : Set X) (regular old : X → ℝ) : X → ℝ :=
  fun state => if state ∈ toMeasurable mu bad then regular state else old state

private theorem correctOnNull_spec {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (bad : Set X) (badNull : mu bad = 0)
    (regular old : X → ℝ) (regularMeasurable : Measurable regular)
    (oldMeasurable : Measurable old) (oldIntegrable : Integrable old mu) :
    Measurable (correctOnNull mu bad regular old) ∧
      Integrable (correctOnNull mu bad regular old) mu ∧
      correctOnNull mu bad regular old =ᵐ[mu] old := by
  have hullNull : mu (toMeasurable mu bad) = 0 := by rw [measure_toMeasurable, badNull]
  have outside := measure_eq_zero_iff_ae_notMem.mp hullNull
  have same : correctOnNull mu bad regular old =ᵐ[mu] old := by
    filter_upwards [outside] with state absent
    exact ite_eq_right absent
  exact ⟨Measurable.ite (measurableSet_toMeasurable mu bad) regularMeasurable oldMeasurable,
    oldIntegrable.congr same.symm, same⟩

/-- Correct only the source-null coverage/tie hull of the actual leading
branch. The input, original sign and physical model remain unchanged. -/
def actualCompletePointwiseCoveredNativeDensity {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence → ℝ :=
  if sourceLeading p current M then
    correctOnNull (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations p.epsilon)
      (coverFailure p current M two supported permutation hd ∪ tieFailure p current M)
      (fun state => overlapAtomSign M.1.data * M.1.data.section14InputQ p.tau g state)
      (actualCompletePointwiseNativeDensity M two supported permutation hd p.epsilon_positive p.tau
        schedule presentations g)
  else actualCompletePointwiseNativeDensity M two supported permutation hd p.epsilon_positive p.tau
    schedule presentations g

/-- The same source density is measurable, L1 and AE the original whole
signed input. Its regular residual cannot grow. Every remaining leading
residual is pointwise covered, with injective original clocks. -/
theorem actualCompletePointwiseCoveredNativeDensity_spec {d : ℕ} (hd : 2 ≤ d)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations p.epsilon
    let Q := M.1.data.section14InputQ p.tau g
    let J := fun state => actualMixedOrbitMask M two supported permutation hd p.epsilon_positive p.tau state * Q state
    let F := actualCompletePointwiseCoveredNativeDensity p current M two supported permutation hd schedule presentations g
    Measurable F ∧ Integrable F mu ∧ F =ᵐ[mu] J ∧
      F =ᵐ[mu] actualCompletePointwiseNativeDensity M two supported permutation hd p.epsilon_positive p.tau
        schedule presentations g ∧
      (∀ state, Q state = 0 → F state = 0) ∧
      (∀ state, |F state| ≤ |Q state|) ∧
      (∀ state, |F state - overlapAtomSign M.1.data * Q state| ≤
        |J state - overlapAtomSign M.1.data * Q state|) ∧
      ∀ state,
        M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0 →
        M.1.data.incidence.lineCount < p.Lambda current.1 →
        F state - overlapAtomSign M.1.data * Q state ≠ 0 →
          actualCompletePointwiseCoveredNativeContact p current M state ∧ Function.Injective state.2 := by
  dsimp only
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations p.epsilon
  let Q := M.1.data.section14InputQ p.tau g
  let sign := overlapAtomSign M.1.data
  let old := actualCompletePointwiseNativeDensity M two supported permutation hd p.epsilon_positive p.tau
    schedule presentations g
  let bad := coverFailure p current M two supported permutation hd ∪ tieFailure p current M
  let hull := toMeasurable mu bad
  have input := actualCompletePointwiseNativeDensity_spec M two supported permutation hd p.epsilon_positive p.tau
    schedule presentations g gMeasurable gIntegrable
  rcases input with ⟨oldMeasurable, oldIntegrable, oldAE, oldZero, oldAbs, oldResidual⟩
  by_cases leading : sourceLeading p current M
  · have corrected := correctOnNull_spec mu bad
      (sourceBad_null p current M two supported permutation hd hasAtom leading schedule presentations)
      (fun state => sign * Q state) old
      (measurable_const.mul (M.1.data.section14InputQ_measurable p.tau g gMeasurable))
      oldMeasurable oldIntegrable
    have definitionRead : actualCompletePointwiseCoveredNativeDensity p current M two supported permutation
        hd schedule presentations g = correctOnNull mu bad (fun state => sign * Q state) old := by
      unfold actualCompletePointwiseCoveredNativeDensity
      rw [ite_eq_left leading]
    rw [definitionRead]
    refine ⟨corrected.1, corrected.2.1, corrected.2.2.trans oldAE, corrected.2.2, ?_, ?_, ?_, ?_⟩
    · intro state zero
      change Q state = 0 at zero
      change (if state ∈ hull then sign * Q state else old state) = 0
      by_cases inside : state ∈ hull
      · rw [ite_eq_left inside, zero, mul_zero]
      · rw [ite_eq_right inside]
        exact oldZero state zero
    · intro state
      change |if state ∈ hull then sign * Q state else old state| ≤ |Q state|
      by_cases inside : state ∈ hull
      · rw [ite_eq_left inside, abs_mul]
        have signAbs : |sign| = 1 := by
          simp only [sign, overlapAtomSign, abs_pow, abs_neg, abs_one, one_pow]
        rw [signAbs, one_mul]
      · rw [ite_eq_right inside]
        exact oldAbs state
    · intro state
      change |(if state ∈ hull then sign * Q state else old state) - sign * Q state| ≤ _
      by_cases inside : state ∈ hull
      · rw [ite_eq_left inside, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [ite_eq_right inside]
        exact oldResidual state
    · intro state _ _ residual
      have outside : state ∉ hull := by
        intro inside
        apply residual
        change (if state ∈ hull then sign * Q state else old state) - sign * Q state = 0
        rw [ite_eq_left inside, sub_self]
      have read : correctOnNull mu bad (fun state => sign * Q state) old state = old state := ite_eq_right outside
      have nonzeroQ : Q state ≠ 0 := by
        intro zero
        apply residual
        change correctOnNull mu bad (fun state => sign * Q state) old state - sign * Q state = 0
        have oldAtZero : old state = 0 := oldZero state zero
        rw [read, oldAtZero, zero, mul_zero, sub_self]
      have domain : state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers p.tau := by
        by_contra absent
        apply nonzeroQ
        simp only [Q, MoleculeData.section14InputQ, ite_eq_right absent]
      have mismatch : |actualMixedOrbitMask M two supported permutation hd p.epsilon_positive p.tau state - sign| ≠ 0 := by
        intro zero
        have sameSign := sub_eq_zero.mp (abs_eq_zero.mp zero)
        have bound := oldResidual state
        change |old state - sign * Q state| ≤
          |actualMixedOrbitMask M two supported permutation hd p.epsilon_positive p.tau state * Q state -
            sign * Q state| at bound
        rw [sameSign, sub_self, abs_zero] at bound
        have zeroOld : old state - sign * Q state = 0 :=
          abs_eq_zero.mp (le_antisymm bound (abs_nonneg _))
        apply residual
        rw [read]
        exact zeroOld
      have outsideBad : state ∉ bad := fun member => outside (subset_toMeasurable mu bad member)
      constructor
      · by_contra absent
        exact outsideBad (Or.inl ⟨domain, mismatch, absent⟩)
      · by_contra tied
        exact outsideBad (Or.inr ⟨domain, tied⟩)
  · simp only [actualCompletePointwiseCoveredNativeDensity, ite_eq_right leading]
    refine ⟨oldMeasurable, oldIntegrable, oldAE, Filter.EventuallyEq.rfl,
      oldZero, oldAbs, oldResidual, ?_⟩
    intro state rho cap _
    exact False.elim (leading ⟨rho, cap⟩)

variable (hasAtom : Nonempty M.1.data.incidence.Atom)

private abbrev rootData := (actualFNativePaperGeometry ⟨p.Lambda current.1, p.Gamma⟩ current.1).rooted M supported hasAtom
private abbrev boundary := actualLeadingFullSourceBoundary M supported hasAtom

private def retainedRoot : FixedTopEdge (boundary p current M supported hasAtom).data.incidence := by
  let original := M.1.wellFormed.lineEndWellFormed.topEndOf
    (M.1.section14RootLine (rootData p current M supported hasAtom).uniqueRoot)
  have top : (boundary p current M supported hasAtom).data.incidence.IsTopEnd original.1 :=
    (M.1.section14RootBoundary_isEndOnSide_iff
      (rootData p current M supported hasAtom).uniqueRoot (rootData p current M supported hasAtom).connected
      hasAtom .top _).mpr original.2
  have fixed : original.1 ∈ (boundary p current M supported hasAtom).data.incidence.fixedEndEdges :=
    ((boundary p current M supported hasAtom).data.incidence.mem_fixedEndEdges _).mpr
      ((M.1.section14RootBoundary_fixed_iff
        (rootData p current M supported hasAtom).uniqueRoot (rootData p current M supported hasAtom).connected
        hasAtom _).mpr rfl)
  exact ⟨⟨original.1, top⟩, fixed⟩

private theorem retainedRoot_unique
    (edge : FixedTopEdge (boundary p current M supported hasAtom).data.incidence) :
    edge = retainedRoot p current M supported hasAtom := by
  apply Subtype.ext
  apply Subtype.ext
  exact (M.1.section14RootBoundary_fixed_iff
    (rootData p current M supported hasAtom).uniqueRoot (rootData p current M supported hasAtom).connected hasAtom _).mp
      (((boundary p current M supported hasAtom).data.incidence.mem_fixedEndEdges _).mp edge.2)

private def rootChart {d : ℕ} (phase : PhasePoint d) :
    FixedTopPhase d (boundary p current M supported hasAtom).data.incidence :=
  fun _ => Kinetic.freeTransport (-((current.1 : ℝ) * (p.tau.1 : ℝ))) phase

private theorem rootChart_preserving {d : ℕ} :
    MeasurePreserving (rootChart p current M supported hasAtom (d := d)) volume volume := by
  let B := boundary p current M supported hasAtom
  letI : Unique (FixedTopEdge B.data.incidence) :=
    { default := retainedRoot p current M supported hasAtom
      uniq := retainedRoot_unique p current M supported hasAtom }
  letI : Fintype (FixedTopEdge B.data.incidence) := Subtype.fintype _
  have preserving := (volume_preserving_funUnique (FixedTopEdge B.data.incidence) (PhasePoint d)).symm
    (MeasurableEquiv.funUnique (FixedTopEdge B.data.incidence) (PhasePoint d))
  have same : (Unique.fintype : Fintype (FixedTopEdge B.data.incidence)) =
      Subtype.fintype _ := Subsingleton.elim _ _
  rw [same] at preserving
  exact preserving.comp
    (Kinetic.measurePreserving_freeTransport (-((current.1 : ℝ) * (p.tau.1 : ℝ))))

private def conditionalKernel {d : ℕ} :
    Kernel (FixedTopPhase d (boundary p current M supported hasAtom).data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  section14TopFixedKernel M.1 (rootData p current M supported hasAtom).uniqueRoot
    (rootData p current M supported hasAtom).connected hasAtom d p.epsilon

private theorem conditionalKernel_jointLaw {d : ℕ} (hd : 0 < d)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations p.epsilon).map
      (fun state => (fixedTopReader
        (M := (boundary p current M supported hasAtom).data.incidence) state, state)) =
      (volume : Measure (FixedTopPhase d (boundary p current M supported hasAtom).data.incidence)) ⊗ₘ
        conditionalKernel p current M supported hasAtom := by
  let r := rootData p current M supported hasAtom
  let B := boundary p current M supported hasAtom
  let boundarySchedule := B.wellFormed.parentAcyclic.definition73AtomLinearization
  let family : B.data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => M.1.section14RootBoundaryPresentationEquiv r.uniqueRoot r.connected hasAtom atom
      (presentations atom)
  have joint := section14TopFixedKernel_joint_source M.1 r.uniqueRoot r.connected hasAtom
    hd p.epsilon_positive boundarySchedule family
  have original := actualLeadingFullSourceBoundary_jointMeasure (d := d)
    M supported hasAtom schedule boundarySchedule presentations hd p.epsilon_positive
  change (boundarySchedule.definition73ScheduledRegularJointMeasure (d := d) family p.epsilon).map
    (fun state => (fixedTopReader state, state)) = _ at joint
  rw [original] at joint
  exact joint

/-- The corrected density's direct conditional integral against the SAME
constructed original root-boundary kernel and physical root chart. -/
def actualCompletePointwiseCoveredNativeRow {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  associatedIntegralEpsilonFactor d M.1.data p.epsilon *
    ∫ state, actualCompletePointwiseCoveredNativeDensity p current M two supported permutation
      hd schedule presentations g state
      ∂conditionalKernel p current M supported hasAtom (rootChart p current M supported hasAtom phase)

/-- Source AE is transported through the genuine joint kernel law and
kernel Fubini before the physical root chart. The result is whole-phase AE,
with measurable output and the old row's publicly proved L1. -/
theorem actualCompletePointwiseCoveredNativeRow_spec {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Measurable (actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd
      schedule presentations g) ∧
      Integrable (actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd
        schedule presentations g) volume ∧
      actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd
        schedule presentations g =ᵐ[volume]
      actualCompletePointwiseNativeRow M two supported permutation hasAtom hd p.epsilon_positive p.tau
        schedule presentations g := by
  let B := boundary p current M supported hasAtom
  let K := conditionalKernel p current M supported hasAtom (d := d)
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations p.epsilon
  let F := actualCompletePointwiseCoveredNativeDensity p current M two supported permutation hd schedule presentations g
  let old := actualCompletePointwiseNativeDensity M two supported permutation hd p.epsilon_positive p.tau
    schedule presentations g
  have corrected := actualCompletePointwiseCoveredNativeDensity_spec p current M two supported permutation
    hd hasAtom schedule presentations g gMeasurable gIntegrable
  have oldInput := actualCompletePointwiseNativeDensity_spec M two supported permutation hd p.epsilon_positive p.tau
    schedule presentations g gMeasurable gIntegrable
  have newMeasurable : Measurable F := corrected.1
  have sourceAE : F =ᵐ[mu] old := corrected.2.2.2.1
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence =>
    (fixedTopReader (M := B.data.incidence) state, state)
  have readerMeasurable : Measurable reader := measurable_fixedTopReader.prodMk measurable_id
  have equalityMeasurable : MeasurableSet
      {pair : FixedTopPhase d B.data.incidence × Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence |
        F pair.2 = old pair.2} :=
    measurableSet_eq_fun (newMeasurable.comp measurable_snd) (oldInput.1.comp measurable_snd)
  have mapped : ∀ᵐ pair ∂mu.map reader, F pair.2 = old pair.2 :=
    (ae_map_iff readerMeasurable.aemeasurable equalityMeasurable).mpr sourceAE
  have jointLaw : mu.map reader =
      (volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K :=
    conditionalKernel_jointLaw p current M supported hasAtom
      (lt_of_lt_of_le (by decide : 0 < 2) hd) schedule presentations
  rw [jointLaw] at mapped
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (FixedTopPhase d B.data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel K := isSFiniteKernel_section14TopFixedKernel M.1
    (rootData p current M supported hasAtom).uniqueRoot
    (rootData p current M supported hasAtom).connected hasAtom d p.epsilon
  have fibers := Measure.ae_ae_of_ae_compProd mapped
  have physical := (rootChart_preserving p current M supported hasAtom (d := d)).quasiMeasurePreserving.ae fibers
  have rowAE : actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd
      schedule presentations g =ᵐ[volume]
      actualCompletePointwiseNativeRow M two supported permutation hasAtom hd p.epsilon_positive p.tau
        schedule presentations g := by
    filter_upwards [physical] with phase same
    change associatedIntegralEpsilonFactor d M.1.data p.epsilon * (∫ state, F state ∂K _) =
      associatedIntegralEpsilonFactor d M.1.data p.epsilon * (∫ state, old state ∂K _)
    exact congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d M.1.data p.epsilon * value)
      (integral_congr_ae same)
  have rowMeasurable : Measurable
      (actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd schedule presentations g) :=
    measurable_const.mul
      (newMeasurable.stronglyMeasurable.integral_kernel.measurable.comp
        (rootChart_preserving p current M supported hasAtom (d := d)).measurable)
  have oldL1 := (actualCompletePointwiseNativeRow_measurable_integrable M two supported permutation hasAtom
    hd p.epsilon_positive p.tau schedule presentations g gMeasurable gIntegrable).2
  exact ⟨rowMeasurable, oldL1.congr rowAE.symm, rowAE⟩

end

noncomputable section

/-- Only the actual numerical leading branch changes its source. All its
permutation slots and the original class q! remain; other classes are the
already constructed complete measurable class source. -/
def actualCompletePointwiseCoveredNativeClass
    {d : ℕ} (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d) (g : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      if sourceLeading p current (Quotient.out cls) then
        let M := Quotient.out cls
        let P := definition57ExactFRemark513NormalizedRepresentative ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 M
        fun phase => (∑ permutation : NonrootLinePermutation P.1,
          actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd
            M.1.wellFormed.parentAcyclic.definition73AtomLinearization
            M.1.wellFormed.definition73AtomBranchPresentationFamily g phase) /
              ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
      else actualCompletePointwiseNativeClass cls two hd p.epsilon_positive p.tau g
    else actualCompletePointwiseNativeClass cls two hd p.epsilon_positive p.tau g
  else actualCompletePointwiseNativeClass cls two hd p.epsilon_positive p.tau g

/-- The corrected class is Meas/L1 and whole-volume AE its same original
complete measurable class. Finite simultaneous row AE preserves each slot. -/
theorem actualCompletePointwiseCoveredNativeClass_spec
    {d : ℕ} (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Measurable (actualCompletePointwiseCoveredNativeClass p current cls two hd g) ∧
      Integrable (actualCompletePointwiseCoveredNativeClass p current cls two hd g) volume ∧
      actualCompletePointwiseCoveredNativeClass p current cls two hd g =ᵐ[volume]
        actualCompletePointwiseNativeClass cls two hd p.epsilon_positive p.tau g := by
  have old := actualCompletePointwiseNativeClass_spec cls two hd p.epsilon_positive p.tau
    f0 finite g gMeasurable gIntegrable
  by_cases supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · by_cases leading : sourceLeading p current (Quotient.out cls)
      · let M := Quotient.out cls
        let P := definition57ExactFRemark513NormalizedRepresentative ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 M
        have qualification := fun permutation : NonrootLinePermutation P.1 =>
          actualCompletePointwiseCoveredNativeRow_spec p current M two supported permutation hasAtom hd
            M.1.wellFormed.parentAcyclic.definition73AtomLinearization
            M.1.wellFormed.definition73AtomBranchPresentationFamily g gMeasurable gIntegrable
        have each := ae_all_iff.mpr (fun permutation : NonrootLinePermutation P.1 => (qualification permutation).2.2)
        have classAE : actualCompletePointwiseCoveredNativeClass p current cls two hd g =ᵐ[volume]
            actualCompletePointwiseNativeClass cls two hd p.epsilon_positive p.tau g := by
          filter_upwards [each] with phase same
          unfold actualCompletePointwiseCoveredNativeClass actualCompletePointwiseNativeClass
          simp only [dite_eq_left supported, dite_eq_left hasAtom, ite_eq_left leading]
          apply congrArg (fun value : ℝ => value / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ))
          exact Finset.sum_congr rfl (fun permutation _ => same permutation)
        have measurableClass : Measurable (actualCompletePointwiseCoveredNativeClass p current cls two hd g) := by
          unfold actualCompletePointwiseCoveredNativeClass
          simp only [dite_eq_left supported, dite_eq_left hasAtom, ite_eq_left leading]
          exact (Finset.measurable_fun_sum Finset.univ
            (fun permutation _ => (qualification permutation).1)).div_const _
        exact ⟨measurableClass, old.2.1.congr classAE.symm, classAE⟩
      · simp only [actualCompletePointwiseCoveredNativeClass, dite_eq_left supported, dite_eq_left hasAtom, ite_eq_right leading]
        exact ⟨old.1, old.2.1, Filter.EventuallyEq.rfl⟩
    · simp only [actualCompletePointwiseCoveredNativeClass, dite_eq_left supported, dite_eq_right hasAtom]
      exact ⟨old.1, old.2.1, Filter.EventuallyEq.rfl⟩
  · simp only [actualCompletePointwiseCoveredNativeClass, dite_eq_right supported]
    exact ⟨old.1, old.2.1, Filter.EventuallyEq.rfl⟩

/-- The whole free term plus every original corrected class. -/
def actualCompletePointwiseCoveredNativeStep
    {d : ℕ} (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  g (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase) +
    ∑' cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1,
      actualCompletePointwiseCoveredNativeClass p current cls two hd g phase

/-- Meas/L1 and equality to the SAME complete original native step.
The original atom-free subtotal remains a whole-volume AE identification. -/
theorem actualCompletePointwiseCoveredNativeStep_spec
    {d : ℕ} (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Measurable (actualCompletePointwiseCoveredNativeStep p current two hd g) ∧
      Integrable (actualCompletePointwiseCoveredNativeStep p current two hd g) volume ∧
      actualCompletePointwiseCoveredNativeStep p current two hd g =ᵐ[volume]
        actualNextLayerFactor ⟨p.Lambda current.1, p.Gamma⟩ current.1 two hd p.epsilon_positive p.tau g := by
  letI : Finite (Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1) := definition511F_finite
  letI : Fintype (Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1) := Fintype.ofFinite _
  have qualification := fun cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1 =>
    actualCompletePointwiseCoveredNativeClass_spec p current cls two hd f0 finite g gMeasurable gIntegrable
  have freeMeasurable : Measurable (fun phase => g (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)) :=
    gMeasurable.comp (Kinetic.measurePreserving_freeTransport (-(p.tau.val : ℝ))).measurable
  have freeIntegrable : Integrable (fun phase => g (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)) volume :=
    (Kinetic.measurePreserving_freeTransport (-(p.tau.val : ℝ))).integrable_comp_of_integrable gIntegrable
  have sumMeasurable : Measurable (fun phase =>
      ∑' cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1,
        actualCompletePointwiseCoveredNativeClass p current cls two hd g phase) := by
    simp_rw [tsum_fintype]
    exact Finset.measurable_fun_sum Finset.univ (fun cls _ => (qualification cls).1)
  have sumIntegrable : Integrable (fun phase =>
      ∑' cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1,
        actualCompletePointwiseCoveredNativeClass p current cls two hd g phase) volume := by
    simp_rw [tsum_fintype]
    exact integrable_finsetSum Finset.univ (fun cls _ => (qualification cls).2.1)
  have classes := ae_all_iff.mpr (fun cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1 =>
    (qualification cls).2.2)
  have same : actualCompletePointwiseCoveredNativeStep p current two hd g =ᵐ[volume]
      actualCompletePointwiseNativeStep ⟨p.Lambda current.1, p.Gamma⟩ current.1 two hd p.epsilon_positive p.tau g := by
    filter_upwards [classes] with phase read
    exact congrArg (fun value : ℝ => g (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase) + value)
      (tsum_congr read)
  have agreement : Definition57320ExactTParameterAgreement
      ⟨p.Lambda current.1, p.Gamma⟩ current.1 (p.tParameters current) := ⟨rfl, rfl, rfl⟩
  have original := (actualCompletePointwiseNativeStep_spec (p.tParameters current) agreement
    two hd p.epsilon_positive p.tau f0 finite g gMeasurable gIntegrable).2.2
  exact ⟨freeMeasurable.add sumMeasurable, freeIntegrable.add sumIntegrable, same.trans original⟩

section Recursion

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

private abbrev QualifiedFactor (d : ℕ) := {g : PhasePoint d → ℝ // Measurable g ∧ Integrable g volume}

private def qualifiedNext (n : ℕ) (bounded : n + 1 ≤ p.L) (previous : QualifiedFactor d) : QualifiedFactor d :=
  let current : PositiveCumulantLayerIndex p.L := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
  let qualification := actualCompletePointwiseCoveredNativeStep_spec p current
    (two (n + 1) (by omega) bounded) hd f0 finite previous.1 previous.2.1 previous.2.2
  ⟨actualCompletePointwiseCoveredNativeStep p current (two (n + 1) (by omega) bounded) hd previous.1,
    qualification.1, qualification.2.1⟩

private theorem qualifiedNext_ae (n : ℕ) (bounded : n + 1 ≤ p.L) (previous : QualifiedFactor d) :
    (qualifiedNext p hd two f0 finite n bounded previous).1 =ᵐ[volume]
      actualNextLayerFactor ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1)
        (two (n + 1) (by omega) bounded) hd p.epsilon_positive p.tau previous.1 := by
  let current : PositiveCumulantLayerIndex p.L := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
  exact (actualCompletePointwiseCoveredNativeStep_spec p current
    (two (n + 1) (by omega) bounded) hd f0 finite previous.1 previous.2.1 previous.2.2).2.2

/-- Literal f0.toReal followed by the complete corrected conditional source
at each used layer. This is a pointwise formula, with no output mk. -/
def actualCompletePointwiseCoveredNativeLayerFactors : ℕ → QualifiedFactor d
  | 0 => ⟨(fun phase => (f0 phase).toReal),
      ⟨f0.measurable_toFun.ennreal_toReal,
        (actualInitialCoherentCumulant_spec hd p.epsilon_positive f0 finite).1⟩⟩
  | n + 1 => if bounded : n + 1 ≤ p.L then
      qualifiedNext p hd two f0 finite n bounded (actualCompletePointwiseCoveredNativeLayerFactors n)
    else actualCompletePointwiseCoveredNativeLayerFactors n

/-- The actual pointwise recursion of the same covered complete factors. -/
theorem actualCompletePointwiseCoveredNativeLayerFactors_recursion :
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite 0).1 =
      (fun phase => (f0 phase).toReal) ∧
    ∀ n (bounded : n + 1 ≤ p.L),
      let current : PositiveCumulantLayerIndex p.L := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (n + 1)).1 =
        actualCompletePointwiseCoveredNativeStep p current (two (n + 1) (by omega) bounded) hd
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 := by
  constructor
  · rfl
  · intro n bounded
    dsimp only
    change (if active : n + 1 ≤ p.L then
      qualifiedNext p hd two f0 finite n active (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n)
      else actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 = _
    rw [dite_eq_left bounded]
    rfl

/-- Genuine Meas/L1 and whole-volume identity with the original actual
approximation on its physical grid. No fiberwise AE identity is asserted. -/
theorem actualCompletePointwiseCoveredNativeLayerFactors_spec (ell : ℕ) (bounded : ell ≤ p.L) :
    Measurable (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).1 ∧
      Integrable (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).1 volume ∧
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).1 =ᵐ[volume]
        actualMeasurableLayerApproximation p hd two f0 finite ((ell : ℝ≥0) * p.tau.1) := by
  refine ⟨(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).2.1,
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).2.2, ?_⟩
  have each : ∀ n, n ≤ p.L →
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 =ᵐ[volume]
        actualMeasurableLayerApproximation p hd two f0 finite ((n : ℝ≥0) * p.tau.1) := by
    intro n
    induction n with
    | zero =>
        intro _
        have atZero := (actualMeasurableLayerApproximation_spec p hd two f0 finite).1
        simp only [Nat.cast_zero, zero_mul, atZero]
        exact Filter.EventuallyEq.rfl
    | succ n previous =>
        intro nextBounded
        have same := previous ((Nat.le_succ n).trans nextBounded)
        have native := qualifiedNext_ae p hd two f0 finite n nextBounded
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n)
        have actualNative :
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (n + 1)).1 =ᵐ[volume]
              actualNextLayerFactor ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1)
                (two (n + 1) (by omega) nextBounded) hd p.epsilon_positive p.tau
                (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 := by
          change (if active : n + 1 ≤ p.L then
            qualifiedNext p hd two f0 finite n active (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n)
            else actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 =ᵐ[volume] _
          rw [dite_eq_left nextBounded]
          exact native
        have congruence := ae_actualNextLayerFactor_congr ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1)
          (two (n + 1) (by omega) nextBounded) hd p.epsilon_positive p.tau
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
          (actualMeasurableLayerApproximation p hd two f0 finite ((n : ℝ≥0) * p.tau.1)) same
        have actual := (actualMeasurableLayerApproximation_step_spec p hd two f0 finite n nextBounded).2
        exact actualNative.trans (congruence.trans actual.symm)
  exact each ell bounded

end Recursion

end
end Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
