module

public import Boltzmann.Main.Section14ActualCompletePointwiseNativeStep
public import Boltzmann.Main.Section14ActualFullSourceNativeBudget
public import Boltzmann.Main.Section14ActualCompleteNativeRecursion

/-!
# The complete measurable native recursion from its actual conditional sources

Every positive-atom class retains all its original nonroot permutations and
the original factorial. Each row integrates the measurable signed whole input
against the constructed root-boundary kernel. The finite class average is
measurable and integrable. Its set integrals agree with the old actual class
scalar by the same slot and class signed-residual identities; no individual
old tensor-row L1 theorem is assumed or copied.

The complete step adds the original free transport to every supported
positive-atom class. The published whole atom-free subtotal identifies this
free term almost everywhere, and the original unsupported branches are zero.
The resulting recursion starts at the literal f0.toReal and uses this formula
pointwise, without choosing an output mk. Its whole-volume AE identity gives
the same actual measurable approximation on the physical grid. No every-root
contact cover, pointwise Bol bound or numerical error rate is asserted here.

Consumer: the same measurable complete native factors required by I3 and the
subsequent same-source root estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualCompletePointwiseNativeRecursion

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section5ActualAE.Topological Section5ActualMeasurableLayerApproximation
open Section14ActualCompletePointwiseNativeStep Section14ActualFullSourceNativeBudget
open Section14ActualFullSourceSignedResidualJointReadback
open Section14ActualFullSourceSignedClassResidualJointReadback
open Section14ActualFullSourceLeadingResidualJointMajorant Section14ActualPaperRowIntegrability
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open scoped BigOperators NNReal ENNReal

noncomputable section

private def positiveOldClass {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  if _ : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if _ : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      actualSingleClassOrbitScalar cls two hd positive tau g
    else fun _ => 0
  else fun _ => 0

/-- The actual conditional positive-atom class average, with its complete
original permutation carrier and q! once. Unsupported and atom-free classes
contribute zero here; the complete step below supplies the whole free term. -/
def actualCompletePointwiseNativeClass {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      let M := Quotient.out cls
      let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
      fun phase => (∑ permutation : NonrootLinePermutation P.1,
        actualCompletePointwiseNativeRow M two supported permutation hasAtom hd positive tau
          M.1.wellFormed.parentAcyclic.definition73AtomLinearization
          M.1.wellFormed.definition73AtomBranchPresentationFamily g phase) /
            ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
    else fun _ => 0
  else fun _ => 0

private theorem setIntegral_average {X I : Type*} [MeasurableSpace X] [Fintype I]
    (mu : Measure X) (family : I → X → ℝ) (allL1 : ∀ index, Integrable (family index) mu)
    (denominator : ℝ) (s : Set X) :
    (∫ point in s, (∑ index, family index point) / denominator ∂mu) =
      (∑ index, ∫ point in s, family index point ∂mu) / denominator := by
  rw [integral_div]
  exact congrArg (fun value : ℝ => value / denominator)
    (integral_finsetSum Finset.univ (fun index _ => (allL1 index).restrict))

private theorem average_setIntegral_readback
    {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ phase in s, actualCompletePointwiseNativeClass cls two hd positive tau g phase ∂volume) =
      ∫ phase in s, actualSingleClassOrbitScalar cls two hd positive tau g phase ∂volume := by
  let M := Quotient.out cls
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
  let schedule := M.1.wellFormed.parentAcyclic.definition73AtomLinearization
  let presentations := M.1.wellFormed.definition73AtomBranchPresentationFamily
  let denominator : ℝ := ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
  let native : NonrootLinePermutation P.1 → PhasePoint d → ℝ := fun permutation =>
    actualCompletePointwiseNativeRow M two supported permutation hasAtom hd positive tau
      schedule presentations g
  let paper : NonrootLinePermutation P.1 → PhasePoint d → ℝ := fun permutation =>
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation) epsilon tau g
  let paperAverage : PhasePoint d → ℝ := fun phase =>
    (∑ permutation, paper permutation phase) / denominator
  let joint : NonrootLinePermutation P.1 → ℝ := fun permutation =>
    ∫ state, actualFullSourceLeadingResidualRootJointTest M two supported permutation
      hd positive tau g s state
      ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  have nativeL1 : ∀ permutation, Integrable (native permutation) volume := fun permutation =>
    (actualCompletePointwiseNativeRow_measurable_integrable M two supported permutation hasAtom
      hd positive tau schedule presentations g gMeasurable gIntegrable).2
  have paperL1 : ∀ permutation, Integrable (paper permutation) volume := fun permutation =>
    actualFNativePaperRow_integrable (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau g gMeasurable gIntegrable
  have nativeIntegral : (∫ phase in s,
      actualCompletePointwiseNativeClass cls two hd positive tau g phase ∂volume) =
      (∑ permutation, ∫ phase in s, native permutation phase ∂volume) / denominator := by
    unfold actualCompletePointwiseNativeClass
    simp only [dite_eq_left supported, dite_eq_left hasAtom]
    exact setIntegral_average volume native nativeL1 denominator s
  have paperIntegral : (∫ phase in s, paperAverage phase ∂volume) =
      (∑ permutation, ∫ phase in s, paper permutation phase ∂volume) / denominator :=
    setIntegral_average volume paper paperL1 denominator s
  have each (permutation : NonrootLinePermutation P.1) :
      (∫ phase in s, native permutation phase ∂volume) -
        (∫ phase in s, paper permutation phase ∂volume) =
          associatedIntegralEpsilonFactor d M.1.data epsilon * joint permutation := by
    have read := actualCompletePointwiseNativeRow_setIntegral_readback M two supported permutation
      hasAtom hd positive tau schedule presentations g gMeasurable gIntegrable s hs
    have residual := (actualFNativePaperSlot_residualJoint_readback M two supported hasAtom
      permutation hd positive tau schedule presentations g gMeasurable gIntegrable s hs).2.1
    change (∫ phase in s, native permutation phase ∂volume) = _ at read
    rw [read]
    exact residual
  have summed : (∑ permutation : NonrootLinePermutation P.1,
      ((∫ phase in s, native permutation phase ∂volume) -
        ∫ phase in s, paper permutation phase ∂volume)) =
      associatedIntegralEpsilonFactor d M.1.data epsilon * ∑ permutation, joint permutation := by
    calc
      _ = ∑ permutation : NonrootLinePermutation P.1,
          associatedIntegralEpsilonFactor d M.1.data epsilon * joint permutation :=
        Finset.sum_congr rfl (fun permutation _ => each permutation)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have newDifference : (∫ phase in s,
      actualCompletePointwiseNativeClass cls two hd positive tau g phase ∂volume) -
        (∫ phase in s, paperAverage phase ∂volume) =
      (associatedIntegralEpsilonFactor d M.1.data epsilon / denominator) *
        ∑ permutation, joint permutation := by
    rw [nativeIntegral, paperIntegral, ← sub_div, ← Finset.sum_sub_distrib, summed]
    ring
  have oldDifference := (actualFNativePaperClass_residualJoint_readback cls two supported hasAtom
    hd positive tau f0 finite schedule presentations g gMeasurable gIntegrable s hs).1
  change (∫ phase in s, actualSingleClassOrbitScalar cls two hd positive tau g phase ∂volume) -
      (∫ phase in s, paperAverage phase ∂volume) =
    (associatedIntegralEpsilonFactor d M.1.data epsilon / denominator) *
      ∑ permutation, joint permutation at oldDifference
  linarith

/-- The actual conditional class average is measurable and L1. It agrees
with the original supported positive-atom class scalar on whole phase volume.
Only original density qualification supplies the old class L1 used here. -/
theorem actualCompletePointwiseNativeClass_spec
    {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Measurable (actualCompletePointwiseNativeClass cls two hd positive tau g) ∧
      Integrable (actualCompletePointwiseNativeClass cls two hd positive tau g) volume ∧
      actualCompletePointwiseNativeClass cls two hd positive tau g =ᵐ[volume]
        positiveOldClass cls two hd positive tau g := by
  by_cases supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · let M := Quotient.out cls
      let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
      let native : NonrootLinePermutation P.1 → PhasePoint d → ℝ := fun permutation =>
        actualCompletePointwiseNativeRow M two supported permutation hasAtom hd positive tau
          M.1.wellFormed.parentAcyclic.definition73AtomLinearization
          M.1.wellFormed.definition73AtomBranchPresentationFamily g
      have qualification : ∀ permutation, Measurable (native permutation) ∧
          Integrable (native permutation) volume := fun permutation =>
        actualCompletePointwiseNativeRow_measurable_integrable M two supported permutation hasAtom
          hd positive tau M.1.wellFormed.parentAcyclic.definition73AtomLinearization
          M.1.wellFormed.definition73AtomBranchPresentationFamily g gMeasurable gIntegrable
      have newMeasurable : Measurable (actualCompletePointwiseNativeClass cls two hd positive tau g) := by
        unfold actualCompletePointwiseNativeClass
        simp only [dite_eq_left supported, dite_eq_left hasAtom]
        exact (Finset.measurable_fun_sum Finset.univ
          (fun permutation _ => (qualification permutation).1)).div_const _
      have newIntegrable : Integrable (actualCompletePointwiseNativeClass cls two hd positive tau g) volume := by
        unfold actualCompletePointwiseNativeClass
        simp only [dite_eq_left supported, dite_eq_left hasAtom]
        exact (integrable_finsetSum Finset.univ
          (fun permutation _ => (qualification permutation).2)).div_const _
      refine ⟨newMeasurable, newIntegrable, ?_⟩
      have oldL1 := actualSingleClassOrbitScalar_integrable cls two hd positive tau f0 finite g gIntegrable
      have same := Integrable.ae_eq_of_forall_setIntegral_eq
        (actualCompletePointwiseNativeClass cls two hd positive tau g)
        (actualSingleClassOrbitScalar cls two hd positive tau g) newIntegrable oldL1
        (fun s hs _ => average_setIntegral_readback cls two supported hasAtom hd positive tau
          f0 finite g gMeasurable gIntegrable s hs)
      simpa only [positiveOldClass, dite_eq_left supported, dite_eq_left hasAtom] using same
    · simp only [actualCompletePointwiseNativeClass, positiveOldClass,
        dite_eq_left supported, dite_eq_right hasAtom]
      exact ⟨measurable_const, integrable_zero _ _ _, Filter.EventuallyEq.rfl⟩
  · simp only [actualCompletePointwiseNativeClass, positiveOldClass, dite_eq_right supported]
    exact ⟨measurable_const, integrable_zero _ _ _, Filter.EventuallyEq.rfl⟩

/-- The complete explicit measurable source: the whole atom-free term and
every original supported positive-atom class, with all its original slots. -/
def actualCompletePointwiseNativeStep
    (parameters : Definition57Parameters) (ell : ℕ) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) +
    ∑' cls : Definition511T parameters ell,
      actualCompletePointwiseNativeClass cls two hd positive tau g phase

private theorem unsupported_zero {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell)
    (unsupported : ¬ ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0))
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (phase : PhasePoint d) : actualSingleClassOrbitScalar cls two hd positive tau g phase = 0 := by
  unfold actualSingleClassOrbitScalar actualSingleRepresentativeOrbitScalar actualMarkedRepresentativeOrbitScalar
  change (if supported : (Quotient.out cls).1.data.IsFull ∧
    (Quotient.out cls).1.data.incidence.linkCount = 0 then _ else 0) = 0
  rw [dite_eq_right unsupported]

private theorem complete_source_split
    {parameters : Definition57Parameters} {ell d : ℕ}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (phase : PhasePoint d) :
    actualNextLayerFactor parameters ell two hd positive tau g phase =
      (∑' cls : Definition511T parameters ell,
        if ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
            ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom then
          actualSingleClassOrbitScalar cls two hd positive tau g phase else 0) +
        ∑' cls : Definition511T parameters ell, positiveOldClass cls two hd positive tau g phase := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  unfold actualNextLayerFactor
  rw [tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters ell)),
    tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters ell)),
    tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters ell)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro cls _
  by_cases supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · have inactive : ¬ (((Quotient.out cls).1.data.IsFull ∧
          (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
            ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom) := fun active => active.2 hasAtom
      rw [ite_eq_right inactive]
      simp only [positiveOldClass, dite_eq_left supported, dite_eq_left hasAtom, zero_add]
    · have active : ((Quotient.out cls).1.data.IsFull ∧
          (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
            ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom := ⟨supported, hasAtom⟩
      rw [ite_eq_left active]
      simp only [positiveOldClass, dite_eq_left supported, dite_eq_right hasAtom, add_zero]
  · have inactive : ¬ (((Quotient.out cls).1.data.IsFull ∧
        (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
          ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom) := fun active => supported active.1
    rw [ite_eq_right inactive]
    simp only [positiveOldClass, dite_eq_right supported, add_zero]
    exact unsupported_zero cls supported two hd positive tau g phase

/-- The new complete source is genuinely measurable and L1, and equals
the original full native class sum almost everywhere on phase volume.
The atom-free identification is the original whole subtotal AE law. -/
theorem actualCompletePointwiseNativeStep_spec
    {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Measurable (actualCompletePointwiseNativeStep parameters ell two hd positive tau g) ∧
      Integrable (actualCompletePointwiseNativeStep parameters ell two hd positive tau g) volume ∧
      actualCompletePointwiseNativeStep parameters ell two hd positive tau g =ᵐ[volume]
        actualNextLayerFactor parameters ell two hd positive tau g := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  have classes := fun cls : Definition511T parameters ell =>
    actualCompletePointwiseNativeClass_spec cls two hd positive tau f0 finite g gMeasurable gIntegrable
  have freeMeasurable : Measurable (fun phase => g (Kinetic.freeTransport (-(tau.val : ℝ)) phase)) :=
    gMeasurable.comp (Kinetic.measurePreserving_freeTransport (-(tau.val : ℝ))).measurable
  have freeIntegrable : Integrable (fun phase => g (Kinetic.freeTransport (-(tau.val : ℝ)) phase)) volume :=
    (Kinetic.measurePreserving_freeTransport (-(tau.val : ℝ))).integrable_comp_of_integrable gIntegrable
  have sumMeasurable : Measurable (fun phase => ∑' cls : Definition511T parameters ell,
      actualCompletePointwiseNativeClass cls two hd positive tau g phase) := by
    simp_rw [tsum_fintype]
    exact Finset.measurable_fun_sum Finset.univ (fun cls _ => (classes cls).1)
  have sumIntegrable : Integrable (fun phase => ∑' cls : Definition511T parameters ell,
      actualCompletePointwiseNativeClass cls two hd positive tau g phase) volume := by
    simp_rw [tsum_fintype]
    exact integrable_finsetSum Finset.univ (fun cls _ => (classes cls).2.1)
  refine ⟨freeMeasurable.add sumMeasurable, freeIntegrable.add sumIntegrable, ?_⟩
  have each := ae_all_iff.mpr (fun cls : Definition511T parameters ell => (classes cls).2.2)
  have free := ae_actualNative_atomFreeSlice_eq_free earlier agreement two hd positive tau g
  filter_upwards [each, free] with phase same freeRead
  unfold actualCompletePointwiseNativeStep
  rw [← freeRead, complete_source_split two hd positive tau g phase]
  exact congrArg (fun value : ℝ =>
    (∑' cls : Definition511T parameters ell,
      if ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
          ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom then
        actualSingleClassOrbitScalar cls two hd positive tau g phase else 0) + value)
    (tsum_congr same)

section Recursion

variable {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ parameters.L → 2 ≤ parameters.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

private abbrev QualifiedFactor (d : ℕ) :=
  {g : PhasePoint d → ℝ // Measurable g ∧ Integrable g volume}

private def qualifiedNext (n : ℕ) (bounded : n + 1 ≤ parameters.L)
    (previous : QualifiedFactor d) : QualifiedFactor d :=
  let current : PositiveCumulantLayerIndex parameters.L := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
  let agreement : Definition57320ExactTParameterAgreement
      ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1) (parameters.tParameters current) := ⟨rfl, rfl, rfl⟩
  let qualification := actualCompletePointwiseNativeStep_spec (parameters.tParameters current)
    agreement (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
    f0 finite previous.1 previous.2.1 previous.2.2
  ⟨actualCompletePointwiseNativeStep ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
      (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau previous.1,
    qualification.1, qualification.2.1⟩

private theorem qualifiedNext_ae (n : ℕ) (bounded : n + 1 ≤ parameters.L)
    (previous : QualifiedFactor d) :
    (qualifiedNext parameters hd two f0 finite n bounded previous).1 =ᵐ[volume]
      actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
        (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau previous.1 := by
  let current : PositiveCumulantLayerIndex parameters.L := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
  have agreement : Definition57320ExactTParameterAgreement
      ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1) (parameters.tParameters current) := ⟨rfl, rfl, rfl⟩
  exact (actualCompletePointwiseNativeStep_spec (parameters.tParameters current) agreement
    (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
    f0 finite previous.1 previous.2.1 previous.2.2).2.2

/-- The complete native factors, defined pointwise by their actual
conditional sources. The initial value is literal f0.toReal; values beyond
the last physical layer are held constant. No output representative is chosen. -/
def actualCompletePointwiseNativeLayerFactors : ℕ → QualifiedFactor d
  | 0 => ⟨(fun phase => (f0 phase).toReal),
      ⟨f0.measurable_toFun.ennreal_toReal,
        (actualInitialCoherentCumulant_spec hd parameters.epsilon_positive f0 finite).1⟩⟩
  | n + 1 => if bounded : n + 1 ≤ parameters.L then
      qualifiedNext parameters hd two f0 finite n bounded
        (actualCompletePointwiseNativeLayerFactors n)
    else actualCompletePointwiseNativeLayerFactors n

/-- The genuine pointwise recursion of the constructed complete factors.
Each permutation keeps its own mask and the original q! average. -/
theorem actualCompletePointwiseNativeLayerFactors_recursion :
    (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite 0).1 =
      (fun phase => (f0 phase).toReal) ∧
    ∀ n (bounded : n + 1 ≤ parameters.L),
      (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite (n + 1)).1 =
        actualCompletePointwiseNativeStep ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
          (two (n + 1) (by omega) bounded) hd parameters.epsilon_positive parameters.tau
          (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n).1 := by
  constructor
  · rfl
  · intro n bounded
    change (if active : n + 1 ≤ parameters.L then
      qualifiedNext parameters hd two f0 finite n active
        (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n)
      else actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n).1 = _
    rw [dite_eq_left bounded]
    rfl

/-- Whole-volume identity with the same actual measurable approximation
at every used physical grid point, together with genuine Meas/L1. This uses
whole-operator AE factor congruence and does not evaluate AE laws on fibers. -/
theorem actualCompletePointwiseNativeLayerFactors_spec (ell : ℕ) (bounded : ell ≤ parameters.L) :
    Measurable (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite ell).1 ∧
      Integrable (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite ell).1 volume ∧
      (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite ell).1 =ᵐ[volume]
        actualMeasurableLayerApproximation parameters hd two f0 finite
          ((ell : ℝ≥0) * parameters.tau.1) := by
  refine ⟨(actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite ell).2.1,
    (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite ell).2.2, ?_⟩
  have each : ∀ n, n ≤ parameters.L →
      (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n).1 =ᵐ[volume]
        actualMeasurableLayerApproximation parameters hd two f0 finite
          ((n : ℝ≥0) * parameters.tau.1) := by
    intro n
    induction n with
    | zero =>
        intro _
        have atZero := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).1
        simp only [Nat.cast_zero, zero_mul, atZero]
        exact Filter.EventuallyEq.rfl
    | succ n previous =>
        intro nextBounded
        have same := previous ((Nat.le_succ n).trans nextBounded)
        have native := qualifiedNext_ae parameters hd two f0 finite n nextBounded
          (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n)
        have actualNative :
            (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite (n + 1)).1 =ᵐ[volume]
              actualNextLayerFactor ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
                (two (n + 1) (by omega) nextBounded) hd parameters.epsilon_positive parameters.tau
                (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n).1 := by
          change (if active : n + 1 ≤ parameters.L then
            qualifiedNext parameters hd two f0 finite n active
              (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n)
            else actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n).1 =ᵐ[volume] _
          rw [dite_eq_left nextBounded]
          exact native
        have congruence := ae_actualNextLayerFactor_congr
          ⟨parameters.Lambda (n + 1), parameters.Gamma⟩ (n + 1)
          (two (n + 1) (by omega) nextBounded) hd parameters.epsilon_positive parameters.tau
          (actualCompletePointwiseNativeLayerFactors parameters hd two f0 finite n).1
          (actualMeasurableLayerApproximation parameters hd two f0 finite
            ((n : ℝ≥0) * parameters.tau.1)) same
        have actual := (actualMeasurableLayerApproximation_step_spec parameters hd two f0 finite
          n nextBounded).2
        exact actualNative.trans (congruence.trans actual.symm)
  exact each ell bounded

end Recursion

end
end Boltzmann.Main.Section14ActualCompletePointwiseNativeRecursion
