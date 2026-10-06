module

public import Boltzmann.Main.Section14ActualPaperRowIntegrability
public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedLaw

/-!
# Signed fixed-top readback of the actual Section 14 sum

The original paper row is tested on a measurable set of physical root
phases. Its genuine singleton-root chart transports that test to native
fixed-top volume, and the proved mixed spine law supplies the unchanged
whole joint measure. Signed Fubini uses the original complete input's L1.

The last theorem consumes this readback in the actual Definition 5.11
class sum, retaining every nonroot permutation and its original factorial.
This is the signed source side of I3; identification with the physical
BODY, ordered-contact and allowed-link weight remains a separate proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFixedTopSignedReadback

open Classical MeasureTheory Set Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Boltzmann.Main.Section14ActualPaperRowIntegrability
open RetainedFixedTopDisintegration Section14ActualInputIntegrability
open MixedFixedRootCompositionTopFixed
open scoped BigOperators ProbabilityTheory

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ}
  (geometry : ActualFNativePaperGeometry parameters ell)
  (M : Definition57ExactF parameters ell 1)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (hasAtom : Nonempty M.1.data.incidence.Atom)

private abbrev root := geometry.rooted M supported hasAtom

private abbrev boundary := M.1.section14RootBoundary
  (root geometry M supported hasAtom).uniqueRoot
  (root geometry M supported hasAtom).connected hasAtom

private def schedule : (boundary geometry M supported hasAtom).data.incidence.Definition73AtomLinearization :=
  (boundary geometry M supported hasAtom).section14CanonicalLastSchedule
    (root geometry M supported hasAtom).current
    (fun parent relation => (root geometry M supported hasAtom).noParent parent
      ((M.1.section14RootBoundary_parent_iff
        (root geometry M supported hasAtom).uniqueRoot
        (root geometry M supported hasAtom).connected hasAtom
        parent (root geometry M supported hasAtom).current).mp relation))

private def retainedRoot : FixedTopEdge (boundary geometry M supported hasAtom).data.incidence := by
  let original := M.1.wellFormed.lineEndWellFormed.topEndOf
    (M.1.section14RootLine (root geometry M supported hasAtom).uniqueRoot)
  have top : (boundary geometry M supported hasAtom).data.incidence.IsTopEnd original.1 :=
    (M.1.section14RootBoundary_isEndOnSide_iff
      (root geometry M supported hasAtom).uniqueRoot
      (root geometry M supported hasAtom).connected hasAtom .top _).mpr original.2
  have fixed : original.1 ∈ (boundary geometry M supported hasAtom).data.incidence.fixedEndEdges :=
    ((boundary geometry M supported hasAtom).data.incidence.mem_fixedEndEdges _).mpr
      ((M.1.section14RootBoundary_fixed_iff
        (root geometry M supported hasAtom).uniqueRoot
        (root geometry M supported hasAtom).connected hasAtom _).mpr rfl)
  exact ⟨⟨original.1, top⟩, fixed⟩

private theorem retainedRoot_unique
    (edge : FixedTopEdge (boundary geometry M supported hasAtom).data.incidence) :
    edge = retainedRoot geometry M supported hasAtom := by
  apply Subtype.ext
  apply Subtype.ext
  exact (M.1.section14RootBoundary_fixed_iff
    (root geometry M supported hasAtom).uniqueRoot
    (root geometry M supported hasAtom).connected hasAtom _).mp
      (((boundary geometry M supported hasAtom).data.incidence.mem_fixedEndEdges _).mp edge.2)

private theorem physical_root_chart {d : ℕ} (clock : ℝ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      fun _ : FixedTopEdge (boundary geometry M supported hasAtom).data.incidence =>
        Kinetic.freeTransport (-clock) phase) volume volume ∧
    MeasurableEmbedding (fun phase : PhasePoint d =>
      fun _ : FixedTopEdge (boundary geometry M supported hasAtom).data.incidence =>
        Kinetic.freeTransport (-clock) phase) := by
  let B := boundary geometry M supported hasAtom
  letI : Unique (FixedTopEdge B.data.incidence) :=
    { default := retainedRoot geometry M supported hasAtom
      uniq := retainedRoot_unique geometry M supported hasAtom }
  letI : Fintype (FixedTopEdge B.data.incidence) := Subtype.fintype _
  let chart := (MeasurableEquiv.funUnique (FixedTopEdge B.data.incidence) (PhasePoint d)).symm
  have preserving := (volume_preserving_funUnique (FixedTopEdge B.data.incidence) (PhasePoint d)).symm
    (MeasurableEquiv.funUnique (FixedTopEdge B.data.incidence) (PhasePoint d))
  have same : (Unique.fintype : Fintype (FixedTopEdge B.data.incidence)) =
      Subtype.fintype _ := Subsingleton.elim _ _
  rw [same] at preserving
  exact ⟨preserving.comp (Kinetic.measurePreserving_freeTransport (-clock)),
    chart.measurableEmbedding.comp (Kinetic.freeTransportMeasurableEquiv (-clock)).measurableEmbedding⟩

/-- The unchanged whole input tested at the original physical root. -/
def actualFNativeRootJointTest {d : ℕ} (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (pair : FixedTopPhase d (boundary geometry M supported hasAtom).data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d (boundary geometry M supported hasAtom).data.incidence) : ℝ :=
  {pair | Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (pair.1 (retainedRoot geometry M supported hasAtom)) ∈ s}.indicator
    (fun pair => (boundary geometry M supported hasAtom).data.section14InputQ tau g pair.2) pair

/-- The actual signed root test is L1 for the original joint measure, and
its integral reads back the actual paper row on every measurable root set. -/
theorem actualFNativePaperRow_signedRootPairing {d : ℕ}
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    let r := root geometry M supported hasAtom
    let B := boundary geometry M supported hasAtom
    let K := section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon
    Integrable (actualFNativeRootJointTest geometry M supported hasAtom tau g s)
        ((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K) ∧
      (∫ phase in s, actualFNativePaperRow geometry M epsilon tau g phase ∂volume) =
        ((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
          definition73AssociatedEpsilonFactor d B.data.incidence epsilon) *
          ∫ pair, actualFNativeRootJointTest geometry M supported hasAtom tau g s pair
            ∂((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K) := by
  dsimp only
  let r := root geometry M supported hasAtom
  let B := boundary geometry M supported hasAtom
  let ordered := schedule geometry M supported hasAtom
  let K := section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon
  let clock : ℝ := (ell : ℝ) * (tau.1 : ℝ)
  let event : Set (FixedTopPhase d B.data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d B.data.incidence) :=
    {pair | Kinetic.freeTransport clock (pair.1 (retainedRoot geometry M supported hasAtom)) ∈ s}
  let input := fun pair : FixedTopPhase d B.data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d B.data.incidence =>
    B.data.section14InputQ tau g pair.2
  let read := fun state : Definition73AllEdgeRealAssociatedVariables d B.data.incidence =>
    (fixedTopReader state, state)
  have hread : Measurable read := measurable_fixedTopReader.prodMk measurable_id
  have hinput : Measurable input :=
    (B.data.section14InputQ_measurable tau g gMeasurable).comp measurable_snd
  have hevent : MeasurableSet event := hs.preimage
    ((Kinetic.measurable_freeTransport clock).comp
      ((measurable_pi_apply (retainedRoot geometry M supported hasAtom)).comp measurable_fst))
  have mappedL1 : Integrable input
      ((ordered.definition73ScheduledRegularJointMeasure B.section14CanonicalPresentations epsilon).map read) :=
    (integrable_map_measure hinput.aestronglyMeasurable hread.aemeasurable).mpr
      (integrable_section14InputQ_joint B.data ordered B.wellFormed.linePathWellFormed
        B.section14CanonicalPresentations epsilon tau g gMeasurable gIntegrable)
  have jointLaw := section14TopFixedKernel_joint_source M.1 r.uniqueRoot r.connected
    hasAtom hd positive ordered B.section14CanonicalPresentations
  have testL1 : Integrable (actualFNativeRootJointTest geometry M supported hasAtom tau g s)
      ((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K) := by
    have result := mappedL1.indicator hevent
    rw [jointLaw] at result
    exact result
  refine ⟨testL1, ?_⟩
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (FixedTopPhase d B.data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon
  let marginal := fun fixed : FixedTopPhase d B.data.incidence =>
    ∫ state, B.data.section14InputQ tau g state ∂K fixed
  have kernelLaw := section14TopFixedKernel_eq M.1 r.uniqueRoot r.connected hasAtom d positive
    ordered B.section14CanonicalPresentations
  have row : actualFNativePaperRow geometry M epsilon tau g =
      fun phase => ((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
        definition73AssociatedEpsilonFactor d B.data.incidence epsilon) *
        marginal (fun _ => Kinetic.freeTransport (-clock) phase) := by
    funext phase
    unfold actualFNativePaperRow
    rw [dite_eq_left supported, dite_eq_left hasAtom]
    dsimp only
    exact congrArg (fun kernel : ProbabilityTheory.Kernel (FixedTopPhase d B.data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d B.data.incidence) =>
      ((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
        definition73AssociatedEpsilonFactor d B.data.incidence epsilon) *
        ∫ state, B.data.section14InputQ tau g state
          ∂kernel (fun _ => Kinetic.freeTransport (-clock) phase)) kernelLaw.symm
  have fubini : (∫ pair, actualFNativeRootJointTest geometry M supported hasAtom tau g s pair
      ∂((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K)) =
      ∫ fixed : FixedTopPhase d B.data.incidence,
        (if Kinetic.freeTransport clock (fixed (retainedRoot geometry M supported hasAtom)) ∈ s
          then marginal fixed else 0) ∂volume := by
    rw [Measure.integral_compProd testL1]
    apply integral_congr_ae
    filter_upwards [] with fixed
    by_cases member : Kinetic.freeTransport clock (fixed (retainedRoot geometry M supported hasAtom)) ∈ s
    · rw [ite_eq_left member]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun state => Set.indicator_of_mem
        (show (fixed, state) ∈ event from member) _
    · rw [ite_eq_right member]
      calc
        _ = ∫ _state, (0 : ℝ) ∂K fixed := integral_congr_ae
          (Filter.Eventually.of_forall fun state => Set.indicator_of_notMem
            (show (fixed, state) ∉ event from member) _)
        _ = 0 := integral_zero _ _
  have pairing : (∫ phase in s, marginal (fun _ => Kinetic.freeTransport (-clock) phase) ∂volume) =
      ∫ pair, actualFNativeRootJointTest geometry M supported hasAtom tau g s pair
        ∂((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K) := by
    rw [fubini]
    calc
      _ = ∫ phase, (if phase ∈ s then marginal (fun _ => Kinetic.freeTransport (-clock) phase) else 0)
          ∂volume := by
        rw [← integral_indicator hs]
        rfl
      _ = _ := by
        have chart := physical_root_chart geometry M supported hasAtom (d := d) clock
        have actual := chart.1.integral_comp chart.2
          (fun fixed : FixedTopPhase d B.data.incidence =>
            if Kinetic.freeTransport clock (fixed (retainedRoot geometry M supported hasAtom)) ∈ s
              then marginal fixed else 0)
        simpa only [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero] using actual
  rw [row, integral_const_mul, pairing]

variable {geometry M supported hasAtom}

/-- The whole-joint signed value of one actual row, including the original
atom-free and unsupported branches. -/
def actualFNativePaperJointRow {d : ℕ}
    (geometry : ActualFNativePaperGeometry parameters ell)
    (M : Definition57ExactF parameters ell 1) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) : ℝ :=
  if supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty M.1.data.incidence.Atom then
      let r := root geometry M supported hasAtom
      let B := boundary geometry M supported hasAtom
      ((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
        definition73AssociatedEpsilonFactor d B.data.incidence epsilon) *
        ∫ pair, actualFNativeRootJointTest geometry M supported hasAtom tau g s pair
          ∂((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ
            section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon)
    else ∫ phase in s, g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) ∂volume
  else 0

private theorem row_setIntegral {d : ℕ}
    (geometry : ActualFNativePaperGeometry parameters ell)
    (M : Definition57ExactF parameters ell 1)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ phase in s, actualFNativePaperRow geometry M epsilon tau g phase ∂volume) =
      actualFNativePaperJointRow geometry M epsilon tau g s := by
  unfold actualFNativePaperJointRow
  split_ifs with supported hasAtom
  · exact (actualFNativePaperRow_signedRootPairing geometry M supported hasAtom hd positive
      tau g gMeasurable gIntegrable s hs).2
  · simp only [actualFNativePaperRow, dite_eq_left supported, dite_eq_right hasAtom]
  · simp only [actualFNativePaperRow, dite_eq_right supported, integral_zero]

/-- The actual complete class/orbit sum reads back to the proved whole
signed source, with the original Definition 5.11 carrier and factorial. -/
theorem actualFNativePaperStep_setIntegral_eq_signedJointSum {d : ℕ}
    (parameters : Definition57Parameters) (ell : ℕ)
    (geometry : ActualFNativePaperGeometry parameters ell)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ phase in s, actualFNativePaperStep parameters ell geometry epsilon tau g phase ∂volume) =
      ∑' cls : Definition511T parameters ell,
        let M := definition57ExactFRemark513NormalizedRepresentative
          parameters ell 1 (Quotient.out cls)
        (∑ permutation : NonrootLinePermutation M.1,
          actualFNativePaperJointRow geometry
            (definition57ExactFRelabelByNonrootPermutation parameters ell 1 M permutation)
            epsilon tau g s) /
          ((definition537Definition511FParticleCount cls - 1).factorial : ℝ) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  unfold actualFNativePaperStep
  simp_rw [tsum_fintype]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro cls _
    rw [integral_div, integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro permutation _
      exact row_setIntegral geometry _ hd positive tau g gMeasurable gIntegrable s hs
    · intro permutation _
      exact (actualFNativePaperRow_integrable geometry _ hd positive tau g
        gMeasurable gIntegrable).restrict
  · intro cls _
    apply Integrable.div_const
    apply integrable_finsetSum
    intro permutation _
    exact (actualFNativePaperRow_integrable geometry _ hd positive tau g
      gMeasurable gIntegrable).restrict

end
end Boltzmann.Main.Section14ActualFixedTopSignedReadback
