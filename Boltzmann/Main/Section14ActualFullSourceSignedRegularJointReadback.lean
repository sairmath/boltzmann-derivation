module

public import Boltzmann.Main.Section14ActualFixedTopSignedReadback
public import Boltzmann.Main.Section14ActualLeadingFullSourceBridge

/-!
# Signed regular readback on the original full-F joint source

The actual paper row's fixed-top pairing is pulled back along the genuine
joint source map. The root-boundary backward law then restores the original
complete regular joint measure, for every original schedule and branch
presentation family. The original strict-domain input, physical root at
ell*tau, overlap sign and single outside epsilon factor are retained.

Consumer: subtract this signed regular pairing from the actual masked-joint
readback on the same original source, retaining the explicit residual in
(3.16) and (5.85). Each original permutation slot is read separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceSignedRegularJointReadback

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualFixedTopSignedReadback Section14ActualLeadingFullSourceBridge
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ProbabilityTheory

noncomputable section

private def originalJointTest {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) :
    Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence → ℝ :=
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  let root := M.1.section14RootLine uniqueRoot
  {state | Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
    (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).1) ∈ s}.indicator
    (M.1.data.section14InputQ tau g)

private theorem originalJointTest_read
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    actualFNativeRootJointTest (actualFNativePaperGeometry parameters ell) M supported hasAtom tau g s
        (fixedTopReader (M := (actualLeadingFullSourceBoundary M supported hasAtom).data.incidence) state, state) =
      originalJointTest M tau g s state := by
  let r := (actualFNativePaperGeometry parameters ell).rooted M supported hasAtom
  let B := actualLeadingFullSourceBoundary M supported hasAtom
  let root := M.1.section14RootLine
    ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1)
  change (if Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).1) ∈ s
    then B.data.section14InputQ tau g state else 0) =
    (if Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).1) ∈ s
    then M.1.data.section14InputQ tau g state else 0)
  by_cases member : Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).1) ∈ s
  · simp only [ite_eq_left member]
    exact M.1.section14RootBoundary_inputQ r.uniqueRoot r.connected hasAtom tau g state
  · simp only [ite_eq_right member]

private theorem signed_test_of_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) (nu : Measure Y) (reader : X → Y) (measurableReader : Measurable reader)
    (mapLaw : mu.map reader = nu) (test : Y → ℝ) (testL1 : Integrable test nu)
    (originalTest : X → ℝ) (testRead : ∀ state, test (reader state) = originalTest state) :
    Integrable originalTest mu ∧ (∫ value, test value ∂nu) = ∫ state, originalTest state ∂mu := by
  have mappedL1 : Integrable test (mu.map reader) := by
    rw [mapLaw]
    exact testL1
  refine ⟨(mappedL1.comp_measurable measurableReader).congr (ae_of_all mu testRead), ?_⟩
  rw [← mapLaw, integral_map measurableReader.aemeasurable mappedL1.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all mu testRead)

/-- The actual regular paper row reads back to the SAME original whole
regular joint measure, with its whole strict-domain input and physical
root. The original test is L1 from the genuine measurable L1 density;
neither a target L1 statement nor a physical matching law is supplied. -/
theorem actualFNativePaperRow_originalJoint_readback
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g)
    (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
    let root := M.1.section14RootLine uniqueRoot
    let J : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence → ℝ :=
      {state | Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
        (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).1) ∈ s}.indicator
        (M.1.data.section14InputQ tau g)
    Integrable J (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) ∧
      (∫ phase in s, actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
          M epsilon tau g phase ∂volume) =
        overlapAtomSign M.1.data * associatedIntegralEpsilonFactor d M.1.data epsilon *
          ∫ state, J state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon := by
  change Integrable (originalJointTest M tau g s)
      (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) ∧
    (∫ phase in s, actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
        M epsilon tau g phase ∂volume) =
      overlapAtomSign M.1.data * associatedIntegralEpsilonFactor d M.1.data epsilon *
        ∫ state, originalJointTest M tau g s state
          ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let geometry := actualFNativePaperGeometry parameters ell
  let r := geometry.rooted M supported hasAtom
  let B := actualLeadingFullSourceBoundary M supported hasAtom
  let boundarySchedule := B.wellFormed.parentAcyclic.definition73AtomLinearization
  let family : B.data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => M.1.section14RootBoundaryPresentationEquiv
      r.uniqueRoot r.connected hasAtom atom (presentations atom)
  let K := section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nu := (volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K
  let reader : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence →
      FixedTopPhase d B.data.incidence × Definition73AllEdgeRealAssociatedVariables d B.data.incidence :=
    fun state => (fixedTopReader state, state)
  let test := actualFNativeRootJointTest geometry M supported hasAtom tau g s
  have measurableReader : Measurable reader := measurable_fixedTopReader.prodMk measurable_id
  have mapLaw : mu.map reader = nu := by
    have joint := section14TopFixedKernel_joint_source (d := d) M.1 r.uniqueRoot r.connected hasAtom
      hd positive boundarySchedule family
    have original := actualLeadingFullSourceBoundary_jointMeasure (d := d)
      M supported hasAtom schedule boundarySchedule presentations hd positive
    change (boundarySchedule.definition73ScheduledRegularJointMeasure (d := d) family epsilon).map
      reader = nu at joint
    rw [original] at joint
    exact joint
  have pairing := actualFNativePaperRow_signedRootPairing geometry M supported hasAtom hd positive
    tau g gMeasurable gIntegrable s hs
  have readback := signed_test_of_map mu nu reader measurableReader mapLaw test pairing.1
    (originalJointTest M tau g s) (originalJointTest_read M supported hasAtom tau g s)
  have factorRead : (-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d B.data.incidence epsilon =
      overlapAtomSign M.1.data * associatedIntegralEpsilonFactor d M.1.data epsilon := by
    have epsilonRead : definition73AssociatedEpsilonFactor d B.data.incidence epsilon =
        associatedIntegralEpsilonFactor d M.1.data epsilon :=
      M.1.section14RootBoundary_epsilonFactor r.uniqueRoot r.connected hasAtom d epsilon
    rw [epsilonRead]
    rfl
  refine ⟨readback.1, ?_⟩
  calc
    _ = ((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
        definition73AssociatedEpsilonFactor d B.data.incidence epsilon) *
        ∫ value, test value ∂nu := pairing.2
    _ = _ := by rw [factorRead, readback.2]

end

end Boltzmann.Main.Section14ActualFullSourceSignedRegularJointReadback
