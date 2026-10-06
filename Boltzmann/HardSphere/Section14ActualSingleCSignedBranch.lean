module

public import Boltzmann.Molecule.ActualCollisionBranchPartialEquiv
public import Boltzmann.Molecule.MeasurablePartialEquivRestriction
public import Boltzmann.HardSphere.AlexanderSignedRepresentativeCongruence
public import Boltzmann.Kinetic.Mass
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Signed pairing on the actual single-C contact branch

The original ordered pair is restricted by its genuine selected incoming
contact time in the open physical layer window. The actual collision
partial equivalence, followed by the unchanged terminal free transport,
preserves the ordinary full line volume between its exact source and
target. Its signed local fibers therefore have the original whole input
product as their source pairing. The target retains the inverse preimage
of the open window; it is not identified with the incoming source.

This is the signed branch used by the actual single-C paper/native row
readback in I3. Only active-source null images are needed. No statement
about the collision totalizer away from strict contact is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleCSignedBranch

open Classical MeasureTheory Boltzmann.Molecule Set
open scoped BigOperators

noncomputable section

private def lineClock {M : RawIncidence} {d : ℕ} (clock : ℝ) :
    Definition73LinePhaseConfiguration d M ≃ᵐ Definition73LinePhaseConfiguration d M :=
  MeasurableEquiv.piCongrRight fun _ => Kinetic.freeTransportMeasurableEquiv clock

private theorem lineClock_preserving {M : RawIncidence} {d : ℕ} (clock : ℝ) :
    MeasurePreserving (lineClock (M := M) (d := d) clock) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  exact volume_preserving_pi fun _ => Kinetic.measurePreserving_freeTransport clock

private def timeGate {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second : M.Line) (tau : PositiveLayerWidth) :
    Set (Definition73LinePhaseConfiguration d M) :=
  {phases | definition73ActualCollisionContactTime epsilon (phases first, phases second) ∈
    Ioo 0 (tau.1 : ℝ)}

private theorem timeGate_measurable {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second : M.Line) (tau : PositiveLayerWidth) :
    MeasurableSet (timeGate (d := d) epsilon first second tau) :=
  measurableSet_Ioo.preimage ((measurable_definition73ActualCollisionContactTime epsilon).comp
    ((measurable_pi_apply first).prodMk (measurable_pi_apply second)))

/-- The genuine C branch on every original line, restricted by the actual
selected incoming time and followed by the physical terminal free shear. -/
def actualSingleCWindowBranch {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (first second : M.Line) (different : first ≠ second)
    (tau : PositiveLayerWidth) :
    PartialEquiv (Definition73LinePhaseConfiguration d M)
      (Definition73LinePhaseConfiguration d M) :=
  ((definition73ActualCollisionBranch (d := d) positive first second different).restr
    (timeGate epsilon first second tau)).transEquiv (lineClock (tau.1 : ℝ)).toEquiv

private theorem branch_data {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (first second : M.Line) (different : first ≠ second)
    (tau : PositiveLayerWidth) :
    let branch := actualSingleCWindowBranch (d := d) positive first second different tau
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  let originalBranch := definition73ActualCollisionBranch (d := d) positive first second different
  have original : Measurable originalBranch ∧ Measurable originalBranch.symm ∧
      MeasurableSet originalBranch.source ∧ MeasurableSet originalBranch.target :=
    ⟨measurable_definition73ActualCollisionBranch (d := d) positive first second different,
    measurable_definition73ActualCollisionBranch_symm (d := d) positive first second different,
    measurableSet_definition73ActualCollisionBranch_source (d := d) positive first second different,
    measurableSet_definition73ActualCollisionBranch_target (d := d) positive first second different⟩
  have window := measurableData_restr _ original (timeGate epsilon first second tau)
    (timeGate_measurable epsilon first second tau)
  exact ⟨(lineClock (tau.1 : ℝ)).measurable.comp window.1,
    window.2.1.comp (lineClock (tau.1 : ℝ)).symm.measurable,
    window.2.2.1, window.2.2.2.preimage (lineClock (tau.1 : ℝ)).symm.measurable⟩

/-- The same incoming contact domain and the strict selected-time window,
with no additional dynamics or target-identity assumption. -/
theorem actualSingleCWindowBranch_source {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (first second : M.Line) (different : first ≠ second)
    (tau : PositiveLayerWidth) :
    (actualSingleCWindowBranch (d := d) positive first second different tau).source =
      definition73ActualTwoLineCollisionDomain epsilon first second ∩
        {phases | definition73ActualCollisionContactTime epsilon (phases first, phases second) ∈
          Ioo 0 (tau.1 : ℝ)} := rfl

private theorem branch_preserving_both {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (first second : M.Line) (different : first ≠ second) (tau : PositiveLayerWidth) :
    let branch := actualSingleCWindowBranch (d := d) positive first second different tau
    MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) ∧
      MeasurePreserving branch.symm (volume.restrict branch.target) (volume.restrict branch.source) := by
  let original := definition73ActualCollisionBranch (d := d) positive first second different
  let window := original.restr (timeGate epsilon first second tau)
  let clock := lineClock (M := M) (d := d) (tau.1 : ℝ)
  have originalData : Measurable original ∧ Measurable original.symm ∧
      MeasurableSet original.source ∧ MeasurableSet original.target :=
    ⟨measurable_definition73ActualCollisionBranch (d := d) positive first second different,
    measurable_definition73ActualCollisionBranch_symm (d := d) positive first second different,
    measurableSet_definition73ActualCollisionBranch_source (d := d) positive first second different,
    measurableSet_definition73ActualCollisionBranch_target (d := d) positive first second different⟩
  have windowData := measurableData_restr original originalData (timeGate epsilon first second tau)
    (timeGate_measurable epsilon first second tau)
  have windowMP := measurePreserving_restr_both original originalData
    (measurePreserving_definition73ActualCollisionBranch_restrict hd positive first second different)
    (timeGate epsilon first second tau) (timeGate_measurable epsilon first second tau)
  have reverseClock := ((lineClock_preserving (M := M) (d := d) (tau.1 : ℝ)).symm clock).restrict_preimage
    windowData.2.2.2
  have forwardClock := reverseClock.symm clock.symm
  exact ⟨forwardClock.comp windowMP.1, windowMP.2.comp reverseClock⟩

/-- Ordinary restricted full-line volume is preserved between the actual
incoming window and its exact outgoing target after the physical shear. -/
theorem measurePreserving_actualSingleCWindowBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (first second : M.Line) (different : first ≠ second) (tau : PositiveLayerWidth) :
    let branch := actualSingleCWindowBranch (d := d) positive first second different tau
    MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) :=
  (branch_preserving_both hd positive first second different tau).1

/-- A discarded null set contained in the active source has null image
under this same genuine collision and terminal shear. -/
theorem volume_actualSingleCWindowBranch_image_null
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (first second : M.Line) (different : first ≠ second) (tau : PositiveLayerWidth)
    (bad : Set (Definition73LinePhaseConfiguration d M)) (null : volume bad = 0)
    (active : bad ⊆ (actualSingleCWindowBranch positive first second different tau).source) :
    volume (actualSingleCWindowBranch positive first second different tau '' bad) = 0 := by
  let branch := actualSingleCWindowBranch (d := d) positive first second different tau
  have inverse := (branch_preserving_both hd positive first second different tau).2
  have restrictedNull : (volume.restrict branch.source) bad = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq null) bot_le
  have preimageNull := inverse.preimage_null restrictedNull
  have imageInPreimage : branch '' bad ⊆ branch.symm ⁻¹' bad := by
    rintro _ ⟨initial, member, rfl⟩
    change branch.symm (branch initial) ∈ bad
    rw [branch.left_inv (active member)]
    exact member
  have imageInTarget : branch '' bad ⊆ branch.target := by
    rintro _ ⟨initial, member, rfl⟩
    exact branch.map_source (active member)
  have restrictedImageNull := measure_mono_null imageInPreimage preimageNull
  rw [Measure.restrict_eq_self volume imageInTarget] at restrictedImageNull
  exact restrictedImageNull

private theorem local_fiber_read {X : Type*} (branch : PartialEquiv X X)
    (f : X → ℝ) :
    localPhaseFiberSumReal branch branch.source f =
      branch.target.indicator (fun output => f (branch.symm output)) := by
  funext output
  by_cases member : output ∈ branch.target
  · rw [indicator_of_mem member]
    calc
      localPhaseFiberSumReal branch branch.source f output =
          localPhaseFiberSumReal branch branch.source f (branch (branch.symm output)) :=
        congrArg (localPhaseFiberSumReal branch branch.source f) (branch.right_inv member).symm
      _ = f (branch.symm output) :=
        localPhaseFiberSumReal_apply_of_injOn branch.injOn f (branch.map_target member)
  · rw [indicator_of_notMem member]
    apply localPhaseFiberSumReal_eq_zero_of_notMem_image
    rw [branch.image_source_eq_target]
    exact member

private theorem signed_pairing {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (branch : PartialEquiv X X)
    (data : Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target)
    (forward : MeasurePreserving branch (mu.restrict branch.source) (mu.restrict branch.target))
    (inverse : MeasurePreserving branch.symm (mu.restrict branch.target) (mu.restrict branch.source))
    (f : X → ℝ) (fMeasurable : Measurable f) (fIntegrable : Integrable f mu) :
    Integrable (localPhaseFiberSumReal branch branch.source f) mu ∧
      ∀ test : Set X, MeasurableSet test →
        (∫ output in test, localPhaseFiberSumReal branch branch.source f output ∂mu) =
          ∫ initial in branch.source, (branch ⁻¹' test).indicator f initial ∂mu := by
  let density := localPhaseFiberSumReal branch branch.source f
  have read : density = branch.target.indicator (fun output => f (branch.symm output)) :=
    local_fiber_read branch f
  have densityMeasurable : Measurable density := by
    rw [read]
    exact (fMeasurable.comp data.2.1).indicator data.2.2.2
  have densityL1 : Integrable density mu := by
    have retained : IntegrableOn (fun output => f (branch.symm output)) branch.target mu :=
      inverse.integrable_comp_of_integrable fIntegrable.restrict
    have retainedGlobal := retained.integrable_indicator data.2.2.2
    simpa only [Function.comp_def, ← read] using retainedGlobal
  refine ⟨densityL1, ?_⟩
  intro test testMeasurable
  have supported : ∀ output, output ∉ branch.target → test.indicator density output = 0 := by
    intro output outside
    have zero : density output = 0 := by rw [read, indicator_of_notMem outside]
    by_cases inside : output ∈ test
    · rw [indicator_of_mem inside, zero]
    · exact indicator_of_notMem inside _
  have pushed : (∫ output in branch.target, test.indicator density output ∂mu) =
      ∫ initial in branch.source, test.indicator density (branch initial) ∂mu := by
    rw [← forward.map_eq]
    exact integral_map forward.measurable.aemeasurable
      (densityMeasurable.indicator testMeasurable).aestronglyMeasurable
  calc
    (∫ output in test, density output ∂mu) = ∫ output, test.indicator density output ∂mu :=
      (integral_indicator testMeasurable).symm
    _ = ∫ output in branch.target, test.indicator density output ∂mu :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero supported).symm
    _ = ∫ initial in branch.source, test.indicator density (branch initial) ∂mu := pushed
    _ = ∫ initial in branch.source, (branch ⁻¹' test).indicator f initial ∂mu := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem data.2.2.1] with initial member
      have evaluated : density (branch initial) = f initial :=
        localPhaseFiberSumReal_apply_of_injOn branch.injOn f member
      by_cases inside : branch initial ∈ test
      · rw [indicator_of_mem inside, evaluated,
          indicator_of_mem (show initial ∈ branch ⁻¹' test from inside)]
      · rw [indicator_of_notMem inside,
          indicator_of_notMem (show initial ∉ branch ⁻¹' test from inside)]

/-- The whole original signed product has an integrable actual branch
fiber sum and exactly its source pairing against every measurable output
set. The early recursive input's usual measurable/L1 qualifications suffice. -/
theorem actualSingleCWindowBranch_signedPairing
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (first second : M.Line) (different : first ≠ second) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    let branch := actualSingleCWindowBranch (d := d) positive first second different tau
    let input := fun phases : Definition73LinePhaseConfiguration d M => ∏ line : M.Line, g (phases line)
    Integrable (localPhaseFiberSumReal branch branch.source input) volume ∧
      ∀ test : Set (Definition73LinePhaseConfiguration d M), MeasurableSet test →
        (∫ output in test, localPhaseFiberSumReal branch branch.source input output ∂volume) =
          ∫ initial in branch.source, (branch ⁻¹' test).indicator input initial ∂volume := by
  let branch := actualSingleCWindowBranch (d := d) positive first second different tau
  let input := fun phases : Definition73LinePhaseConfiguration d M => ∏ line : M.Line, g (phases line)
  have inputMeasurable : Measurable input := by
    apply Finset.measurable_prod
    intro line _
    exact gMeasurable.comp (measurable_pi_apply line)
  have inputL1 : Integrable input volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod_dep (fun _ => gIntegrable)
  have preserving := branch_preserving_both hd positive first second different tau
  exact signed_pairing volume branch (branch_data positive first second different tau)
    preserving.1 preserving.2 input inputMeasurable inputL1

end
end Boltzmann.HardSphere.Section14ActualSingleCSignedBranch
