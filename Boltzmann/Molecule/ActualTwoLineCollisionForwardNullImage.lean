module

public import Boltzmann.Molecule.ActualCollisionForwardNullImage
public import Boltzmann.Molecule.Definition73TwoLineRegularUpdate

/-!
# Actual two-line C-contact forward-nullity in the entire line configuration

Locked source: arXiv:2408.07818v3, Remark 3.24(1), Proposition 4.5(4),
and Appendix A, equations (A.1)--(A.2), printed pages 33, 35 and 187.
The actual pair collision is lifted to the ENTIRE original particle-line
configuration. The exact existing two-line chart retains every complementary
coordinate, including an empty complement and lines without atoms.

Only the two selected velocities are reversed. Conjugation by the existing
measure-preserving chart proves that this reversal preserves the full
configuration volume. The SAME genuine two-line regular-contact kernel,
on the reversed actual output, is the Dirac mass at the reversed original
input. Its proved full-volume domination then controls arbitrary outer-null
sets directly in the joint configuration space. No slice-wise nullity is
promoted to joint nullity, and no factorization of the exceptional set or
measurable choice of contact times is assumed.

This remains one actual update, not a construction of an entire selected
prescribed flow, a finite collision-word cover, or its integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Reverse precisely the ordered active pair of velocities through the
actual two-line chart, leaving the full original complement unchanged. -/
def definition73TwoLinePhaseTimeReversal {M : RawIncidence} {d : ℕ}
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    Definition73LinePhaseConfiguration d M :=
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) first second hne
  chart.symm (definition73PhasePairTimeReversal (chart phases).1, (chart phases).2)

/-- The exact pair and complement reader of the all-line reversal. -/
theorem definition73TwoLinePhaseTimeReversal_chart {M : RawIncidence} {d : ℕ}
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73TwoLinePhaseMeasurableEquiv first second hne
        (definition73TwoLinePhaseTimeReversal first second hne phases) =
      (definition73PhasePairTimeReversal
        (definition73TwoLinePhaseMeasurableEquiv first second hne phases).1,
        (definition73TwoLinePhaseMeasurableEquiv first second hne phases).2) :=
  (definition73TwoLinePhaseMeasurableEquiv first second hne).apply_symm_apply _

/-- Reversing the same two velocities twice recovers the whole original
configuration, including every complementary line. -/
@[simp]
theorem definition73TwoLinePhaseTimeReversal_involutive {M : RawIncidence} {d : ℕ}
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73TwoLinePhaseTimeReversal first second hne
      (definition73TwoLinePhaseTimeReversal first second hne phases) = phases := by
  apply (definition73TwoLinePhaseMeasurableEquiv first second hne).injective
  rw [definition73TwoLinePhaseTimeReversal_chart,
    definition73TwoLinePhaseTimeReversal_chart,
    definition73PhasePairTimeReversal_involutive]

/-- The conjugated actual pair reversal preserves ordinary ALL-line volume.
The reference pair/complement chart, not an input law, factors here. -/
theorem measurePreserving_definition73TwoLinePhaseTimeReversal
    {M : RawIncidence} {d : ℕ} (first second : M.Line) (hne : first ≠ second) :
    MeasurePreserving (definition73TwoLinePhaseTimeReversal (d := d) first second hne) := by
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) first second hne
  let complement : Measure
      ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d) := volume
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
    infer_instance
  letI : SigmaFinite complement := by
    dsimp only [complement]
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have reference : MeasurePreserving chart
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod complement) :=
    measurePreserving_definition73TwoLinePhaseMeasurableEquiv first second hne
  have pairAndComplement :=
    (measurePreserving_definition73PhasePairTimeReversal (d := d)).prod
      (MeasurePreserving.id complement)
  have source := (reference.symm chart).comp (pairAndComplement.comp reference)
  exact source.congr
    (by unfold definition73TwoLinePhaseTimeReversal definition73PhasePairTimeReversal; fun_prop)
    (Filter.Eventually.of_forall fun phases => rfl)

/-- The selected pair is reversed in its original order, without changing
the carrier or its normalization. -/
theorem definition73TwoLinePhaseTimeReversal_pair {M : RawIncidence} {d : ℕ}
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    (definition73TwoLinePhaseTimeReversal first second hne phases first,
      definition73TwoLinePhaseTimeReversal first second hne phases second) =
        definition73PhasePairTimeReversal (phases first, phases second) := by
  have reader := congrArg Prod.fst
    (definition73TwoLinePhaseTimeReversal_chart first second hne phases)
  simpa only [definition73TwoLinePhaseMeasurableEquiv_apply] using reader

/-- At the reversal of an actual two-line C update, the SAME actual all-line
kernel returns the reversal of the entire original configuration as a Dirac
mass. The contact time is supplied as a genuine event and is reversed, not
fixed independently of the incoming state. -/
theorem definition73TwoLineRegularUpdateKernel_timeReversal_eq_dirac
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) {t : ℝ}
    (hincoming : t ∈ definition73IncomingTimes
      ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2))
    (hcontact : ‖(phases first).1 - (phases second).1 +
      t • ((phases first).2 - (phases second).2)‖ = epsilon) :
    let output := definition73SerialOutput .C epsilon (t, (phases first, phases second))
    let updated := Function.update (Function.update phases first output.1) second output.2
    definition73TwoLineRegularUpdateKernel .C epsilon first second hne
        (definition73TwoLinePhaseTimeReversal first second hne updated) =
      Measure.dirac (definition73TwoLinePhaseTimeReversal first second hne phases) := by
  let output := definition73SerialOutput .C epsilon (t, (phases first, phases second))
  let updated := Function.update (Function.update phases first output.1) second output.2
  let reversed := definition73TwoLinePhaseTimeReversal first second hne updated
  obtain ⟨reverseIncoming, reverseContact, reverseOutput⟩ :=
    definition73SerialOutput_collision_timeReversal he (phases first, phases second)
      hincoming hcontact
  have pairReader : (reversed first, reversed second) =
      definition73PhasePairTimeReversal output := by
    change (definition73TwoLinePhaseTimeReversal first second hne updated first,
      definition73TwoLinePhaseTimeReversal first second hne updated second) = _
    rw [definition73TwoLinePhaseTimeReversal_pair]
    congr 1
    dsimp only [updated]
    simp [hne]
  have updateReader : Function.update
      (Function.update reversed first
        (definition73PhasePairTimeReversal (phases first, phases second)).1)
      second (definition73PhasePairTimeReversal (phases first, phases second)).2 =
        definition73TwoLinePhaseTimeReversal first second hne phases := by
    apply (definition73TwoLinePhaseMeasurableEquiv first second hne).injective
    rw [definition73TwoLinePhaseMeasurableEquiv_update,
      definition73TwoLinePhaseTimeReversal_chart first second hne phases]
    apply Prod.ext
    · exact congrArg definition73PhasePairTimeReversal
        (congrArg Prod.fst
          (definition73TwoLinePhaseMeasurableEquiv_apply first second hne phases)).symm
    · change (definition73TwoLinePhaseMeasurableEquiv first second hne
        (definition73TwoLinePhaseTimeReversal first second hne updated)).2 = _
      rw [definition73TwoLinePhaseTimeReversal_chart]
      change (definition73TwoLinePhaseMeasurableEquiv first second hne
        (Function.update (Function.update phases first output.1) second output.2)).2 = _
      rw [definition73TwoLinePhaseMeasurableEquiv_update]
  change definition73TwoLineRegularUpdateKernel .C epsilon first second hne reversed = _
  rw [definition73TwoLineRegularUpdateKernel_apply, pairReader,
    definition73PhaseTimeRegularContactKernel_eq_dirac .C _ reverseIncoming reverseContact,
    Measure.map_dirac' (by fun_prop), reverseOutput]
  exact congrArg Measure.dirac updateReader

/-- The full joint outer-null input set has an outer-null relational image
under all actual strict C-contacts of these two original distinct lines.
Every complementary coordinate is retained literally. -/
theorem volume_definition73ActualTwoLineCollision_forwardImage_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (first second : M.Line) (hne : first ≠ second)
    (exceptional : Set (Definition73LinePhaseConfiguration d M))
    (hexceptional : volume exceptional = 0) :
    volume {updated : Definition73LinePhaseConfiguration d M |
      ∃ phases ∈ exceptional, ∃ t : ℝ,
        t ∈ definition73IncomingTimes
          ((phases first).1 - (phases second).1)
          ((phases first).2 - (phases second).2) ∧
        ‖(phases first).1 - (phases second).1 +
          t • ((phases first).2 - (phases second).2)‖ = epsilon ∧
        updated = Function.update
          (Function.update phases first
            (definition73SerialOutput .C epsilon (t, (phases first, phases second))).1)
          second (definition73SerialOutput .C epsilon
            (t, (phases first, phases second))).2} = 0 := by
  let reverse := definition73TwoLinePhaseTimeReversal (d := d) first second hne
  have reversePreserving : MeasurePreserving reverse :=
    measurePreserving_definition73TwoLinePhaseTimeReversal first second hne
  let envelope := toMeasurable volume (reverse ⁻¹' exceptional)
  have envelopeMeasurable : MeasurableSet envelope := measurableSet_toMeasurable _ _
  have envelopeNull : volume envelope = 0 := by
    rw [measure_toMeasurable]
    exact reversePreserving.quasiMeasurePreserving.preimage_null hexceptional
  let kernel := definition73TwoLineRegularUpdateKernel (d := d) .C epsilon first second hne
  have dominated : kernel ∘ₘ (volume : Measure (Definition73LinePhaseConfiguration d M)) ≤
      volume := definition73TwoLineRegularUpdateKernel_comp_le_volume
    hd he .C first second hne volume le_rfl
  have integratedNull : (∫⁻ phases, kernel phases envelope) = 0 := by
    have nullMeasure : (kernel ∘ₘ volume) envelope = 0 :=
      le_antisymm ((dominated envelope).trans_eq envelopeNull) bot_le
    rw [Measure.bind_apply envelopeMeasurable kernel.aemeasurable] at nullMeasure
    exact nullMeasure
  have massZero : ∀ᵐ phases ∂volume, kernel phases envelope = 0 :=
    (lintegral_eq_zero_iff (kernel.measurable_coe envelopeMeasurable)).mp integratedNull
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [reversePreserving.quasiMeasurePreserving.ae massZero] with updated hzero
  rintro ⟨phases, hphases, t, hincoming, hcontact, rfl⟩
  have inEnvelope : reverse phases ∈ envelope :=
    subset_toMeasurable volume (reverse ⁻¹' exceptional) (by
      change definition73TwoLinePhaseTimeReversal first second hne
        (definition73TwoLinePhaseTimeReversal first second hne phases) ∈ exceptional
      simpa only [definition73TwoLinePhaseTimeReversal_involutive] using hphases)
  have exactFiber := definition73TwoLineRegularUpdateKernel_timeReversal_eq_dirac
    he first second hne phases hincoming hcontact
  dsimp only [kernel, reverse] at hzero
  rw [exactFiber, Measure.dirac_apply_of_mem inEnvelope] at hzero
  exact one_ne_zero hzero

end

end Boltzmann.Molecule
