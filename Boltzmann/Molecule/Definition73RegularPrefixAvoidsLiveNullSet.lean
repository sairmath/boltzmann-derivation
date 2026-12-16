module

public import Boltzmann.Molecule.Definition73RegularPrefixDirac
public import Boltzmann.Molecule.Definition73GrowingLiveVolumeDomination

/-!
# Every regular prefix avoids ordinary live null sets at almost every bottom

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite local
calculation in Proposition 7.5, printed pages 64--67. The actual stopped
growing law, integrated in ALL original bottom phases, has its actual live
marginal below ordinary volume on ALL original particle lines. A measurable
ordinary-volume null set therefore has zero stopped fiber mass at almost
every bottom. The null exceptional set is chosen BEFORE quantifying over
any original all-edge/time state with that bottom.

For every such state regular at the visited atoms, the actual stopped
kernel is its proved Dirac prefix, so its live phases cannot enter that
null set. No measurable existential projection or intersection over states
is taken, and no mass-one conclusion is inferred from support. All original
empty lines, bottom phases and complete recorded phase/time outputs remain.

Positive dimension and radius are precisely the actual live domination
hypotheses. There is no future regularity, whole domain D, time order or
injectivity, physical reduction, prescribed dynamics or grazing assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A single bottom-volume AE statement controls EVERY original state
regular on this actual stopped prefix. The only supplied nullity is for
the measurable set in ordinary ALL-original-line phase volume. -/
theorem ae_definition73GrowingLivePhaseReader_notMem_of_volume_null
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (nullSet : Set (Definition73LinePhaseConfiguration d M))
    (hmeas : MeasurableSet nullSet)
    (hnull : (volume : Measure (Definition73LinePhaseConfiguration d M)) nullSet = 0) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom →
        (∀ atom : M.Atom, (schedule.indexOf atom).val < count →
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        schedule.definition73GrowingLivePhaseReader hpath presentations count hcount
            (schedule.definition73GrowingHistoryPrefixProjection hcount
              (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)) ∉
          nullSet := by
  let kernel := schedule.definition73GrowingHistoryPrefixKernel
    (d := d) hpath presentations epsilon count hcount
  let live := schedule.definition73GrowingLivePhaseReader
    (d := d) hpath presentations count hcount
  have liveMeasurable : Measurable live :=
    schedule.measurable_definition73GrowingLivePhaseReader hpath presentations count hcount
  have eventMeasurable : MeasurableSet (live ⁻¹' nullSet) := hmeas.preimage liveMeasurable
  have dominated :
      (kernel ∘ₘ (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).map live ≤
        (volume : Measure (Definition73LinePhaseConfiguration d M)) :=
    schedule.definition73GrowingHistoryPrefixKernel_live_le_volume
      hpath presentations hd he count hcount
  have mappedNull :
      ((kernel ∘ₘ (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).map live)
        nullSet = 0 := le_antisymm ((dominated nullSet).trans_eq hnull) bot_le
  have integratedNull :
      (∫⁻ bottom : Definition73BottomEndPhaseConfiguration d M,
        kernel bottom (live ⁻¹' nullSet)) = 0 := by
    rw [Measure.map_apply liveMeasurable hmeas,
      Measure.bind_apply eventMeasurable kernel.aemeasurable] at mappedNull
    exact mappedNull
  have fibersNull :=
    (lintegral_eq_zero_iff (kernel.measurable_coe eventMeasurable)).mp integratedNull
  filter_upwards [fibersNull] with bottom fiberNull
  intro state boundary regular member
  have exactFiber : kernel bottom =
      Measure.dirac (schedule.definition73GrowingHistoryPrefixProjection hcount
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)) := by
    simpa only [boundary] using
      schedule.definition73GrowingHistoryPrefixKernel_eq_dirac_of_regularPrefix
        hpath presentations epsilon state count hcount regular
  have inEvent : schedule.definition73GrowingHistoryPrefixProjection hcount
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state) ∈
        live ⁻¹' nullSet := member
  rw [exactFiber, Measure.dirac_apply_of_mem inEvent] at fiberNull
  exact one_ne_zero fiberNull

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
