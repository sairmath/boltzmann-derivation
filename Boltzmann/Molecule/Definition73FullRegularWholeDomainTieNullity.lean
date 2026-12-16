module

public import Boltzmann.Molecule.Definition73ScheduledWholeDomainTieNullity
public import Boltzmann.Molecule.Definition73FullRegularAssociatedMeasure

/-!
# Whole-domain time injectivity for the actual full regular associated measure

Locked source: arXiv:2408.07818v3, Definition 7.3, equation (7.5)
and Remark 7.4(3), printed pages 64--65. The actual full-real source
chart preserves the ENTIRE original real atom-time tuple and maps the
constructed regular associated measure to the actual all-edge joint law.
Its proved whole-domain tie-nullity therefore transfers to the original
star-phase and real-time carrier, not to a replacement ambient volume.

On restriction to the whole source domain, atom times are consequently
injective almost everywhere. Restricting further to injective time tuples
does not change this actual measure. The exceptional set is proved null
under the actual singular regular measure itself; no ambient-null pullback
or input independence is used. Empty atoms and original bottom ends remain.

Fullness is explicit because the existing full-real chart requires it.
The local coarea hypotheses are positive dimension and diameter. No positive
lowest layer, nonnegative-time substitution, probability normalization,
physical-indicator equality, grazing removal, governing/flow oracle,
Proposition 7.5 or Theorem 1 conclusion is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem measurableSet_wholeDomainTieState
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        ¬ Function.Injective state.2} := by
  letI : Finite M.Definition73AtomLinearization := finite_definition73AtomLinearization
  rw [definition73WholeDomainTieStateSet_eq_iUnion_scheduledAdjacent]
  exact MeasurableSet.iUnion fun schedule ↦ MeasurableSet.iUnion fun first ↦
    MeasurableSet.iUnion fun second ↦
      measurableSet_definition73ScheduledAdjacentTieStateSet layers tau schedule first second

namespace RawIncidence.Definition73AtomLinearization

/-- The actual regular measure on the original FULL real associated
carrier assigns zero mass to all whole-domain time ties. -/
theorem definition73FullRegularAssociatedMeasure_wholeDomain_tie_null
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon)
      {state : Definition73RealAssociatedVariables d M |
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
          ¬ Function.Injective state.2} = 0 := by
  have result := schedule.definition73ScheduledRegularJointMeasure_wholeDomain_tie_null
    hpath presentations hd he layers tau
  rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge
    hfull hpath presentations epsilon] at result
  rw [Measure.map_apply
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable
    (measurableSet_wholeDomainTieState layers tau)] at result
  exact result

/-- Injectivity is DERIVED almost everywhere for the actual regular
measure restricted to the whole original source time domain. -/
theorem ae_injective_definition73FullRegularAssociatedMeasure_restrict_wholeDomain
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    ∀ᵐ state ∂(schedule.definition73FullRegularAssociatedMeasure
        (d := d) hfull hpath presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain layers tau},
      Function.Injective state.2 := by
  apply (ae_restrict_iff'
    ((measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage
      measurable_snd)).mpr
  rw [ae_iff]
  simpa only [Classical.not_imp, Set.mem_preimage] using
    schedule.definition73FullRegularAssociatedMeasure_wholeDomain_tie_null
      hfull hpath presentations hd he layers tau

/-- Deleting the time-tie subset of the WHOLE domain leaves the actual
full regular associated measure unchanged, with no reweighting. -/
theorem definition73FullRegularAssociatedMeasure_restrict_wholeDomain_eq_restrict_injective
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain layers tau} =
    (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
          Function.Injective state.2} := by
  have conditional := (ae_restrict_iff'
    ((measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage
      measurable_snd)).mp
        (schedule.ae_injective_definition73FullRegularAssociatedMeasure_restrict_wholeDomain
          hfull hpath presentations hd he layers tau)
  apply Measure.restrict_congr_set
  filter_upwards [conditional] with state injective
  exact propext ⟨fun member ↦ ⟨member, injective member⟩, And.left⟩

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
