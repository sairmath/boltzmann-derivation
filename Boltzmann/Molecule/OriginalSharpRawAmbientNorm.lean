module

public import Boltzmann.Molecule.Definition73OriginalSharpDomainAmbientNorm

/-!
# The sharp original raw test is bounded by its own ambient norm


Locked Definition7.3/Remark7.4 and Proposition9.3, printed64--65/78--82.
The SAME original all-edge/time test is multiplied by the literal open
strict-time indicator. Continuity and compact support are required only
of the uncut test. The exact volume-preserving fixed-coordinate chart
transfers the existing open-domain norm theorem back to all raw variables.
Every-point control by the sharp test's OWN ambient norm is proved; no
ambient almost-everywhere bound is restricted to a singular source.
All fixed labels and real clocks, arbitrary dimensions and empty carriers
remain. No collision/source hypothesis or profile convergence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalSharpRawAmbientNorm

open Classical MeasureTheory Set NonfullFixedCoordinateTransfer
open scoped ENNReal

noncomputable section

/-- The original sharp-time test has finite ambient essential norm and is
bounded by that same norm at every raw point, including norm zero. -/
theorem memLp_and_pointwise_bound
    (d : ℕ) (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    MemLp sharpQ ∞ rawAmbient ∧
      ∀ state, |sharpQ state| ≤ lpNorm sharpQ ∞ rawAmbient := by
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let jointQ : X → ℝ := fun input => Q (chart.symm input)
  let event : Set X := {input | input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let rawEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let jointSharp := event.indicator jointQ
  let sharpQ := rawEvent.indicator Q
  let ambient := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  change MemLp sharpQ ∞ rawAmbient ∧
    ∀ state, |sharpQ state| ≤ lpNorm sharpQ ∞ rawAmbient
  have pullbackEq : (fun state => jointSharp (chart state)) = sharpQ := by
    funext state
    by_cases member : state ∈ rawEvent
    · have inside : chart state ∈ event := member
      change event.indicator jointQ (chart state) = rawEvent.indicator Q state
      rw [Set.indicator_of_mem inside, Set.indicator_of_mem member]
      exact congrArg Q (chart.symm_apply_apply state)
    · have outside : chart state ∉ event := member
      change event.indicator jointQ (chart state) = rawEvent.indicator Q state
      rw [Set.indicator_of_notMem outside, Set.indicator_of_notMem member]
  have jointContinuous : Continuous jointQ :=
    continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm
  have jointCompact : HasCompactSupport jointQ :=
    compactQ.comp_homeomorph (nonfullFixedCoordinateHomeomorph (d := d) (M := M)).symm
  have bridge := OriginalSharpDomainAmbientNorm.memLp_pointwise_bound_and_raw_norm_eq
    d M layers tau jointQ jointContinuous jointCompact
  change MemLp jointSharp ∞ ambient ∧
    (∀ state, |jointSharp (chart state)| ≤ lpNorm jointSharp ∞ ambient) ∧
    lpNorm (fun state => jointSharp (chart state)) ∞ rawAmbient =
      lpNorm jointSharp ∞ ambient at bridge
  have rawMem := bridge.1.comp_measurePreserving
    (NonfullFixedJointVolume.measurePreserving_nonfullFixedCoordinateMeasurableEquiv d M)
  change MemLp (fun state => jointSharp (chart state)) ∞ rawAmbient at rawMem
  rw [pullbackEq] at rawMem
  refine ⟨rawMem, ?_⟩
  intro state
  have normEq := bridge.2.2
  rw [pullbackEq] at normEq
  rw [normEq]
  simpa only [congrFun pullbackEq state] using bridge.2.1 state

end

end Boltzmann.Molecule.OriginalSharpRawAmbientNorm
