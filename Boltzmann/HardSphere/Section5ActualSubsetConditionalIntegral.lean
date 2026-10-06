module

public import Boltzmann.HardSphere.Section5ActualSubsetTransferIntegral

/-!
# Actual subset mass preservation at fixed frozen coordinates

Reuse the exact original subset/product chart, including every fallback.
Its literal fibers reduce to the native selected-particle T fibers at each
fixed complement. Original joint input L1 gives AE integrable sections, and
the accepted actual Chapter 4 law removes T in each such selected integral.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
local instance conditionalComplementLabelFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N : ℕ} (lambda : Definition51ParticleSubset N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0)

/-- Every complete physical subset fiber is the native selected fiber at
the SAME fixed frozen complement, with the original coupled density. -/
theorem actualSubsetOperator_fixedComplement
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Configuration d (actualSubsetParticleCount lambda))
    (frozen : Definition51ComplementConfiguration d lambda) :
    phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) density
      ((actualSubsetProductCoordinates lambda).symm (output, frozen)) =
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowOperatorReal query
      (fun initial => density ((actualSubsetProductCoordinates lambda).symm (initial, frozen))) output := by
  let chart := actualSubsetProductCoordinates (d := d) lambda
  let flow := actualSubsetExtendedFlow lambda hd positive Lambda Gamma query
  let native := (alexanderModifiedDynamicsRegularRealization (N := actualSubsetParticleCount lambda) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query
  have fiberRead (initial : Definition51FullConfiguration d N) :
      flow initial = chart.symm (output, frozen) ↔
        native (chart initial).1 = output ∧ (chart initial).2 = frozen := by
    constructor
    · intro equal
      have chartEqual := congrArg chart equal
      rw [actualSubsetProductCoordinates_flow lambda hd positive Lambda Gamma query,
        chart.apply_symm_apply] at chartEqual
      exact Prod.mk.inj chartEqual
    · intro equal
      apply chart.injective
      rw [actualSubsetProductCoordinates_flow lambda hd positive Lambda Gamma query, chart.apply_symm_apply]
      exact Prod.ext equal.1 equal.2
  let fibers : {initial // flow initial = chart.symm (output, frozen)} ≃
      {initial // native initial = output} := {
    toFun := fun initial => ⟨(chart initial.1).1, ((fiberRead initial.1).mp initial.2).1⟩
    invFun := fun initial => ⟨chart.symm (initial.1, frozen), (fiberRead _).mpr (by
      rw [chart.apply_symm_apply]
      exact ⟨initial.2, rfl⟩)⟩
    left_inv := fun initial => by
      apply Subtype.ext
      apply chart.injective
      rw [chart.apply_symm_apply]
      exact Prod.ext rfl ((fiberRead initial.1).mp initial.2).2.symm
    right_inv := fun initial => by
      apply Subtype.ext
      exact congrArg Prod.fst (chart.apply_symm_apply (initial.1, frozen)) }
  have reindex := fibers.tsum_eq (fun initial => density (chart.symm (initial.1, frozen)))
  change (∑' initial : {initial // flow initial = chart.symm (output, frozen)}, density initial.1) =
    ∑' initial : {initial // native initial = output}, density (chart.symm (initial.1, frozen))
  rw [← reindex]
  apply tsum_congr
  intro initial
  apply congrArg density
  apply chart.injective
  rw [chart.apply_symm_apply]
  exact Prod.ext rfl ((fiberRead initial.1).mp initial.2).2

/-- Original full input L1 supplies legitimate fixed-complement sections
and actual selected-output mass preservation at AE frozen configurations. -/
theorem ae_actualSubsetOperator_fixedComplement_integrable_integral
    (capPositive : 1 ≤ Lambda) (density : Definition51FullConfiguration d N → ℝ)
    (inputL1 : Integrable density volume) :
    ∀ᵐ frozen : Definition51ComplementConfiguration d lambda ∂volume,
      Integrable (fun initial : Configuration d (actualSubsetParticleCount lambda) =>
        density ((actualSubsetProductCoordinates lambda).symm (initial, frozen))) volume ∧
      Integrable (fun output : Configuration d (actualSubsetParticleCount lambda) =>
        phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) density
          ((actualSubsetProductCoordinates lambda).symm (output, frozen))) volume ∧
      (∫ output : Configuration d (actualSubsetParticleCount lambda),
        phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) density
          ((actualSubsetProductCoordinates lambda).symm (output, frozen))) =
        ∫ initial : Configuration d (actualSubsetParticleCount lambda),
          density ((actualSubsetProductCoordinates lambda).symm (initial, frozen)) := by
  haveI : SigmaFinite (volume : Measure (Configuration d (actualSubsetParticleCount lambda))) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) := Measure.pi.sigmaFinite _
  let chart := actualSubsetProductCoordinates (d := d) lambda
  have joint := ((actualSubsetProductCoordinates_measurePreserving (d := d) lambda).symm chart).integrable_comp_of_integrable inputL1
  filter_upwards [joint.prod_left_ae] with frozen sliceL1
  have law := section4Causal_integrable_integral_flowOperatorReal (Gamma := Gamma) hd positive capPositive query
    (fun initial => density (chart.symm (initial, frozen))) sliceL1
  have same (output : Configuration d (actualSubsetParticleCount lambda)) :=
    actualSubsetOperator_fixedComplement lambda hd positive Lambda Gamma query density output frozen
  refine ⟨sliceL1, law.1.congr (Filter.Eventually.of_forall (fun output => (same output).symm)), ?_⟩
  exact (integral_congr_ae (Filter.Eventually.of_forall same)).trans law.2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
