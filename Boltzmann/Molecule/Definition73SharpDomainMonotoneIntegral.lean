module

public import Boltzmann.Molecule.Definition73OriginalCarrierCompactExhaustion

/-!
# Noncompact nonnegative tests in the original sharp-domain cut estimate

Locked source: arXiv:2408.07818v3, Definition 7.3, Proposition 7.5,
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73, reread completely; page 73 was also visually checked.
This supplies a noncompact approximation dependency, not a numbered closure.

Radial compact cutoffs live on the ORIGINAL star-phase/real-time carrier.
Their proved monotonicity and pointwise limit recover the whole sharp-domain
lower integral, allowing infinity. Each compact test has actual regular-source
L1 before conversion from a real integral. C546 and monotonicity of actual
ordinary profile integrals remove compact support from the nonnegative
continuous base test, with NO integrability premise on that test.

The actual cut consumer preserves SAME Q, WHOLE original D, free-outer/
fixed-inner order and genuine outer-dependent fixed phases. The result is
an UNNORMALIZED one-sided inequality for a FULL source, positive dimension
and epsilon. It does not assert sharp-domain convergence, limit interchange,
arbitrary fixed-end singular composition, general O-segment surgery,
discontinuous physical-test equivalence or unrestricted Delta. The source
and output epsilon factors are unchanged. See docs/NONCOMPACT_SHARP_DOMAIN_C547.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Original-carrier radial exhaustion recovers the whole sharp-domain
lower integral, including infinite values, for every measure on that carrier. -/
theorem tendsto_lintegral_definition73CompactCutoff_wholeDomain
    (mu : Measure (Definition73RealAssociatedVariables d M))
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (measurableQ : Measurable Q) (nonnegativeQ : ∀ input, 0 ≤ Q input) :
    Tendsto (fun n => ∫⁻ input, ENNReal.ofReal
      ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator
        (fun input => definition73RealAssociatedCompactCutoff n input * Q input) input) ∂mu)
      atTop (𝓝 (∫⁻ input, ENNReal.ofReal
        ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input) ∂mu)) := by
  have domainMeasurable : MeasurableSet
      (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau :
        Set (Definition73RealAssociatedVariables d M)) :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro n
    exact (ENNReal.continuous_ofReal.measurable.comp
      (((continuous_definition73RealAssociatedCompactCutoff n).measurable.mul measurableQ).indicator
        domainMeasurable)).aemeasurable
  · exact Filter.Eventually.of_forall fun input => by
      intro a b hab
      by_cases member : input.2 ∈ definition73RealAssociatedTimeDomain layers tau
      · simp only [Set.indicator, Set.mem_preimage, member, ite_true]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (monotone_definition73RealAssociatedCompactCutoff input hab) (nonnegativeQ input))
      · simp only [Set.indicator, Set.mem_preimage, member, ite_false, le_refl]
  · exact Filter.Eventually.of_forall fun input => by
      by_cases member : input.2 ∈ definition73RealAssociatedTimeDomain layers tau
      · simp only [Set.indicator, Set.mem_preimage, member, ite_true]
        simpa only [one_mul, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_definition73RealAssociatedCompactCutoff input).mul_const (Q input))
      · simp only [Set.indicator, Set.mem_preimage, member, ite_false]
        exact tendsto_const_nhds

/-- Compact radial tests have genuine original regular-source L1 on the
same sharp domain. Their real and lower integrals therefore agree. -/
theorem ofReal_integral_definition73CompactCutoff_wholeDomain
    (schedule : M.Definition73AtomLinearization) (full : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (nonnegativeQ : ∀ input, 0 ≤ Q input) (n : ℕ) :
    ENNReal.ofReal (∫ input,
      (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator
        (fun input => definition73RealAssociatedCompactCutoff n input * Q input) input
      ∂schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon) =
      ∫⁻ input, ENNReal.ofReal
        ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator
          (fun input => definition73RealAssociatedCompactCutoff n input * Q input) input)
        ∂schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon := by
  have properties := continuous_hasCompactSupport_definition73RealAssociatedCompactCutoff_test
    Q continuousQ n
  have sourceL1 := integrable_definition73FullRegularAssociatedMeasure_compact
    schedule full hpath presentations epsilon _ properties.1 properties.2
  have domainMeasurable : MeasurableSet
      (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau :
        Set (Definition73RealAssociatedVariables d M)) :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  apply ofReal_integral_eq_lintegral_ofReal (sourceL1.indicator domainMeasurable)
  exact Filter.Eventually.of_forall (Set.indicator_nonneg fun input _ =>
    mul_nonneg (definition73RealAssociatedCompactCutoff_mem_Icc n input).1 (nonnegativeQ input))

end
end Boltzmann.Molecule
