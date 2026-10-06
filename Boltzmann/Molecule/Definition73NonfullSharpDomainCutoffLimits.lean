module

public import Boltzmann.Molecule.Definition73WholeDomainInnerCutoff
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Lower and upper sharp-domain cutoff limits on the actual nonfull joint source



Locked source: Definition 7.3(4), equations (7.5)--(7.8), printed pages
64--65, and Proposition 9.3(1), printed pages 78--79. Every original fixed
coordinate and signed clock is retained in the existing joint carrier.

Compact continuous tests have genuine L1 for the actual regular joint
source. The existing inner cutoff converges to the original strict domain
D pointwise. The upper thickened indicator converges to its closure; the
explicit nullity of the ORIGINAL time-frontier preimage identifies these
limits on this same source. No probability or finite-total-mass premise,
ambient-volume trace, change of source, or profile-limit exchange is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullSharpDomainCutoffLimits

open Classical MeasureTheory Set Filter NonfullFixedCoordinateTransfer
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Both continuous cutoff integrals converge to the SAME sharp-D integral
on the actual retained-fixed joint source. All domination and sharp-test
L1 come from the existing compact-test provider. Only the upper limit uses
the stated source-nullity of the original time frontier. -/
theorem integrable_and_tendsto_lower_upper_cutoff
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input)
    (boundaryNull :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        ((fun input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M => input.1.2) ⁻¹'
          frontier (definition73RealAssociatedTimeDomain layers tau)) = 0) :
    let μ := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
    let domain : Set (Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M) :=
      (fun input => input.1.2) ⁻¹' definition73RealAssociatedTimeDomain layers tau
    Integrable (domain.indicator Q) μ ∧
      Tendsto (fun n : ℕ =>
        ∫ input, definition73WholeRealDomainCutoff layers tau n input.1.2 * Q input ∂μ)
        atTop (𝓝 (∫ input, domain.indicator Q input ∂μ)) ∧
      Tendsto (fun n : ℕ =>
        ∫ input, (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
          (definition73RealAssociatedTimeDomain layers tau) input.1.2 : ℝ) * Q input ∂μ)
        atTop (𝓝 (∫ input, domain.indicator Q input ∂μ)) := by
  let μ := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
  let domain : Set (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) :=
    (fun input => input.1.2) ⁻¹' definition73RealAssociatedTimeDomain layers tau
  change Integrable (domain.indicator Q) μ ∧ _
  have timeContinuous : Continuous
      (fun input : Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M => input.1.2) :=
    continuous_snd.comp continuous_fst
  have openDomain := isOpen_definition73RealAssociatedTimeDomain layers tau
  have measurableDomain : MeasurableSet domain :=
    (openDomain.preimage timeContinuous).measurableSet
  have sourceL1 : Integrable Q μ :=
    integrable_nonfullFixedRegularJointMeasure_compact
      schedule hpath presentations epsilon Q continuousQ compactQ
  refine ⟨sourceL1.indicator measurableDomain, ?_, ?_⟩
  · apply tendsto_integral_of_dominated_convergence Q
    · intro n
      exact (((continuous_definition73WholeRealDomainCutoff layers tau n).comp
        timeContinuous).mul continuousQ).aestronglyMeasurable
    · exact sourceL1
    · intro n
      exact Filter.Eventually.of_forall fun input => by
        have bounds := definition73WholeRealDomainCutoff_mem_Icc layers tau n input.1.2
        rw [Real.norm_of_nonneg (mul_nonneg bounds.1 (nonnegativeQ input))]
        exact mul_le_of_le_one_left (nonnegativeQ input) bounds.2
    · exact Filter.Eventually.of_forall fun input => by
        have limit := (tendsto_definition73WholeRealDomainCutoff layers tau input.1.2).mul_const
          (Q input)
        convert limit using 1
        by_cases member : input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau <;>
          simp [Set.indicator, member]
  · apply tendsto_integral_of_dominated_convergence Q
    · intro n
      exact (((NNReal.continuous_coe.comp
        (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
          (definition73RealAssociatedTimeDomain layers tau)).continuous).comp
            timeContinuous).mul continuousQ).aestronglyMeasurable
    · exact sourceL1
    · intro n
      exact Filter.Eventually.of_forall fun input => by
        have nonnegative := (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
          (definition73RealAssociatedTimeDomain layers tau) input.1.2).coe_nonneg
        have upper : (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
            (definition73RealAssociatedTimeDomain layers tau) input.1.2 : ℝ) ≤ 1 := by
          exact_mod_cast thickenedIndicator_le_one
            (by positivity : 0 < 1 / ((n : ℝ) + 1))
            (definition73RealAssociatedTimeDomain layers tau) input.1.2
        rw [Real.norm_of_nonneg (mul_nonneg nonnegative (nonnegativeQ input))]
        exact mul_le_of_le_one_left (nonnegativeQ input) upper
    · have avoid : ∀ᵐ input ∂μ,
          input.1.2 ∉ frontier (definition73RealAssociatedTimeDomain layers tau) :=
        measure_eq_zero_iff_ae_notMem.mp boundaryNull
      filter_upwards [avoid] with input outsideFrontier
      have closureMember :
          input.1.2 ∈ closure (definition73RealAssociatedTimeDomain layers tau) ↔
            input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau := by
        constructor
        · intro member
          by_contra outside
          apply outsideFrontier
          rw [frontier, openDomain.interior_eq]
          exact ⟨member, outside⟩
        · intro member
          exact subset_closure member
      have sequence := thickenedIndicator_tendsto_indicator_closure
        (fun n => by positivity : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1))
        tendsto_one_div_add_atTop_nhds_zero_nat
        (definition73RealAssociatedTimeDomain layers tau)
      have pointwise := tendsto_pi_nhds.mp sequence input.1.2
      have realLimit := NNReal.continuous_coe.continuousAt.tendsto.comp pointwise
      have limit : Tendsto (fun n : ℕ =>
          (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
            (definition73RealAssociatedTimeDomain layers tau) input.1.2 : ℝ) * Q input)
          atTop (𝓝 ((((closure (definition73RealAssociatedTimeDomain layers tau)).indicator
            (fun _ => (1 : NNReal)) input.1.2 : NNReal) : ℝ) * Q input)) :=
        realLimit.mul_const (Q input)
      have target : (((closure (definition73RealAssociatedTimeDomain layers tau)).indicator
          (fun _ => (1 : NNReal)) input.1.2 : NNReal) : ℝ) * Q input = domain.indicator Q input := by
        by_cases member : input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau
        · have memberClosure := closureMember.mpr member
          have memberDomain : input ∈ domain := member
          simp only [Set.indicator_of_mem memberClosure, Set.indicator_of_mem memberDomain,
            NNReal.coe_one, one_mul]
        · have outsideClosure :
              input.1.2 ∉ closure (definition73RealAssociatedTimeDomain layers tau) :=
            fun memberClosure => member (closureMember.mp memberClosure)
          have outsideDomain : input ∉ domain := member
          simp only [Set.indicator_of_notMem outsideClosure,
            Set.indicator_of_notMem outsideDomain, NNReal.coe_zero, zero_mul]
      rw [target] at limit
      exact limit

end
end Boltzmann.Molecule.NonfullSharpDomainCutoffLimits
