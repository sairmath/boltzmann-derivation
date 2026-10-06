module

public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Molecule.Definition73ResidualDiracCompactTransfer
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Canonical profiles and the original whole-domain ordered cut limit

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.6),
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73. The compact normalized profile is CONSTRUCTED in
the unchanged full local residual Lebesgue volume. Both cut outputs keep
their original integer epsilon factors in the free-outer/fixed-inner order.

Continuous inner cutoffs approximate the ORIGINAL open strict domain D,
including every layer and parent inequality, without assuming boundary
nullity. Compact original signed tests supply actual regular-source L1.
At each cutoff, the canonical normalized cut approximation converges;
only afterwards is the cutoff removed by dominated convergence.

This is explicitly an ORDERED TWO-stage limit in the inherited FULL-source
compact-test regular-measure scope. There is no exchange of limits, sharp-D
single-scale claim, arbitrary fixed-end singular composition, unrestricted
Delta, general O-segment surgery or Proposition 8.14 closure. SAME Q and
outer-dependent fixed parameters are retained. See docs/CANONICAL_CUT_DOMAIN_C545.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Continuous inner cutoff of the ORIGINAL whole strict real domain D.
Its complement-distance construction preserves all layer and parent
conditions without choosing a total time order. -/
def definition73WholeRealDomainCutoff (layers : LayerData M) (tau : PositiveLayerWidth)
    (n : ℕ) (times : Definition73RealAtomTimes M) : ℝ :=
  1 - (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
    (definition73RealAssociatedTimeDomain layers tau)ᶜ times : ℝ)

/-- Each actual inner cutoff is continuous on the complete real-time
carrier, including negative coordinates and empty atom carriers. -/
theorem continuous_definition73WholeRealDomainCutoff (layers : LayerData M)
    (tau : PositiveLayerWidth) (n : ℕ) :
    Continuous (definition73WholeRealDomainCutoff layers tau n) := by
  exact continuous_const.sub (NNReal.continuous_coe.comp
    (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
      (definition73RealAssociatedTimeDomain layers tau)ᶜ).continuous)

/-- The cutoff is between zero and one, with no domain or contact premise. -/
theorem definition73WholeRealDomainCutoff_mem_Icc (layers : LayerData M)
    (tau : PositiveLayerWidth) (n : ℕ) (times : Definition73RealAtomTimes M) :
    definition73WholeRealDomainCutoff layers tau n times ∈ Icc (0 : ℝ) 1 := by
  have nonnegative := (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
    (definition73RealAssociatedTimeDomain layers tau)ᶜ times).coe_nonneg
  have upper : (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1))
      (definition73RealAssociatedTimeDomain layers tau)ᶜ times : ℝ) ≤ 1 := by
    exact_mod_cast thickenedIndicator_le_one (by positivity : 0 < 1 / ((n : ℝ) + 1))
      (definition73RealAssociatedTimeDomain layers tau)ᶜ times
  unfold definition73WholeRealDomainCutoff
  constructor <;> linarith

/-- Every approximating cutoff vanishes outside the SAME strict domain,
not just outside its closure or an independently reordered time sector. -/
theorem definition73WholeRealDomainCutoff_eq_zero (layers : LayerData M)
    (tau : PositiveLayerWidth) (n : ℕ) (times : Definition73RealAtomTimes M)
    (outside : times ∉ definition73RealAssociatedTimeDomain layers tau) :
    definition73WholeRealDomainCutoff layers tau n times = 0 := by
  unfold definition73WholeRealDomainCutoff
  rw [thickenedIndicator_one _ _ outside]
  norm_num

/-- Pointwise convergence holds even ON the boundary. This uses openness
of the actual D, and does not assume any singular-measure boundary nullity. -/
theorem tendsto_definition73WholeRealDomainCutoff (layers : LayerData M)
    (tau : PositiveLayerWidth) (times : Definition73RealAtomTimes M) :
    Tendsto (fun n => definition73WholeRealDomainCutoff layers tau n times) atTop
      (𝓝 ((definition73RealAssociatedTimeDomain layers tau).indicator (fun _ => (1 : ℝ)) times)) := by
  have closed := (isOpen_definition73RealAssociatedTimeDomain layers tau).isClosed_compl
  have sequence := thickenedIndicator_tendsto_indicator_closure
    (fun n => by positivity : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (definition73RealAssociatedTimeDomain layers tau)ᶜ
  rw [closed.closure_eq] at sequence
  have pointwise := tendsto_pi_nhds.mp sequence times
  have realLimit := NNReal.continuous_coe.continuousAt.tendsto.comp pointwise
  have result := (tendsto_const_nhds (x := (1 : ℝ))).sub realLimit
  change Tendsto (fun n => definition73WholeRealDomainCutoff layers tau n times) atTop _ at result
  convert result using 1
  by_cases member : times ∈ definition73RealAssociatedTimeDomain layers tau <;>
    simp [Set.indicator, member]

/-- A compact continuous original signed test may be cut off inside D
without losing its continuity or compact support. -/
theorem continuous_hasCompactSupport_definition73WholeRealDomainCutoff_test
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) (n : ℕ) :
    Continuous (fun input => definition73WholeRealDomainCutoff layers tau n input.2 * Q input) ∧
    HasCompactSupport (fun input => definition73WholeRealDomainCutoff layers tau n input.2 * Q input) :=
  ⟨((continuous_definition73WholeRealDomainCutoff layers tau n).comp continuous_snd).mul continuousQ,
    compactQ.mul_left⟩

/-- The unchanged regular source integral of the cutoffs converges to the
EXACT whole-domain indicator integral. Original L1 is derived from the
compact signed test. No boundary nullity or limit interchange is assumed. -/
theorem tendsto_integral_definition73WholeRealDomainCutoff_fullRegular
    (schedule : M.Definition73AtomLinearization) (full : M.IsFull)
    (hpath : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    Tendsto (fun n => ∫ input, definition73WholeRealDomainCutoff layers tau n input.2 * Q input
      ∂schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon)
      atTop (𝓝 (∫ input, (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input
        ∂schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon)) := by
  have sourceL1 := integrable_definition73FullRegularAssociatedMeasure_compact
    schedule full hpath presentations epsilon Q continuousQ compactQ
  apply tendsto_integral_of_dominated_convergence (fun input => ‖Q input‖)
  · intro n
    exact (continuous_hasCompactSupport_definition73WholeRealDomainCutoff_test
      layers tau Q continuousQ compactQ n).1.aestronglyMeasurable
  · exact sourceL1.norm
  · intro n
    exact Filter.Eventually.of_forall fun input => by
      have bounds := definition73WholeRealDomainCutoff_mem_Icc layers tau n input.2
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg bounds.1]
      exact mul_le_of_le_one_left (norm_nonneg _) bounds.2
  · exact Filter.Eventually.of_forall fun input => by
      have limit := (tendsto_definition73WholeRealDomainCutoff layers tau input.2).mul_const (Q input)
      convert limit using 1
      by_cases member : input.2 ∈ definition73RealAssociatedTimeDomain layers tau <;>
        simp [Set.indicator, member]

end
end Boltzmann.Molecule
