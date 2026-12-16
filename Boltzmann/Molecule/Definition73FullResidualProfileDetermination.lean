module

public import Boltzmann.Molecule.Definition73FullRegularRadonCharacterization
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-!
# The actual positive residual profile determines its full measure

The SAME original star-phase/real-time ordinary-volume residual and single
printed-flux approximants determine a positive measure without a supplied
local-finiteness, sigma-finiteness or regularity premise on that measure.
Nonnegative compact continuous tests are paired by LOWER integrals on the
candidate side, so a divergent Bochner integral cannot masquerade as zero.

Actual compact-test convergence and integrability for the independent
regular measure give equality of the nonnegative compact-test pairings.
Urysohn functions then bound every candidate compact-set mass by a proved
finite actual-source integral. Thus local finiteness and regularity are
derived, and the genuine Radon uniqueness theorem applies.

The profile is an explicit nonnegative compact unit-integral function.
No new distribution or associated integral is defined, and the whole
original carrier and all real clocks remain. The resulting measure identity
permits restriction to the original open D and nonnegative measurable
weights; it does not interchange an ordinary profile limit with a sharp
domain indicator, fixed-root conditioning or bottom integration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter TopologicalSpace
open scoped Topology CompactlySupported ENNReal

noncomputable section

/-- Original nonnegative compact-test profile limits determine the entire
positive measure. Finiteness on compacts and regularity of the candidate
are proved from the actual profile pairings, rather than supplied. -/
theorem definition73FullRegularAssociatedMeasure_unique_of_positiveResidualLimits
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1)
    (candidate : Measure (Definition73RealAssociatedVariables d M))
    (hlimits : ∀ (Q : Definition73RealAssociatedVariables d M → ℝ),
      Continuous Q → HasCompactSupport Q → (∀ input, 0 ≤ Q input) →
      Tendsto (fun scale : ℝ => ENNReal.ofReal
        (∫ input : Definition73RealAssociatedVariables d M,
          let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input)
          (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
            profile (scale • definition73FixedBottomLiteralPrintedResidual
              hpath presentations epsilon history.1 history.2)) *
            (definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon history.1 history.2).toReal * Q input
          ∂definition73RealAssociatedLebesgueVolume d M))
        atTop (𝓝 (∫⁻ input, ENNReal.ofReal (Q input) ∂candidate))) :
    candidate = schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon := by
  letI : BorelSpace (Definition73RealAssociatedVariables d M) := by
    change BorelSpace ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : LocallyCompactSpace (Definition73RealAssociatedVariables d M) := by
    change LocallyCompactSpace ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : PseudoMetrizableSpace (Definition73RealAssociatedVariables d M) := by
    change PseudoMetrizableSpace ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : SigmaCompactSpace (Definition73RealAssociatedVariables d M) := by
    change SigmaCompactSpace ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  let actual := schedule.definition73FullRegularAssociatedMeasure
    (d := d) hfull hpath presentations epsilon
  have paired (Q : Definition73RealAssociatedVariables d M → ℝ)
      (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
      (nonnegativeQ : ∀ input, 0 ≤ Q input) :
      (∫⁻ input, ENNReal.ofReal (Q input) ∂candidate) =
        ENNReal.ofReal (∫ input, Q input ∂actual) := by
    have actualLimit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_integral_definition73FullRealLiteralResidual_printedFlux_compact
        schedule hfull hpath presentations hd hepsilon Q continuousQ compactQ
        profile hprofile hprofileCompact hprofileOne)
    exact tendsto_nhds_unique (hlimits Q continuousQ compactQ nonnegativeQ) actualLimit
  letI : IsFiniteMeasureOnCompacts candidate := by
    constructor
    intro K compactK
    obtain ⟨bump, onCompact, compactSupport, _, bounds⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen compactK isOpen_univ (subset_univ K)
    have massBound : candidate K ≤ ∫⁻ input, ENNReal.ofReal (bump input) ∂candidate := by
      calc
        candidate K = ∫⁻ _ in K, (1 : ℝ≥0∞) ∂candidate := by simp
        _ = ∫⁻ input in K, ENNReal.ofReal (bump input) ∂candidate := by
          apply setLIntegral_congr_fun compactK.measurableSet
          intro input member
          dsimp only
          rw [onCompact member]
          simp only [Pi.one_apply, ENNReal.ofReal_one]
        _ ≤ ∫⁻ input, ENNReal.ofReal (bump input) ∂candidate :=
          setLIntegral_le_lintegral _ _
    rw [paired bump bump.continuous (hasCompactSupport_def.mpr compactSupport)
      (fun input => (bounds input).1)] at massBound
    exact massBound.trans_lt ENNReal.ofReal_lt_top
  letI : IsLocallyFiniteMeasure candidate := inferInstance
  letI : candidate.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure candidate
  letI : actual.Regular := regular_definition73FullRegularAssociatedMeasure
    schedule hfull hpath presentations epsilon
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro test
  have nonnegativeTest : ∀ input, 0 ≤ test.toReal input := by
    intro input
    simpa only [CompactlySupportedContinuousMap.toReal_apply] using (test input).coe_nonneg
  have equal := paired test.toReal test.toReal.continuous test.toReal.hasCompactSupport
    nonnegativeTest
  rw [← ofReal_integral_eq_lintegral_ofReal test.toReal.integrable
    (Filter.Eventually.of_forall nonnegativeTest)] at equal
  simpa only [CompactlySupportedContinuousMap.toReal_apply] using
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg nonnegativeTest) (integral_nonneg nonnegativeTest)).mp equal

end

end Boltzmann.Molecule
