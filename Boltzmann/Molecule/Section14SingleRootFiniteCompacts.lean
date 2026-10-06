module

public import Boltzmann.Molecule.Section14SingleRootProfileLimit
public import Mathlib.Topology.UrysohnsLemma

/-!
# Finite compact sets for the actual Section 14 single-root source

The compact root localization evaluates the actual joint source at EVERY
prescribed original root. Existing joint compact integrability then proves
finite compact mass for that same retained source. Bounded measurable
localized tests are integrable without assuming continuity of indicators.
Consumer: the actual localized qCase integrals before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14SingleRootFiniteCompacts
open Classical MeasureTheory
open RetainedFixedTopDisintegration Section14RootCenteredTest Section14RootCenteredJoint
open scoped ENNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ}
  (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
  (root : FixedTopEdge M) (onlyRoot : ∀ edge : FixedTopEdge M, edge = root)
  (target : PhasePoint d)

include hd positive root onlyRoot

/-- Every compact continuous nonnegative test has finite integral under
the actual retained kernel at the prescribed root, not just at almost every root. -/
theorem lintegral_compact_test_lt_top
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Continuous Q) (compactQ : HasCompactSupport Q) (nonnegativeQ : ∀ state, 0 ≤ Q state) :
    (∫⁻ state, ENNReal.ofReal (Q state)
      ∂retainedFixedTopKernel schedule path presentations epsilon (fun _ => target)) < ⊤ := by
  let bump : ContDiffBump (0 : PhasePoint d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have mass : (∫⁻ phase, ENNReal.ofReal (bump.normed volume phase)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal bump.integrable_normed
      (Filter.Eventually.of_forall bump.nonneg_normed), bump.integral_normed, ENNReal.ofReal_one]
  let centered := rootCenteredTest root.val.val target (bump.normed volume) Q
  have continuousCentered : Continuous centered :=
    continuous_rootCenteredTest _ _ _ _ bump.continuous_normed hQ
  have compactCentered : HasCompactSupport centered :=
    hasCompactSupport_rootCenteredTest _ _ _ _ bump.hasCompactSupport_normed compactQ
  have nonnegativeCentered : ∀ state, 0 ≤ centered state :=
    nonnegative_rootCenteredTest _ _ _ _ bump.nonneg_normed nonnegativeQ
  have integrable := integrable_definition73ScheduledRegularJointMeasure_compact
    schedule path presentations epsilon centered continuousCentered compactCentered
  have equality := lintegral_centered_regular_joint schedule path presentations hd positive
    root onlyRoot target (bump.normed volume) Q bump.continuous_normed hQ bump.nonneg_normed mass
  rw [← equality]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall nonnegativeCentered)).mp integrable.2

/-- The existing actual single-root measure is finite on all compact sets.
This is a proved property of that measure, not a new regularity premise. -/
theorem isFiniteMeasureOnCompacts_singleRoot :
    IsFiniteMeasureOnCompacts
      (retainedFixedTopKernel schedule path presentations epsilon (fun _ => target)) := by
  constructor
  intro K compactK
  obtain ⟨f, one, _zero, compactF, rangeF⟩ :=
    exists_continuous_one_zero_of_isCompact compactK isClosed_empty (Set.disjoint_empty K)
  have finite := lintegral_compact_test_lt_top schedule path presentations hd positive root onlyRoot
    target f f.continuous compactF (fun state => (rangeF state).1)
  apply lt_of_le_of_lt _ finite
  rw [← lintegral_indicator_one compactK.measurableSet]
  apply lintegral_mono
  intro state
  by_cases member : state ∈ K
  · simp only [Set.indicator_of_mem member, one member, Pi.one_apply, ENNReal.ofReal_one, le_refl]
  · simp only [Set.indicator_of_notMem member, zero_le]

/-- Bounded measurable compactly supported original tests, including the
localized indicators, are integrable at EVERY supplied root phase. -/
theorem integrable_bounded_supported_singleRoot
    (q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hq : Measurable q)
    (K : Set (Definition73AllEdgeRealAssociatedVariables d M)) (compactK : IsCompact K)
    (support : Function.support q ⊆ K) (amplitude : ℝ) (bounded : ∀ state, |q state| ≤ amplitude) :
    Integrable q (retainedFixedTopKernel schedule path presentations epsilon (fun _ => target)) := by
  letI := isFiniteMeasureOnCompacts_singleRoot schedule path presentations hd positive root onlyRoot target
  apply (integrableOn_iff_integrable_of_support_subset support).mp
  exact IntegrableOn.of_bound compactK.measure_lt_top hq.aestronglyMeasurable amplitude
    (Filter.Eventually.of_forall (fun state => by simpa only [Real.norm_eq_abs] using bounded state))

end
end Boltzmann.Molecule.Section14SingleRootFiniteCompacts
