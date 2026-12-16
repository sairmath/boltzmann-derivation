module

public import Boltzmann.Molecule.Definition73SharpDomainLiminf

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

/-- Radial exhaustion on the original star-phase and real-time carrier. -/
def definition73RealAssociatedCompactCutoff (n : ℕ)
    (input : Definition73RealAssociatedVariables d M) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - ‖input‖))

theorem continuous_definition73RealAssociatedCompactCutoff (n : ℕ) :
    Continuous (definition73RealAssociatedCompactCutoff (d := d) (M := M) n) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

theorem definition73RealAssociatedCompactCutoff_mem_Icc (n : ℕ)
    (input : Definition73RealAssociatedVariables d M) :
    definition73RealAssociatedCompactCutoff n input ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem monotone_definition73RealAssociatedCompactCutoff
    (input : Definition73RealAssociatedVariables d M) :
    Monotone (fun n => definition73RealAssociatedCompactCutoff n input) := by
  intro a b hab
  have realOrder : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have shifted : (a : ℝ) + 1 - ‖input‖ ≤ (b : ℝ) + 1 - ‖input‖ := by linarith
  exact max_le_max_left _ (min_le_min_left _ shifted)

theorem tendsto_definition73RealAssociatedCompactCutoff
    (input : Definition73RealAssociatedVariables d M) :
    Tendsto (fun n => definition73RealAssociatedCompactCutoff n input) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖input‖
  have eventuallyOne : ∀ᶠ n : ℕ in atTop, definition73RealAssociatedCompactCutoff n input = 1 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have bound : ‖input‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    unfold definition73RealAssociatedCompactCutoff
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  exact tendsto_const_nhds.congr' (eventuallyOne.mono fun _ h => h.symm)

theorem hasCompactSupport_definition73RealAssociatedCompactCutoff (n : ℕ) :
    HasCompactSupport (definition73RealAssociatedCompactCutoff (d := d) (M := M) n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Definition73RealAssociatedVariables d M) ((n : ℝ) + 1))
  intro input nonzero
  change definition73RealAssociatedCompactCutoff n input ≠ 0 at nonzero
  by_contra outside
  have bound : ¬ ‖input‖ ≤ (n : ℝ) + 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using outside
  have negative : (n : ℝ) + 1 - ‖input‖ ≤ 0 := by linarith
  apply nonzero
  exact max_eq_left ((min_le_right _ _).trans negative)

theorem continuous_hasCompactSupport_definition73RealAssociatedCompactCutoff_test
    (Q : Definition73RealAssociatedVariables d M → ℝ) (continuousQ : Continuous Q) (n : ℕ) :
    Continuous (fun input => definition73RealAssociatedCompactCutoff n input * Q input) ∧
    HasCompactSupport (fun input => definition73RealAssociatedCompactCutoff n input * Q input) :=
  ⟨(continuous_definition73RealAssociatedCompactCutoff n).mul continuousQ,
    (hasCompactSupport_definition73RealAssociatedCompactCutoff n).mul_right⟩

end
end Boltzmann.Molecule
