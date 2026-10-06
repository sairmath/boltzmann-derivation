module

public import Boltzmann.Estimates.Prop1217ActualJointProfileSplitting
public import Boltzmann.Molecule.Section10.InitialLinkFamilyLogBound

/-!
# The original candidate-family and actual profile cost

For one geometry-only cutting shared by all OWN candidates, sum the actual
joint-profile case counts over the original position-independent family.
Double counting gives the far-profile support cost; the real run laws give
the good-profile atom cost. Remark 10.2 and the literal H0 term in the full
original rho yield 2^atoms |log epsilon|^((2C+1)rho), with only the original
polylogarithmic size and small-epsilon conditions explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

private theorem original_support_le_rho (M : LabeledMolecule) :
    (initialLinkLabelSet M).card ≤ M.definition71Rho := by
  have identity : (initialLinkLabelSet M).card = M.initialLinkParticleNumber := by
    unfold initialLinkLabelSet
    rw [Finset.card_image_of_injective _ M.labels.injective]
    rfl
  rw [identity]
  unfold LabeledMolecule.definition71Rho
  omega

/-- The actual total case count, including every original OWN candidate,
has the printed exponential-atom and logarithmic-full-rho form. -/
theorem q1217_actual_joint_family_cost (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally)
    (constant : ℝ) (constantNonnegative : 0 ≤ constant)
    (logLarge : 2 ≤ |Real.log D.eps|)
    (rhoBound : (M.definition71Rho : ℝ) ≤ |Real.log D.eps| ^ constant) :
    (∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
      ((q1217ActualJointSplitting M lowest A candidate D T).numCases : ℝ)) ≤
        (2 : ℝ) ^ T.start.card * |Real.log D.eps| ^ ((2 * constant + 1) * (M.definition71Rho : ℝ)) := by
  have logOne : 1 ≤ |Real.log D.eps| := by linarith
  have logPositive : 0 < |Real.log D.eps| := by linarith
  have support : ((initialLinkLabelSet M).card : ℝ) ≤ (M.definition71Rho : ℝ) := by
    exact_mod_cast original_support_le_rho M
  have family := initialLinkReplacement_card_le_rpow
    (V := Equation571InitialVertex (initialLinkLabelSet M))
    |Real.log D.eps| constant (M.definition71Rho : ℝ) logOne constantNonnegative
    (by simpa only [Equation571InitialVertex, Fintype.card_coe] using support) rhoBound
  have farCost : (2 : ℝ) ^ (initialLinkLabelSet M).card ≤
      |Real.log D.eps| ^ (M.definition71Rho : ℝ) := by
    calc
      _ ≤ |Real.log D.eps| ^ (initialLinkLabelSet M).card :=
        pow_le_pow_left₀ (by norm_num) logLarge _
      _ = |Real.log D.eps| ^ ((initialLinkLabelSet M).card : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le logOne support
  have perCandidate (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
      ((q1217ActualJointSplitting M lowest A candidate D T).numCases : ℝ) ≤
        (2 : ℝ) ^ T.start.card * |Real.log D.eps| ^ (M.definition71Rho : ℝ) := by
    have original : ((q1217ActualJointSplitting M lowest A candidate D T).numCases : ℝ) ≤
        (2 : ℝ) ^ (T.start.card + (initialLinkLabelSet M).card) := by
      exact_mod_cast q1217_actual_joint_splitting_cost M lowest A candidate D T
    rw [pow_add] at original
    exact original.trans (mul_le_mul_of_nonneg_left farCost (by positivity))
  calc
    _ ≤ ∑ _candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
        (2 : ℝ) ^ T.start.card * |Real.log D.eps| ^ (M.definition71Rho : ℝ) :=
      Finset.sum_le_sum (fun candidate _ => perCandidate candidate)
    _ = (Fintype.card (InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) : ℝ) *
        ((2 : ℝ) ^ T.start.card * |Real.log D.eps| ^ (M.definition71Rho : ℝ)) := by simp
    _ ≤ |Real.log D.eps| ^ (2 * constant * (M.definition71Rho : ℝ)) *
        ((2 : ℝ) ^ T.start.card * |Real.log D.eps| ^ (M.definition71Rho : ℝ)) :=
      mul_le_mul_of_nonneg_right family (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add logPositive]
      congr 2
      ring

end Boltzmann.HardSphere
