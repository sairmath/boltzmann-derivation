module

public import Boltzmann.Estimates.ActualDescendantGaussianProduct
public import Boltzmann.Molecule.ActualOriginalProjectedClockBound

/-!
# A common explicit prefactor for the rooted part of Proposition9.8

Locked arXiv:2408.07818v3, printed90--92, Proposition9.8 proof part1.
The same explicit B is chosen before both the velocity assignment and the
omitted atom set. It combines the already proved scaled Gaussian product
with the volume of the literal original projected clock domain.

Write CT for the product of the original descendant counts. The velocity
prefactor is B = CT^(5/6) * (C/sqrt(gamma))^atomCount, where C is the
explicit universal constant from the Gaussian estimate. Since CT >= 1,
the remaining factor CT^(5/6)/CT in the projected-volume product is at
most one. The exact factorial loss and the exact power of tau are retained.

The original single layer and the hypothesis that every atom descends
from the displayed root remain explicit. Velocities obey the literal
local energy equalities on the original branch slots. All original bottom
ends, including isolated empty ends, remain in the Gaussian energy sum.
No velocity cutoff, source law, new assumed product bound, marginal in
place of the projection, forest reduction, multilayer theorem or physical
Delta identification is introduced. This is the rooted case only.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRootedProposition98

open Classical MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- One explicitly specified prefactor works simultaneously for every
dimension and original energy-conserving velocity assignment and every
literal omitted atom set. The clock estimate retains its factorial loss. -/
theorem exists_common_velocity_projected_clock_prefactor
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let CT := ∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)
    ∃ B : ℝ,
      B = CT ^ (5 / 6 : ℝ) * (C / Real.sqrt gamma) ^ M.atomCount ∧
      1 ≤ B ∧
      (∀ {d : ℕ} (velocity : M.Edge → Velocity d),
        (∀ atom : M.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∏ atom : M.Atom,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          B * Real.exp (gamma * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
      ∀ omitted : Finset M.Atom,
        let k := (M.descendantsOf root ∩ omitted).card
        ENNReal.ofReal B *
            volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
          ENNReal.ofReal ((C / Real.sqrt gamma) ^ M.atomCount *
            (tau.1 : ℝ) ^ (M.atomCount - k) * (M.atomCount.factorial : ℝ) /
              ((M.atomCount - k).factorial : ℝ)) := by
  classical
  dsimp only
  let c : ℝ := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C : ℝ := c * Real.exp (2 * c ^ 3)
  let CT : ℝ := ∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)
  let scale : ℝ := (C / Real.sqrt gamma) ^ M.atomCount
  let B : ℝ := CT ^ (5 / 6 : ℝ) * scale
  have prefactorOne : 1 ≤ B :=
    ActualDescendantGaussianProduct.one_le_scaled_descendant_gaussian_prefactor
      M gammaPositive gammaLeOne
  refine ⟨B, rfl, prefactorOne, ?_, ?_⟩
  · intro d velocity localEnergy
    exact ActualDescendantGaussianProduct.velocity_product_le_descendant_product_scaled_gaussian
      M hpath acyclic oneParent presentations velocity localEnergy gammaPositive gammaLeOne
  · intro omitted
    let k := (M.descendantsOf root ∩ omitted).card
    change ENNReal.ofReal B *
        volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
      ENNReal.ofReal (scale * (tau.1 : ℝ) ^ (M.atomCount - k) *
        (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ))
    have atomCard : Fintype.card M.Atom = M.atomCount := by
      simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
    have productOne : 1 ≤ CT := by
      apply Finset.one_le_prod₀
      intro atom _
      exact_mod_cast ActualAncestorWeightSummability.one_le_descendant_count M atom
    have productPositive : 0 < CT := lt_of_lt_of_le zero_lt_one productOne
    have ratioLeOne : CT ^ (5 / 6 : ℝ) / CT ≤ 1 := by
      apply (div_le_one productPositive).mpr
      exact Real.rpow_le_self_of_one_le productOne (by norm_num)
    have cNonnegative : 0 ≤ c := by
      dsimp only [c]
      linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
    have constantNonnegative : 0 ≤ C :=
      mul_nonneg cNonnegative (Real.exp_pos _).le
    have scaleNonnegative : 0 ≤ scale :=
      pow_nonneg (div_nonneg constantNonnegative (Real.sqrt_nonneg gamma)) _
    have remainingNonnegative :
        0 ≤ scale * (tau.1 : ℝ) ^ (M.atomCount - k) *
          (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ) := by
      positivity
    have originalVolume :=
      ActualOriginalProjectedClockBound.volume_projectedDomain_le_descendant_factorial_quotient
        M acyclic oneParent layers tau root allDescendants layer singleLayer omitted
    have clockBound :
        volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
          ENNReal.ofReal ((tau.1 : ℝ) ^ (M.atomCount - k) / CT *
            (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ)) := by
      simpa only [CT, k, allDescendants, Finset.univ_inter, atomCard] using originalVolume
    have scalarBound :
        B * ((tau.1 : ℝ) ^ (M.atomCount - k) / CT *
          (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ)) ≤
        scale * (tau.1 : ℝ) ^ (M.atomCount - k) *
          (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ) := by
      calc
        _ = (CT ^ (5 / 6 : ℝ) / CT) *
            (scale * (tau.1 : ℝ) ^ (M.atomCount - k) *
              (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ)) := by
          dsimp only [B]
          ring
        _ ≤ 1 * (scale * (tau.1 : ℝ) ^ (M.atomCount - k) *
            (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right ratioLeOne remainingNonnegative
        _ = _ := one_mul _
    calc
      _ ≤ ENNReal.ofReal B *
          ENNReal.ofReal ((tau.1 : ℝ) ^ (M.atomCount - k) / CT *
            (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ)) :=
        mul_le_mul_right clockBound (ENNReal.ofReal B)
      _ = ENNReal.ofReal (B * ((tau.1 : ℝ) ^ (M.atomCount - k) / CT *
          (M.atomCount.factorial : ℝ) / ((M.atomCount - k).factorial : ℝ))) :=
        (ENNReal.ofReal_mul (zero_le_one.trans prefactorOne)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal scalarBound

end

end Boltzmann.Molecule.ActualRootedProposition98
