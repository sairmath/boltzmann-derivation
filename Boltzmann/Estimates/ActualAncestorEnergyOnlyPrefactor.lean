module

public import Boltzmann.Estimates.ActualOutgoingDescendantProduct
public import Boltzmann.Estimates.ActualAncestorGaussianProduct
public import Boltzmann.Molecule.ActualOriginalAncestorClockBounds
public import Boltzmann.Estimates.ActualRootedProposition98
public import Boltzmann.Estimates.ProjectedClockLogLoss
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance

/-!
# Energy-only ancestor products and common paper clock prefactors

Locked arXiv:2408.07818v3, printed90--93, equations(9.83)--(9.85),
(9.90)--(9.91) and the upside-down-tree discussion. The outgoing
descendant Gaussian theorem is applied to the literal reversed incidence.
Its outgoing pair is the ORIGINAL incoming pair, so only local ENERGY
conservation is needed. No momentum premise or reversed-source law enters.

The same explicit B is chosen before all dimensions, velocity assignments,
omitted sets and real loss parameters. The ancestor-count product CT is
at least one, hence CT^(5/6)/CT <= 1 cancels its contribution to the
projected clock estimate. We keep the exact factorial loss as well as its
consequence under the explicit actual count and inverse-width bounds
N <= L^K and tau^(-1) <= L. The exponent (K+1)*|omitted| is real, with no
integer rounding. The last endpoint supplies the same log-loss consequence
for the already proved rooted, bottom-energy common prefactor.

These are original one-root, one-layer results. Projection means the
literal image of the original time domain, never a fixed omitted fiber.
The reversed Gaussian initially uses original TOP energy; the proved
whole-end energy balance converts it to ORIGINAL BOTTOM energy on the
same velocity assignment, with no momentum premise. General forests,
recollision losses, multilayer assembly and physical Delta remain outside
this file; the structural count/width bounds remain explicit premises.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAncestorEnergyOnlyPrefactor

open Classical MeasureTheory
open ActualClockOrientationReversal ActualReverseBranchEnergy
open scoped BigOperators ENNReal

noncomputable section

private theorem gaussian_scale_nonnegative (gamma : ℝ) :
    0 ≤ ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
      Real.exp (2 * (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ 3)) /
        Real.sqrt gamma := by
  have cNonnegative : 0 ≤ 4 + ActualAncestorWeightSummability.ancestorWeightConstant := by
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  exact div_nonneg (mul_nonneg cNonnegative (Real.exp_pos _).le) (Real.sqrt_nonneg _)

private theorem scaled_factorial_loss
    (scale : ℝ) (scaleNonnegative : 0 ≤ scale)
    (N k : ℕ) (bounded : k ≤ N) (tau L K : ℝ)
    (tauPositive : 0 < tau) (oneLeL : 1 ≤ L) (exponentNonnegative : 0 ≤ K)
    (countBound : (N : ℝ) ≤ L ^ K) (inverseWidthBound : tau⁻¹ ≤ L) :
    scale ^ N * tau ^ (N - k) * (N.factorial : ℝ) / ((N - k).factorial : ℝ) ≤
      (scale * tau) ^ N * L ^ ((K + 1) * (k : ℝ)) := by
  have loss := ProjectedClockLogLoss.width_factorial_ratio_le_real_power_loss
    N k bounded tau L K tauPositive oneLeL exponentNonnegative countBound inverseWidthBound
  calc
    _ = scale ^ N *
        (tau ^ (N - k) * (N.factorial : ℝ) / ((N - k).factorial : ℝ)) := by ring
    _ ≤ scale ^ N * (tau ^ N * L ^ ((K + 1) * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left loss (pow_nonneg scaleNonnegative N)
    _ = _ := by rw [mul_pow]; ring

/-- The original incoming ancestor Gaussian bound requires energy only.
Reversed outgoing slots are the original incoming slots, without invoking
momentum or identifying relative speeds across an original atom. -/
theorem incoming_product_le_ancestor_scaled_gaussian_of_energy
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (C / Real.sqrt gamma) ^ M.atomCount *
          Real.exp (gamma * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  classical
  let reversed : M.toyReverse.Definition73AtomBranchPresentationFamily :=
    fun atom => reversePresentation (presentations atom)
  have reversedEnergy : ∀ atom : M.toyReverse.Atom,
      ‖velocity ((reversed atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((reversed atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((reversed atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((reversed atom).topEdgeAtSlot 1)‖ ^ 2 := by
    intro atom
    change ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 =
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2
    exact (localEnergy atom).symm
  have gaussian := ActualOutgoingDescendantProduct.outgoing_velocity_product_le_descendant_product_scaled_gaussian
    M.toyReverse (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic acyclic)
    (oneParent_toyReverse_of_oneChild M oneChild) reversed velocity reversedEnergy
    gammaPositive gammaLeOne
  dsimp only at gaussian ⊢
  change (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
    (∏ atom : M.Atom, ((M.toyReverse.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
      (((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
        Real.exp (2 * (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ 3)) /
          Real.sqrt gamma) ^ M.atomCount *
      Real.exp (gamma * ∑ edge ∈ M.toyReverse.bottomEndEdges, ‖velocity edge‖ ^ 2) at gaussian
  have endEnergy := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    M hpath presentations velocity localEnergy
  simpa only [descendantsOf_toyReverse_eq_ancestorsOf,
    RawIncidence.toyReverse_bottomEndEdges, endEnergy] using gaussian

/-- A single explicit B, independent of velocities and omitted sets,
satisfies the energy-only ancestor Gaussian, the exact projected factorial
bound and its real-exponent paper loss under the stated count/width bounds. -/
theorem exists_common_ancestor_velocity_projected_clock_prefactor
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (root : M.Atom) (allAncestors : M.ancestorsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let CT := ∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)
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
      (∀ omitted : Finset M.Atom,
        ENNReal.ofReal B *
            volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
          ENNReal.ofReal ((C / Real.sqrt gamma) ^ M.atomCount *
            (tau.1 : ℝ) ^ (M.atomCount - omitted.card) * (M.atomCount.factorial : ℝ) /
              ((M.atomCount - omitted.card).factorial : ℝ))) ∧
      ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
        (M.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
        ∀ omitted : Finset M.Atom,
          ENNReal.ofReal B *
              volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
            ENNReal.ofReal ((C / Real.sqrt gamma * (tau.1 : ℝ)) ^ M.atomCount *
              L ^ ((K + 1) * (omitted.card : ℝ))) := by
  classical
  dsimp only
  let c : ℝ := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C : ℝ := c * Real.exp (2 * c ^ 3)
  let CT : ℝ := ∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)
  let scale : ℝ := (C / Real.sqrt gamma) ^ M.atomCount
  let B : ℝ := CT ^ (5 / 6 : ℝ) * scale
  have prefactorOne : 1 ≤ B :=
    ActualAncestorGaussianProduct.one_le_scaled_ancestor_gaussian_prefactor
      M gammaPositive gammaLeOne
  have atomCard : Fintype.card M.Atom = M.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
  have productOne : 1 ≤ CT := by
    apply Finset.one_le_prod₀
    intro atom _
    have countOne : 1 ≤ (M.ancestorsOf atom).card := by
      simpa only [descendantsOf_toyReverse_eq_ancestorsOf] using
        ActualAncestorWeightSummability.one_le_descendant_count M.toyReverse atom
    exact_mod_cast countOne
  have productPositive : 0 < CT := lt_of_lt_of_le zero_lt_one productOne
  have ratioLeOne : CT ^ (5 / 6 : ℝ) / CT ≤ 1 := by
    apply (div_le_one productPositive).mpr
    exact Real.rpow_le_self_of_one_le productOne (by norm_num)
  have baseNonnegative : 0 ≤ C / Real.sqrt gamma := gaussian_scale_nonnegative gamma
  have scaleNonnegative : 0 ≤ scale := pow_nonneg baseNonnegative _
  have exactClock (omitted : Finset M.Atom) :
      ENNReal.ofReal B *
          volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
        ENNReal.ofReal (scale * (tau.1 : ℝ) ^ (M.atomCount - omitted.card) *
          (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ)) := by
    have originalVolume :=
      ActualOriginalAncestorClockBounds.volume_projectedDomain_le_ancestor_factorial_quotient
        M acyclic oneChild layers tau root allAncestors layer singleLayer omitted
    have clockBound :
        volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
          ENNReal.ofReal ((tau.1 : ℝ) ^ (M.atomCount - omitted.card) / CT *
            (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ)) := by
      simpa only [CT, atomCard] using originalVolume
    have remainingNonnegative : 0 ≤ scale * (tau.1 : ℝ) ^ (M.atomCount - omitted.card) *
        (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ) := by
      positivity
    have scalarBound :
        B * ((tau.1 : ℝ) ^ (M.atomCount - omitted.card) / CT *
          (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ)) ≤
        scale * (tau.1 : ℝ) ^ (M.atomCount - omitted.card) *
          (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ) := by
      calc
        _ = (CT ^ (5 / 6 : ℝ) / CT) *
            (scale * (tau.1 : ℝ) ^ (M.atomCount - omitted.card) *
              (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ)) := by
          dsimp only [B]
          ring
        _ ≤ 1 * (scale * (tau.1 : ℝ) ^ (M.atomCount - omitted.card) *
            (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right ratioLeOne remainingNonnegative
        _ = _ := one_mul _
    calc
      _ ≤ ENNReal.ofReal B *
          ENNReal.ofReal ((tau.1 : ℝ) ^ (M.atomCount - omitted.card) / CT *
            (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ)) :=
        mul_le_mul_right clockBound (ENNReal.ofReal B)
      _ = ENNReal.ofReal (B * ((tau.1 : ℝ) ^ (M.atomCount - omitted.card) / CT *
          (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ))) :=
        (ENNReal.ofReal_mul (zero_le_one.trans prefactorOne)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal scalarBound
  refine ⟨B, rfl, prefactorOne, ?_, exactClock, ?_⟩
  · intro d velocity localEnergy
    exact incoming_product_le_ancestor_scaled_gaussian_of_energy
      M hpath acyclic oneChild presentations velocity localEnergy gammaPositive gammaLeOne
  · intro L K oneLeL exponentNonnegative countBound inverseWidthBound omitted
    have bounded : omitted.card ≤ M.atomCount := by
      simpa only [atomCard] using (Finset.card_le_univ omitted)
    have widthPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
    exact (exactClock omitted).trans (ENNReal.ofReal_le_ofReal
      (scaled_factorial_loss (C / Real.sqrt gamma) baseNonnegative
        M.atomCount omitted.card bounded (tau.1 : ℝ) L K widthPositive oneLeL
        exponentNonnegative countBound inverseWidthBound))

/-- The rooted paper loss follows from its already proved SAME B and the
same scalar factorial estimate. B is still chosen before L, K, velocities
and omitted sets; no count or inverse-width bound is hidden in the witness. -/
theorem exists_common_rooted_velocity_projected_clock_real_power_prefactor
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
      ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
        (M.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
        ∀ omitted : Finset M.Atom,
          ENNReal.ofReal B *
              volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
            ENNReal.ofReal ((C / Real.sqrt gamma * (tau.1 : ℝ)) ^ M.atomCount *
              L ^ ((K + 1) * (omitted.card : ℝ))) := by
  classical
  dsimp only
  let c : ℝ := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C : ℝ := c * Real.exp (2 * c ^ 3)
  obtain ⟨B, formula, prefactorOne, velocityBound, clockBound⟩ :=
    ActualRootedProposition98.exists_common_velocity_projected_clock_prefactor
      M hpath acyclic oneParent presentations layers tau root allDescendants layer singleLayer
      gammaPositive gammaLeOne
  refine ⟨B, formula, prefactorOne, velocityBound, ?_⟩
  intro L K oneLeL exponentNonnegative countBound inverseWidthBound omitted
  have atomCard : Fintype.card M.Atom = M.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
  have bounded : omitted.card ≤ M.atomCount := by
    simpa only [atomCard] using (Finset.card_le_univ omitted)
  have widthPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have baseNonnegative : 0 ≤ C / Real.sqrt gamma := gaussian_scale_nonnegative gamma
  have exactClock : ENNReal.ofReal B *
        volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
      ENNReal.ofReal ((C / Real.sqrt gamma) ^ M.atomCount *
        (tau.1 : ℝ) ^ (M.atomCount - omitted.card) *
        (M.atomCount.factorial : ℝ) / ((M.atomCount - omitted.card).factorial : ℝ)) := by
    simpa only [allDescendants, Finset.univ_inter] using clockBound omitted
  exact exactClock.trans (ENNReal.ofReal_le_ofReal
    (scaled_factorial_loss (C / Real.sqrt gamma) baseNonnegative
      M.atomCount omitted.card bounded (tau.1 : ℝ) L K widthPositive oneLeL
      exponentNonnegative countBound inverseWidthBound))

end

end Boltzmann.Molecule.ActualAncestorEnergyOnlyPrefactor
