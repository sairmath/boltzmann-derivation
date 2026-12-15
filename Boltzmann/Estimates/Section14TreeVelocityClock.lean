module

public import Boltzmann.Estimates.Section14MaxwellianBalance
public import Boltzmann.Estimates.ActualDescendantGaussianProduct
public import Boltzmann.Molecule.ActualOriginalRootClockVolume
public import Boltzmann.Molecule.ActualForestRootedBlocks
public import Boltzmann.Molecule.Cutting.ToyComponents

/-!
# Proposition 14.3: original descendant-tree velocity and clock factors

For an original bond forest whose atoms all descend from the root, parent
uniqueness is derived from the existing forest theorem. The actual joint
source supplies local energy, so the existing Proposition 9.8 Gaussian
estimate applies with the exact loss beta/(40L) in (14.9).

The same explicit prefactor is combined with the exact volume of the
original strict time domain, cancelling its descendant-count denominator.
This is the velocity/clock step of part 3, not the remaining top-to-bottom
phase integral or the Bol norm estimate (14.8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private theorem layer_clock_scale_le
    {L : ℕ} (positiveLayers : 0 < L) {beta T : ℝ} (betaPositive : 0 < beta)
    (tau : PositiveLayerWidth) (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T) :
    (tau.1 : ℝ) / Real.sqrt (beta / (40 * (L : ℝ))) ≤
      Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ) := by
  have layersPositive : (0 : ℝ) < L := Nat.cast_pos.mpr positiveLayers
  have timeNonnegative : 0 ≤ T :=
    (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)).trans timeBudget
  have inside : (tau.1 : ℝ) ^ 2 / (beta / (40 * (L : ℝ))) ≤
      (40 * T / beta) * (tau.1 : ℝ) := by
    calc
      _ = (40 / beta) * (tau.1 : ℝ) * ((L : ℝ) * (tau.1 : ℝ)) := by
        field_simp
      _ ≤ (40 / beta) * (tau.1 : ℝ) * T :=
        mul_le_mul_of_nonneg_left timeBudget (by positivity)
      _ = _ := by ring
  calc
    _ = Real.sqrt ((tau.1 : ℝ) ^ 2 / (beta / (40 * (L : ℝ)))) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg _)]
    _ ≤ Real.sqrt ((40 * T / beta) * (tau.1 : ℝ)) := Real.sqrt_le_sqrt inside
    _ = _ := Real.sqrt_mul (by positivity) _

/-- In an original descendant tree each child has at most one parent.
This is derived from the literal forest, not imposed as an extra analytic
input to the Proposition 14.3 estimate. -/
theorem section14_descendant_tree_oneParent
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    {child first second : M.Atom}
    (firstParent : M.Parent first child) (secondParent : M.Parent second child) :
    first = second := by
  have connected : (M.bondSimpleGraph Finset.univ).Preconnected := by
    rw [← allDescendants]
    exact M.toy_descendantsOf_preconnected root
  have member (atom : M.Atom) : atom ∈ M.descendantsIn Finset.univ root := by
    apply (M.toy_mem_descendantsIn_iff Finset.univ root atom).mpr
    refine ⟨Finset.mem_univ _, (M.mem_descendantsOf root atom).mp ?_⟩
    rw [allDescendants]
    exact Finset.mem_univ _
  have unique : ∀ {child first second : M.AtomIn (M.descendantsIn Finset.univ root)},
      M.Parent first.1 child.1 → M.Parent second.1 child.1 → first = second :=
    (ActualForestRootedBlocks.descendantsIn_nonempty_preconnected_oneParent
      M acyclic forest Finset.univ connected root (Finset.mem_univ _)).2.2
  exact congrArg Subtype.val
    (unique (child := ⟨child, member child⟩) (first := ⟨first, member first⟩)
      (second := ⟨second, member second⟩) firstParent secondParent)

/-- One exact prefactor controls the actual source's velocity factors and
the original whole time domain. Its parameters are the printed layer loss;
no source energy, product estimate or clock-volume bound is supplied. -/
theorem section14_exists_actual_tree_velocity_clock_prefactor
    {M : RawIncidence} {d L : ℕ}
    (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer)
    (epsilon : ℝ) :
    let gamma := beta / (40 * (L : ℝ))
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let CT := ∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)
    ∃ B : ℝ,
      B = CT ^ (5 / 6 : ℝ) * (C / Real.sqrt gamma) ^ M.atomCount ∧
      1 ≤ B ∧
      (∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d)
          presentations epsilon,
        (∏ atom : M.Atom,
          (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
            (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
          B * Real.exp (gamma *
            ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ∧
      ENNReal.ofReal B *
          definition73RealAtomTimeLebesgueVolume M
            (definition73RealAssociatedTimeDomain layers tau) ≤
        ENNReal.ofReal
          ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.atomCount) := by
  dsimp only
  let gamma : ℝ := beta / (40 * (L : ℝ))
  let c : ℝ := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C : ℝ := c * Real.exp (2 * c ^ 3)
  let CT : ℝ := ∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)
  let scale : ℝ := (C / Real.sqrt gamma) ^ M.atomCount
  let B : ℝ := CT ^ (5 / 6 : ℝ) * scale
  have layersPositive : (0 : ℝ) < L := Nat.cast_pos.mpr positiveLayers
  have gammaPositive : 0 < gamma := div_pos betaPositive (by positivity)
  have gammaLeOne : gamma ≤ 1 := (div_le_one (by positivity)).mpr largeLayers
  have oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second :=
    section14_descendant_tree_oneParent M acyclic forest root allDescendants
  have prefactorOne : 1 ≤ B :=
    ActualDescendantGaussianProduct.one_le_scaled_descendant_gaussian_prefactor
      M gammaPositive gammaLeOne
  refine ⟨B, rfl, prefactorOne, ?_, ?_⟩
  · filter_upwards [ActualRegularLocalEnergy.ae_scheduledRegularJointMeasure_local_energy
      schedule path presentations epsilon] with state energy
    exact ActualDescendantGaussianProduct.velocity_product_le_descendant_product_scaled_gaussian
      M path acyclic oneParent presentations (fun edge => (state.1 edge).2)
        energy gammaPositive gammaLeOne
  · have atomCard : Fintype.card M.Atom = M.atomCount := by
      simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
    have productOne : 1 ≤ CT := by
      apply Finset.one_le_prod₀
      intro atom _
      exact_mod_cast ActualAncestorWeightSummability.one_le_descendant_count M atom
    have ratioLeOne : CT ^ (5 / 6 : ℝ) / CT ≤ 1 := by
      apply (div_le_one (lt_of_lt_of_le zero_lt_one productOne)).mpr
      exact Real.rpow_le_self_of_one_le productOne (by norm_num)
    have cNonnegative : 0 ≤ c := by
      dsimp only [c]
      linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
    have scaleNonnegative : 0 ≤ scale :=
      pow_nonneg (div_nonneg (mul_nonneg cNonnegative (Real.exp_pos _).le)
        (Real.sqrt_nonneg _)) _
    have scalar : B * ((tau.1 : ℝ) ^ M.atomCount / CT) ≤
        (C / Real.sqrt gamma * (tau.1 : ℝ)) ^ M.atomCount := by
      calc
        _ = (CT ^ (5 / 6 : ℝ) / CT) *
            (scale * (tau.1 : ℝ) ^ M.atomCount) := by dsimp only [B]; ring
        _ ≤ 1 * (scale * (tau.1 : ℝ) ^ M.atomCount) :=
          mul_le_mul_of_nonneg_right ratioLeOne
            (mul_nonneg scaleNonnegative (pow_nonneg (NNReal.coe_nonneg _) _))
        _ = _ := by rw [one_mul, mul_pow]
    have constantNonnegative : 0 ≤ C := mul_nonneg cNonnegative (Real.exp_pos _).le
    have scaleBound : C / Real.sqrt gamma * (tau.1 : ℝ) ≤
        C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ) := by
      calc
        _ = C * ((tau.1 : ℝ) / Real.sqrt gamma) := by ring
        _ ≤ C * (Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (layer_clock_scale_le positiveLayers betaPositive tau timeBudget) constantNonnegative
        _ = _ := by ring
    rw [ActualOriginalRootClockVolume.volume_realAssociatedTimeDomain_eq_descendant_count_quotient
      M acyclic oneParent layers tau root allDescendants layer singleLayer, atomCard,
      ← ENNReal.ofReal_mul (zero_le_one.trans prefactorOne)]
    exact ENNReal.ofReal_le_ofReal (scalar.trans
      (pow_le_pow_left₀ (mul_nonneg
        (div_nonneg constantNonnegative (Real.sqrt_nonneg _)) (NNReal.coe_nonneg _))
        scaleBound _))

end

end Boltzmann.Molecule
