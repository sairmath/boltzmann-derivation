module

public import Boltzmann.Estimates.Section14OriginalTreeTopEnergy
public import Boltzmann.Estimates.Section14TreeVelocityClock

/-!
# Proposition 14.3: actual fixed-root Gaussian and whole-clock reduction

The existing retained kernel has the literal atom-indexed free-top formula
from (14.7). On each of its actual backward fibers, original local contact
energy and (14.9) absorb the full velocity product into the Gaussian on
those free tops. The SAME prefactor is controlled by the original whole
strict clock volume. The remaining phase/surface integration and spatial
Bol-norm decomposition are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped BigOperators ENNReal

noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)

/-- The EXISTING retained kernel integrates precisely one actual free top
per original atom, for EVERY supplied root phase and measurable test. -/
theorem section14_lintegral_originalTree_retained {d : ℕ}
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (z : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule B.wellFormed.linePathWellFormed
      presentations epsilon (fun _ => z)) =
      ∫⁻ free : M.data.incidence.Atom → PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule B.wellFormed.linePathWellFormed presentations epsilon
          (M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free) := by
  dsimp only
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let path := B.wellFormed.linePathWellFormed
  let integrand := fun other : ComplementTopPhase d path => ∫⁻ state, Q state
    ∂backwardRegularStateKernel schedule path presentations epsilon ((topSplit path).symm ((fun _ => z), other))
  have measurableIntegrand : Measurable integrand :=
    hQ.lintegral_kernel.comp ((topSplit path).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  have chart := M.measurePreserving_section14OriginalTreeFreeTopPhaseEquiv
    uniqueRoot connected hasAtom allDescendants rhoZero d
  exact (lintegral_retainedFixedTopKernel schedule path presentations epsilon (fun _ => z) hQ).trans
    (chart.lintegral_comp measurableIntegrand).symm

/-- At every actual root and free-top tuple, the velocity product times
the input Maxwellian and root weight is bounded by one prefactor times
exactly the free-top Gaussian. Multiplication by the ORIGINAL whole clock
volume gives the paper's square-root-tau power with the same prefactor. -/
theorem section14_originalTree_gaussian_clock_reduction {d L : ℕ}
    (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (positiveEpsilon : 0 < epsilon) (previous : ℕ) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    ∃ P : ℝ, 1 ≤ P ∧
      (∀ (z : PhasePoint d) (free : M.data.incidence.Atom → PhasePoint d),
        ∀ᵐ state ∂backwardRegularStateKernel schedule B.wellFormed.linePathWellFormed presentations epsilon
          (M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free),
        (∏ atom : B.data.incidence.Atom,
          (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
            (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) *
          Real.exp (-(Boltzmann.layerBeta L beta previous) *
              (∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
            section14IntermediateBeta L beta previous * ‖z.2‖ ^ 2) ≤
          P * Real.exp (-(section14IntermediateBeta L beta previous) *
            ∑ atom : M.data.incidence.Atom, ‖(free atom).2‖ ^ 2)) ∧
      ENNReal.ofReal P * definition73RealAtomTimeLebesgueVolume B.data.incidence
        (definition73RealAssociatedTimeDomain B.data.layers tau) ≤
        ENNReal.ofReal ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) := by
  dsimp only
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let path := B.wellFormed.linePathWellFormed
  let root := M.section14RootAtom uniqueRoot connected hasAtom
  have descendants := M.section14RootBoundary_allDescendants uniqueRoot connected hasAtom root allDescendants
  have forest := M.section14RootBoundary_forest uniqueRoot connected hasAtom
    (M.data.incidence.section14_descendantTree_forest M.wellFormed.linePathWellFormed root allDescendants rhoZero)
  have oneParent : ∀ {child first second : B.data.incidence.Atom},
      B.data.incidence.Parent first child → B.data.incidence.Parent second child → first = second :=
    section14_descendant_tree_oneParent B.data.incidence
      B.wellFormed.parentAcyclic forest root descendants
  obtain ⟨P, formula, one, _, clock⟩ := section14_exists_actual_tree_velocity_clock_prefactor
    (d := d) positiveLayers betaPositive largeLayers schedule path B.wellFormed.parentAcyclic forest
    presentations B.data.layers tau timeBudget root descendants layer singleLayer epsilon
  refine ⟨P, one, ?_, clock⟩
  intro z free
  have gammaPositive : 0 < beta / (40 * (L : ℝ)) :=
    div_pos betaPositive (mul_pos (by norm_num) (Nat.cast_pos.mpr positiveLayers))
  have gammaLeOne : beta / (40 * (L : ℝ)) ≤ 1 :=
    (div_le_one (mul_pos (by norm_num) (Nat.cast_pos.mpr positiveLayers))).mpr largeLayers
  filter_upwards [M.section14_ae_backward_originalTree_equation149 uniqueRoot connected hasAtom
    allDescendants rhoZero positiveLayers schedule presentations positiveEpsilon beta previous z free,
    FixedTopContactSupport.backwardRegularStateKernel_ae_contact schedule path presentations positiveEpsilon
      (M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free)]
    with state identity contact
  have velocity := ActualDescendantGaussianProduct.velocity_product_le_descendant_product_scaled_gaussian
    B.data.incidence path B.wellFormed.parentAcyclic oneParent presentations (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (contact atom)) gammaPositive gammaLeOne
  have velocityP : (∏ atom : B.data.incidence.Atom,
      (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
        (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
      P * Real.exp (beta / (40 * (L : ℝ)) *
        ∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) := by
    rw [formula]
    exact velocity
  calc
    _ ≤ (P * Real.exp (beta / (40 * (L : ℝ)) *
        ∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
      Real.exp (-(Boltzmann.layerBeta L beta previous) *
          (∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
        section14IntermediateBeta L beta previous * ‖z.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_right velocityP (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      linarith [identity]

end

end Boltzmann.Molecule.LabeledMolecule
