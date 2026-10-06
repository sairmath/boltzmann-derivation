module

public import Boltzmann.Estimates.Section14NormalizedInputDifference
public import Boltzmann.Estimates.Section14DiameterComparisonConstant
public import Boltzmann.Molecule.Section14TreeParticleCount

/-! # The epsilon-half rate for the actual original tree integrals in P14.5 -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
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
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "State" => Definition73AllEdgeRealAssociatedVariables d
  (MoleculeData.incidence (LabeledMolecule.data (M.section14RootBoundary uniqueRoot connected hasAtom)))

/-- The actual normalized retained integral minus the literal zero-tree
integral obeys epsilon^(1/2) C^n tau^(n/2), under n*epsilon<=1 and the
ordinary finite input/true-gradient norm. The original connected tree
supplies its n+1 inputs; no particle-count equality or target estimate is
assumed. Consumer: P14.5's leading-class comparison and P6.1/Theorem 1. -/
theorem section14_normalized_input_difference_half_rate
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (previous : ℕ) (inRange : previous+1 ≤ L) {epsilon : ℝ} (positive : 0 < epsilon)
    (smallDiameter : (M.data.incidence.atomCount : ℝ)*epsilon ≤ 1)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (R : ℝ≥0∞) (finite : R ≠ ⊤)
    (inputBound : bolNormReal (Boltzmann.layerBeta L beta previous) input ≤ R)
    (gradientBound : bolNormReal (Boltzmann.layerBeta L beta previous)
      (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≤ R)
    (time : ℝ) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
        (∫ state : State, if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
          ∀ atom, state.2 atom < time then ∏ edge : (B).data.incidence.BottomEnd, input (state.1 edge.val) else 0
          ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
            (fun _ => freeTransport (-(tau.val : ℝ)) phase)) -
      M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        tau time (fun _ => input) (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal (Real.sqrt epsilon *
        (section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ)) ^ M.data.incidence.atomCount) := by
  letI := hasAtom
  have atomPositive : 0 < M.data.incidence.atomCount := by
    simpa only [Identity.card] using Fintype.card_pos (α := M.data.incidence.Atom)
  have oneAtom : (1 : ℝ) ≤ (M.data.incidence.atomCount : ℝ) := by exact_mod_cast atomPositive
  have epsilonSmall : epsilon ≤ 1 := by nlinarith
  have bottomCount : Fintype.card (B).data.incidence.BottomEnd = M.data.incidence.atomCount+1 := by
    have count : Fintype.card (B).data.incidence.BottomEnd = (B).data.incidence.bottomEndEdges.card :=
      (@Fintype.card_congr (B).data.incidence.BottomEnd (↥(B).data.incidence.bottomEndEdges) _ _ (Equiv.refl _)).trans
        (Fintype.card_coe (B).data.incidence.bottomEndEdges)
    exact count.trans (((B).data.incidence.card_bottomEndEdges (B).wellFormed.lineEndWellFormed).trans
      ((show Fintype.card (B).data.incidence.Line = M.data.incidence.lineCount from Identity.card).trans
        (section14_tree_particle_count M (M.section14RootLine uniqueRoot) connected rhoZero)))
  let K := section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
  let Q := (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 2+2*((d : ℝ)+1)} : ℝ)*R.toReal
  have kNonnegative : 0 ≤ K := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [K]
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have qNonnegative : 0 ≤ Q := by dsimp only [Q]; positivity
  have raw := M.section14_normalized_input_difference_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange
    positive smallDiameter input measurable differentiable R finite inputBound gradientBound time
  rw [bottomCount] at raw
  apply raw.trans
  have prefactor := section14_diameter_prefactor_le_half_rate atomPositive positive.le epsilonSmall kNonnegative qNonnegative
  have convertNorm : ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 2+2*((d : ℝ)+1)} : ℝ≥0∞)*R) = ENNReal.ofReal Q := by
    dsimp only [Q]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal finite]
  rw [convertNorm, ← ENNReal.ofReal_pow qNonnegative]
  have countCast : ((M.data.incidence.atomCount+1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((M.data.incidence.atomCount : ℝ)+1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num)]
    simp
  rw [countCast]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (M.data.incidence.atomCount : ℝ)*epsilon),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((M.data.incidence.atomCount : ℝ)*epsilon)*K^M.data.incidence.atomCount),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((M.data.incidence.atomCount : ℝ)*epsilon)*K^M.data.incidence.atomCount*((M.data.incidence.atomCount : ℝ)+1))]
  apply (ENNReal.ofReal_le_ofReal prefactor).trans_eq
  congr 2
  congr 1
  dsimp only [section14DiameterTreeConstant,K,Q]
  ring

end
end Boltzmann.Molecule.LabeledMolecule
