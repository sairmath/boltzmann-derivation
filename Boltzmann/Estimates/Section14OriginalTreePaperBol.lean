module

public import Boltzmann.Estimates.Section14PaperSpatialFactor

/-!
# Proposition 14.3: the original logarithmic tree estimate

Combine the actual cutoff-free retained integral with the explicit
small-epsilon absorption from Definition 1.6. The exponential constant
depends only on dimension, beta and the final-time budget, not on L.
The threshold is chosen after L, exactly as in the paper's convention.
Physical IN identification from (14.2) is a separate statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators

noncomputable section

/-- A literal finite constant for the C^n factor in (14.8), independent
of the layer count, molecule, input functions and epsilon. -/
def section14PaperTreeConstant (d : ℕ) (T beta : ℝ) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  1 + ((2 : ℝ) ^ d * (Estimates.collisionLocalizationMass (9 * beta / 40) d).toReal) *
    (c * Real.exp (2 * c ^ 3) * Real.sqrt (160 * T / beta))

namespace LabeledMolecule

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

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence

include allDescendants rhoZero in
/-- The actual original tree estimate (14.8), with every input factor,
the original output weight and no velocity or spatial cutoff. The
explicit logarithmic power one suffices at the displayed threshold;
the C^n constant is independent of L. -/
theorem section14_originalTree_paper_bol_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (layerInRange : layer ≤ L)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (inRange : previous + 1 ≤ L)
    (smallEpsilon : epsilon ≤ Real.exp (-(max 1
      (2 * (10 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
        (Nat.factorial (d + 1) : ℝ) / (beta / (320 * (L : ℝ))) ^ (d + 1)))))
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ≥0∞)
    (finite : ∀ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤)
    (Q : State → ℝ≥0∞) (hQ : Measurable Q)
    (inputBound : ∀ state, Q state ≤ ∏ edge, h edge (state.1 edge.1))
    (wholeDomain : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau) :
    bolNorm (section14IntermediateBeta L beta previous)
      (M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon (tau.1 : ℝ) Q) ≤
      ENNReal.ofReal |Real.log epsilon| *
        ENNReal.ofReal ((section14PaperTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) *
          ∏ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let clockC := c * Real.exp (2 * c ^ 3) * Real.sqrt (160 * T / beta)
  let mass := Estimates.collisionLocalizationMass (9 * beta / 40) d
  let base := ENNReal.ofReal ((2 : ℝ) ^ d) * mass * ENNReal.ofReal (clockC * Real.sqrt (tau.1 : ℝ))
  have cNonnegative : 0 ≤ c := by dsimp only [c]; linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have clockNonnegative : 0 ≤ clockC := by dsimp only [clockC]; positivity
  have massFinite : mass ≠ ⊤ := Estimates.collisionLocalizationMass_ne_top (by positivity)
  have baseBound : base ≤ ENNReal.ofReal (section14PaperTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) := by
    dsimp only [base]
    rw [← ENNReal.ofReal_toReal massFinite,
      ← ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) ^ d by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) ^ d * mass.toReal by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change ((2 : ℝ) ^ d * mass.toReal) * (clockC * Real.sqrt (tau.1 : ℝ)) ≤
      (1 + ((2 : ℝ) ^ d * mass.toReal) * clockC) * Real.sqrt (tau.1 : ℝ)
    nlinarith [Real.sqrt_nonneg (tau.1 : ℝ)]
  have power : base ^ M.data.incidence.atomCount ≤
      ENNReal.ofReal ((section14PaperTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) := by
    rw [ENNReal.ofReal_pow (by unfold section14PaperTreeConstant; dsimp only; positivity)]
    exact pow_le_pow_left' baseBound _
  have actual := M.section14_originalTree_inputProduct_full_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget layer singleLayer he previous inRange
    (tau.1 : ℝ) h finite Q hQ inputBound wholeDomain
  have spatial := Estimates.section14_spatial_factor_le_paper_log positiveLayers layerInRange betaPositive tau timeBudget
    d M.data.incidence.atomCount he smallEpsilon
  refine actual.trans ((mul_le_mul_left spatial _).trans ?_)
  calc
    _ = ENNReal.ofReal |Real.log epsilon| * base ^ M.data.incidence.atomCount *
        ∏ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge) := by
      rw [ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_pow (show 0 ≤ (2 : ℝ) ^ d by positivity),
        ENNReal.ofReal_pow (show 0 ≤ clockC * Real.sqrt (tau.1 : ℝ) by positivity)]
      dsimp only [base, mass, clockC, c]
      rw [mul_pow, mul_pow]
      ac_rfl
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right power _) _

end LabeledMolecule

end

end Boltzmann.Molecule
