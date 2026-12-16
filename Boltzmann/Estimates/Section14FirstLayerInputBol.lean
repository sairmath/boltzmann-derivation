module

public import Boltzmann.Estimates.Section14FirstLayerSpatialFactor

/-!
# Proposition 14.4: the uniform first-layer input-product estimate

The original retained integral in the paper's first-layer time frame has
C(d,T,beta)^n tau^(n/2) times the input Bol norms, without a logarithmic
factor or a small-diameter condition. This uniform positive-diameter
estimate will pass to the explicit zero-radius surface expression.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators

noncomputable section

/-- A literal finite constant for the no-log C^n factor in (14.19), independent
of the layer count, molecule, input functions and epsilon. -/
def section14FirstLayerTreeConstant (d : ℕ) (T beta : ℝ) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  1 + (Estimates.section14FirstLayerSpatialConstant d T beta * (Estimates.collisionLocalizationMass (9 * beta / 40) d).toReal) *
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
/-- The actual original retained integral in the first-layer time frame
has the uniform no-log bound used to establish (14.19). Every original
input remains, and no bound or convergence of the result is assumed. -/
theorem section14_originalTree_firstLayer_bol_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = 1)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (inRange : previous + 1 ≤ L)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ≥0∞)
    (finite : ∀ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤)
    (Q : State → ℝ≥0∞) (hQ : Measurable Q)
    (inputBound : ∀ state, Q state ≤ ∏ edge, h edge (state.1 edge.1))
    (wholeDomain : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau) :
    bolNorm (section14IntermediateBeta L beta previous)
      (M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon (tau.1 : ℝ) Q) ≤
      ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) *
          ∏ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let clockC := c * Real.exp (2 * c ^ 3) * Real.sqrt (160 * T / beta)
  let mass := Estimates.collisionLocalizationMass (9 * beta / 40) d
  let base := ENNReal.ofReal (Estimates.section14FirstLayerSpatialConstant d T beta) * mass * ENNReal.ofReal (clockC * Real.sqrt (tau.1 : ℝ))
  have spatialNonnegative : 0 ≤ Estimates.section14FirstLayerSpatialConstant d T beta := by
    unfold Estimates.section14FirstLayerSpatialConstant
    positivity
  have cNonnegative : 0 ≤ c := by dsimp only [c]; linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have clockNonnegative : 0 ≤ clockC := by dsimp only [clockC]; positivity
  have massFinite : mass ≠ ⊤ := Estimates.collisionLocalizationMass_ne_top (by positivity)
  have baseBound : base ≤ ENNReal.ofReal (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) := by
    dsimp only [base]
    rw [← ENNReal.ofReal_toReal massFinite,
      ← ENNReal.ofReal_mul (show 0 ≤ Estimates.section14FirstLayerSpatialConstant d T beta by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ Estimates.section14FirstLayerSpatialConstant d T beta * mass.toReal by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (Estimates.section14FirstLayerSpatialConstant d T beta * mass.toReal) * (clockC * Real.sqrt (tau.1 : ℝ)) ≤
      (1 + (Estimates.section14FirstLayerSpatialConstant d T beta * mass.toReal) * clockC) * Real.sqrt (tau.1 : ℝ)
    nlinarith [Real.sqrt_nonneg (tau.1 : ℝ)]
  have power : base ^ M.data.incidence.atomCount ≤
      ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) := by
    rw [ENNReal.ofReal_pow (by unfold section14FirstLayerTreeConstant; dsimp only; positivity)]
    exact pow_le_pow_left' baseBound _
  have actual := M.section14_originalTree_inputProduct_scaled_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget 1 singleLayer he previous inRange
    (tau.1 : ℝ) h finite Q hQ inputBound wholeDomain
  simp only [Nat.cast_one] at actual
  have atomPositive : 0 < M.data.incidence.atomCount := by
    obtain ⟨atom⟩ := hasAtom
    exact Nat.lt_of_le_of_lt (Nat.zero_le atom.val.val) atom.val.isLt
  have spatial := Estimates.section14_firstLayer_spatial_factor positiveLayers betaPositive tau timeBudget
    d M.data.incidence.atomCount atomPositive
  refine actual.trans ((mul_le_mul_left spatial _).trans ?_)
  calc
    _ = base ^ M.data.incidence.atomCount *
        ∏ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge) := by
      rw [ENNReal.ofReal_pow (show 0 ≤ Estimates.section14FirstLayerSpatialConstant d T beta by positivity),
        ENNReal.ofReal_pow (show 0 ≤ clockC * Real.sqrt (tau.1 : ℝ) by positivity)]
      dsimp only [base, mass, clockC, c]
      rw [mul_pow, mul_pow]
      ac_rfl
    _ ≤ _ := mul_le_mul_left power _

end LabeledMolecule

end

end Boltzmann.Molecule
