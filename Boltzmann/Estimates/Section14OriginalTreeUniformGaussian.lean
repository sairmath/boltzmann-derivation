module

public import Boltzmann.Estimates.Section14OriginalTreeAngularMajorant

/-!
# Section 14: a uniform finite Gaussian constant for actual layers

For the original current layer in 1..L, the literal intermediate weight
is at least 9 beta/20. Its native full-sphere/Gaussian mass is therefore
bounded by one finite constant depending only on beta and dimension.
The actual normalized whole-D integral retains its square-root-tau power.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal BigOperators

noncomputable section

/-- The original intermediate layer weight is uniformly bounded below
on the actual layer range; no missing layer restriction is inferred. -/
theorem section14IntermediateBeta_ge_last {L previous : ℕ} {beta : ℝ}
    (nonnegative : 0 ≤ beta) (inRange : previous + 1 ≤ L) :
    9 * beta / 20 ≤ section14IntermediateBeta L beta previous := by
  have current := Boltzmann.layerBeta_anti (L := L) inRange nonnegative
  have preceding := Boltzmann.layerBeta_anti (L := L) (Nat.le_succ previous) nonnegative
  rw [Boltzmann.layerBeta_last] at current
  unfold section14IntermediateBeta
  linarith

private theorem mass_antitone {d : ℕ} {lower upper : ℝ} (order : lower ≤ upper) :
    Estimates.collisionLocalizationMass upper d ≤ Estimates.collisionLocalizationMass lower d := by
  apply mul_le_mul_left
  apply lintegral_mono
  intro velocity
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg ‖velocity‖]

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
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence
include allDescendants rhoZero in
/-- The actual normalized tree Gaussian integral has a uniform finite
constant to the n-th power on the original current-layer range. -/
theorem section14_originalTree_uniform_gaussian_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (inRange : previous + 1 ≤ L) (z : PhasePoint d) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) *
          (∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
          section14IntermediateBeta L beta previous * ‖z.2‖ ^ 2)) *
        (if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau then 1 else 0)
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) ≤
      Estimates.collisionLocalizationMass (9 * beta / 20) d ^ M.data.incidence.atomCount *
        ENNReal.ofReal ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) := by
  dsimp only
  have actual := M.section14_originalTree_normalized_gaussian_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget layer singleLayer he previous z
  refine actual.trans ?_
  have mass := mass_antitone (d := d) (section14IntermediateBeta_ge_last betaPositive.le inRange)
  gcongr

/-- The displayed uniform Gaussian/sphere coefficient is finite throughout
the original positive layer range, without a supplied finiteness premise. -/
theorem section14OriginalTree_uniform_gaussian_coefficient_ne_top
    {beta : ℝ} (positive : 0 < beta) (factor : ℝ) :
    Estimates.collisionLocalizationMass (9 * beta / 20) d ^ M.data.incidence.atomCount *
      ENNReal.ofReal (factor ^ M.data.incidence.atomCount) ≠ ⊤ :=
  ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (Estimates.collisionLocalizationMass_ne_top (by positivity))) ENNReal.ofReal_ne_top

end LabeledMolecule

end

end Boltzmann.Molecule
