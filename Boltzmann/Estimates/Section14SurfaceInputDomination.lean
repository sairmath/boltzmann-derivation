module

public import Boltzmann.Estimates.Section14SurfaceGaussianIntegrability
public import Boltzmann.Estimates.Section14InputGaussianEnvelope
public import Boltzmann.Molecule.Section14SurfaceInputMeasurable

/-! # Equations (14.18)--(14.22): an actual integrable bound for every signed surface source -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

private theorem input_product_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (beta : ℝ) (h : ι → PhasePoint d → ℝ)
    (finite : ∀ i, bolNormReal beta (h i) ≠ ⊤) (phases : ι → PhasePoint d) :
    |∏ i, h i (phases i)| ≤ (∏ i, (bolNormReal beta (h i)).toReal) *
      Real.exp (-beta * ∑ i, ‖(phases i).2‖ ^ 2) := by
  calc
    _ = ∏ i, |h i (phases i)| := Finset.abs_prod _ _
    _ ≤ ∏ i, (bolNormReal beta (h i)).toReal * Real.exp (-beta * ‖(phases i).2‖ ^ 2) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
        Estimates.section14_input_abs_gaussian beta (h i) (finite i) (phases i))
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]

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
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- The original finite Bol norms produce a common pointwise bound for
all signed surface sources. The full original clock domain is retained;
the nonnegative root Gaussian weight only enlarges the bound. -/
theorem section14TreeSurfaceInputSource_norm_le (epsilon beta sigma : ℝ)
    (sigmaNonnegative : 0 ≤ sigma) (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (finite : ∀ edge, bolNormReal beta (h edge) ≠ ⊤)
    (rootPhase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    ‖M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon tau time h rootPhase parameters‖ ≤
      (∏ edge, (bolNormReal beta (h edge)).toReal) *
        (M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations 0 beta sigma tau rootPhase parameters).toReal := by
  rw [← M.section14TreeSurfaceGaussianSource_independent uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon 0 beta sigma tau rootPhase]
  let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
  let norms := ∏ edge, (bolNormReal beta (h edge)).toReal
  have normsNonnegative : 0 ≤ norms := Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have product := input_product_bound beta h finite realized.1.2.1
  have gaussian : Real.exp (-beta * ∑ edge, ‖(realized.1.2.1 edge).2‖ ^ 2) ≤
      Real.exp (-beta * (∑ edge, ‖(realized.1.2.1 edge).2‖ ^ 2) + sigma * ‖rootPhase.2‖ ^ 2) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg sigmaNonnegative (sq_nonneg _)))
  have productBound := product.trans (mul_le_mul_of_nonneg_left gaussian normsNonnegative)
  change ‖realized.2.toReal * (if clocks ∈ _ ∧ ∀ atom, clocks atom < time then _ else 0)‖ ≤
    norms * (realized.2 * (if clocks ∈ _ then ENNReal.ofReal _ else 0)).toReal
  by_cases inside : clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau
  · rw [ite_eq_left inside, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    by_cases before : ∀ atom, clocks atom < time
    · rw [ite_eq_left ⟨inside, before⟩, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (mul_le_mul_of_nonneg_left productBound ENNReal.toReal_nonneg).trans_eq (by ring)
    · rw [ite_eq_right (fun both => before both.2), mul_zero, norm_zero]
      exact mul_nonneg normsNonnegative (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
  · rw [ite_eq_right inside, ite_eq_right (fun both => inside both.1), mul_zero, norm_zero, mul_zero,
      ENNReal.toReal_zero, mul_zero]

/-- The common bound is integrable at every root, as a consequence of
the original Gaussian estimate and finite input norms, not a premise. -/
theorem integrable_section14TreeSurfaceInput_majorant
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
    Integrable (fun parameters => (∏ edge, (bolNormReal (Boltzmann.layerBeta L beta previous) (h edge)).toReal) *
      (M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 (Boltzmann.layerBeta L beta previous) (section14IntermediateBeta L beta previous)
          tau rootPhase parameters).toReal)
      (Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) :=
  (M.integrable_section14TreeSurfaceGaussianSource_toReal uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange 0 rootPhase).const_mul _

end
end Boltzmann.Molecule.LabeledMolecule
