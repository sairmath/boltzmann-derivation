module

public import Boltzmann.Estimates.Section14SurfaceInputDomination
public import Boltzmann.Estimates.Section14ZeroTreeSourceIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Equation (14.18): the actual signed finite-tree surface integrals converge at every root -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators Topology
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

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
  (previous : ℕ) (inRange : previous + 1 ≤ L)

local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

include hd positiveLayers betaPositive largeLayers timeBudget singleLayer inRange

/-- Absolute integrability of the actual signed surface source at every
diameter and root, with all original inputs and clock constraints. -/
theorem integrable_section14TreeSurfaceInputSource (epsilon time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (measurable : ∀ edge, Measurable (h edge))
    (finite : ∀ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤)
    (rootPhase : PhasePoint d) :
    Integrable (M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon tau time h rootPhase)
      (Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) := by
  have sigmaNonnegative : 0 ≤ section14IntermediateBeta L beta previous :=
    le_trans (by positivity) (section14IntermediateBeta_ge_last betaPositive.le inRange)
  exact (M.integrable_section14TreeSurfaceInput_majorant uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange h rootPhase).mono'
      (M.measurable_section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon tau time h measurable rootPhase).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun parameters => M.section14TreeSurfaceInputSource_norm_le uniqueRoot connected
        hasAtom allDescendants rhoZero schedule presentations epsilon _ _ sigmaNonnegative tau time h finite rootPhase parameters))

/-- The literal original signed angular integral converges to the existing
zero-tree input integral, at every root. Domination is proved from the
original Gaussian estimate and finite Bol norms; no limit or source-law
premise is supplied. This is a finite-tree limit, not the infinite sum or
the quantitative Bol-norm comparison (14.22). -/
theorem section14_signed_surface_integral_tendsto (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (measurable : ∀ edge, Measurable (h edge))
    (spatial : ∀ edge velocity, Continuous (fun position : Position d => h edge (position, velocity)))
    (finite : ∀ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤)
    (rootPhase : PhasePoint d) :
    Filter.Tendsto (fun epsilon : ℝ => ∫ parameters,
      M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon tau time h rootPhase parameters
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume))
      (nhds 0) (nhds (M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations tau time h rootPhase)) := by
  rw [M.section14ZeroTreeInputIntegral_eq_source uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations tau time h rootPhase]
  have sigmaNonnegative : 0 ≤ section14IntermediateBeta L beta previous :=
    le_trans (by positivity) (section14IntermediateBeta_ge_last betaPositive.le inRange)
  exact tendsto_integral_filter_of_dominated_convergence
    (fun parameters => (∏ edge, (bolNormReal (Boltzmann.layerBeta L beta previous) (h edge)).toReal) *
      (M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 (Boltzmann.layerBeta L beta previous) (section14IntermediateBeta L beta previous)
          tau rootPhase parameters).toReal)
    (Filter.Eventually.of_forall (fun epsilon =>
      (M.measurable_section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon tau time h measurable rootPhase).aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun epsilon => Filter.Eventually.of_forall (fun parameters =>
      M.section14TreeSurfaceInputSource_norm_le uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon _ _ sigmaNonnegative tau time h finite rootPhase parameters)))
    (M.integrable_section14TreeSurfaceInput_majorant uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange h rootPhase)
    (Filter.Eventually.of_forall (fun parameters => M.section14TreeSurfaceInputSource_limit uniqueRoot connected
      hasAtom allDescendants rhoZero schedule presentations tau time h spatial rootPhase parameters))

end
end Boltzmann.Molecule.LabeledMolecule
