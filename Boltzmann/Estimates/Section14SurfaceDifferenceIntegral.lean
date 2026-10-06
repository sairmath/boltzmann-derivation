module

public import Boltzmann.Estimates.Section14SurfaceInputDifference
public import Boltzmann.Estimates.Section14SignedSurfaceIntegralLimit

/-! # P14.5: integrate the actual diameter perturbation against original tree sources -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic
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

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
  (previous : ℕ) (inRange : previous+1 ≤ L)

local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "sourceMeasure" => Measure.pi (fun _ : Fin M.data.incidence.atomCount =>
  Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d))))
local notation "weight" => Boltzmann.layerBeta L beta previous

include hd positiveLayers betaPositive largeLayers timeBudget singleLayer inRange

/-- Both actual diameter sources are integrable before subtraction, and
the derived source difference integrates to zero-radius original tree
integrals with one derivative envelope. No integral estimate or gradient
continuity is assumed. Consumer: the quantitative Bol comparison (14.22). -/
theorem section14_surface_difference_integral_bound {epsilon : ℝ}
    (smallDiameter : (M.data.incidence.atomCount : ℝ) * |epsilon| ≤ 1)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (finite : bolNormReal weight input ≠ ⊤)
    (gradientFinite : bolNormReal weight (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≠ ⊤)
    (time : ℝ) (root : PhasePoint d) :
    let inputs := fun (selected edge : (B).data.incidence.BottomEnd) => if edge=selected then
      Estimates.section14InputNeighborhoodEnvelope weight
        (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖)
      else Estimates.section14InputNeighborhoodEnvelope weight input
    |(∫ parameters, M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations epsilon tau time (fun _ => input) root parameters ∂sourceMeasure) -
      M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations tau time (fun _ => input) root| ≤
      ((M.data.incidence.atomCount : ℝ) * |epsilon|) * ∑ selected : (B).data.incidence.BottomEnd,
        M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations tau time (inputs selected) root := by
  intro inputs
  have inputContinuous (selected edge) : Continuous (inputs selected edge) := by
    dsimp only [inputs]
    split_ifs
    · exact Estimates.continuous_section14InputNeighborhoodEnvelope gradientFinite
    · exact Estimates.continuous_section14InputNeighborhoodEnvelope finite
  have inputFinite (selected edge) : bolNormReal weight (inputs selected edge) ≠ ⊤ := by
    dsimp only [inputs]
    split_ifs
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) gradientFinite)
        (Estimates.section14InputNeighborhoodEnvelope_bol_bound gradientFinite)
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) finite)
        (Estimates.section14InputNeighborhoodEnvelope_bol_bound finite)
  let actual := fun epsilon : ℝ => M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon tau time (fun _ => input) root
  let upper := fun selected : (B).data.incidence.BottomEnd => M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom
    allDescendants rhoZero schedule presentations 0 tau time (inputs selected) root
  have actualIntegrable (epsilon : ℝ) : Integrable (actual epsilon) sourceMeasure :=
    M.integrable_section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange epsilon time
      (fun _ => input) (fun _ => measurable) (fun _ => finite) root
  have upperIntegrable (selected) : Integrable (upper selected) sourceMeasure :=
    M.integrable_section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange 0 time
      (inputs selected) (fun edge => (inputContinuous selected edge).measurable) (inputFinite selected) root
  have difference : ∀ parameters, |actual epsilon parameters-actual 0 parameters| ≤
      ((M.data.incidence.atomCount : ℝ)*|epsilon|) * ∑ selected, upper selected parameters :=
    M.section14TreeSurfaceInputSource_difference_bound uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      smallDiameter input differentiable finite gradientFinite tau time root
  change |(∫ parameters, actual epsilon parameters ∂sourceMeasure) - (∫ parameters, actual 0 parameters ∂sourceMeasure)| ≤ _
  rw [← integral_sub (actualIntegrable epsilon) (actualIntegrable 0)]
  calc
    _ ≤ ∫ parameters, |actual epsilon parameters-actual 0 parameters| ∂sourceMeasure := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun parameters => actual epsilon parameters-actual 0 parameters)
    _ ≤ ∫ parameters, ((M.data.incidence.atomCount : ℝ)*|epsilon|) * ∑ selected, upper selected parameters ∂sourceMeasure :=
      integral_mono ((actualIntegrable epsilon).sub (actualIntegrable 0)).abs
        ((integrable_finsetSum Finset.univ (fun selected _ => upperIntegrable selected)).const_mul _) difference
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun selected _ => upperIntegrable selected)]
      rfl

end
end Boltzmann.Molecule.LabeledMolecule
