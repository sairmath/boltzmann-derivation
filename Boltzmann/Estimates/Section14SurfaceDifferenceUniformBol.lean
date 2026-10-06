module

public import Boltzmann.Estimates.Section14SurfaceDifferenceBol

/-! # Uniform input and genuine-gradient norms in the actual P14.5 comparison -/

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
local notation "sigma" => section14IntermediateBeta L beta previous
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)

include hd positiveLayers betaPositive largeLayers timeBudget singleLayer inRange

/-- Finite uniform norms of the actual input and true spatial derivative
produce the explicit diameter factor, atom count, input count and tree
factor. Every envelope norm has been eliminated using its proved finite
lattice multiplicity. Consumer: the original tree-class form of (14.22). -/
theorem section14_surface_difference_uniform_bol_bound {epsilon : ℝ}
    (smallDiameter : (M.data.incidence.atomCount : ℝ) * |epsilon| ≤ 1)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (R : ℝ≥0∞) (finite : R ≠ ⊤)
    (inputBound : bolNormReal weight input ≤ R)
    (gradientBound : bolNormReal weight (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≤ R)
    (time : ℝ) :
    bolNormReal sigma (fun phase =>
      (∫ parameters, M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon tau time (fun _ => input) (freeTransport (-(tau.val : ℝ)) phase) parameters ∂sourceMeasure) -
      M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        tau time (fun _ => input) (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal ((M.data.incidence.atomCount : ℝ)*|epsilon|) *
        ENNReal.ofReal (K ^ M.data.incidence.atomCount) *
        (Fintype.card (B).data.incidence.BottomEnd : ℝ≥0∞) *
        ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 2+2*((d : ℝ)+1)} : ℝ≥0∞)*R) ^
          Fintype.card (B).data.incidence.BottomEnd := by
  have inputFinite := ne_top_of_le_ne_top finite inputBound
  have gradientFinite := ne_top_of_le_ne_top finite gradientBound
  have bound := M.section14_surface_difference_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange
    smallDiameter input measurable differentiable inputFinite gradientFinite time
  apply bound.trans
  let C : ℝ≥0∞ := Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 2+2*((d : ℝ)+1)}
  have normBound (selected edge : (B).data.incidence.BottomEnd) :
      bolNormReal weight (if edge=selected then
        Estimates.section14InputNeighborhoodEnvelope weight
          (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖)
        else Estimates.section14InputNeighborhoodEnvelope weight input) ≤ C*R := by
    split_ifs
    · exact (Estimates.section14InputNeighborhoodEnvelope_bol_bound gradientFinite).trans (mul_le_mul' le_rfl gradientBound)
    · exact (Estimates.section14InputNeighborhoodEnvelope_bol_bound inputFinite).trans (mul_le_mul' le_rfl inputBound)
  calc
    _ ≤ ENNReal.ofReal ((M.data.incidence.atomCount : ℝ)*|epsilon|) * ∑ _selected : (B).data.incidence.BottomEnd,
        ENNReal.ofReal (K ^ M.data.incidence.atomCount) * (C*R) ^ Fintype.card (B).data.incidence.BottomEnd := by
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro selected _
      apply mul_le_mul' le_rfl
      simpa only [Finset.prod_const, Finset.card_univ] using
        Finset.prod_le_prod' (fun edge (_ : edge ∈ (Finset.univ : Finset (B).data.incidence.BottomEnd)) => normBound selected edge)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end
end Boltzmann.Molecule.LabeledMolecule
