module

public import Boltzmann.Estimates.Section14SurfaceDifferenceUniformBol
public import Boltzmann.Estimates.Section14NormalizedInputLimit

/-! # P14.5: quantitative comparison of the original retained and zero-tree integrals -/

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

/-- The literal normalized positive-radius retained integral, with all
original input factors and D_t, differs from the existing zero-tree
integral by the proved quantitative Bol bound. This transports the actual
surface estimate back to the existing physical retained source rather
than asserting an identification premise. Consumer: (14.22) and P6.1. -/
theorem section14_normalized_input_difference_bol_bound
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
      ENNReal.ofReal ((M.data.incidence.atomCount : ℝ)*epsilon) *
        ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) ^ M.data.incidence.atomCount) *
        (Fintype.card (B).data.incidence.BottomEnd : ℝ≥0∞) *
        ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 2+2*((d : ℝ)+1)} : ℝ≥0∞)*R) ^
          Fintype.card (B).data.incidence.BottomEnd := by
  have same (phase : PhasePoint d) := M.section14_normalized_input_eq_surface uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positive tau time (fun _ => input) (fun _ => measurable) (freeTransport (-(tau.val : ℝ)) phase)
  simp_rw [same]
  simpa only [abs_of_pos positive] using M.section14_surface_difference_uniform_bol_bound (epsilon := epsilon) uniqueRoot connected hasAtom allDescendants
    rhoZero schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange
    (by simpa only [abs_of_pos positive] using smallDiameter) input measurable differentiable R finite inputBound gradientBound time

end
end Boltzmann.Molecule.LabeledMolecule
