module

public import Boltzmann.Estimates.Section14TreeClassPositiveInput
public import Boltzmann.Estimates.Section14NormalizedInputDifferenceRate

/-! # P14.5: the diameter rate retains the actual original overlap sign -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

/-- The SAME original overlap sign multiplies both positive and zero
integrals, so the actual signed class terms inherit the proved diameter
rate. Consumer: finite original-class leading summation in P14.5/P6.1. -/
theorem Section14DescendantTree.canonicalSignedInput_diameter_rate
    {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40*(L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T) (previous : ℕ) (inRange : previous+1 ≤ L)
    {epsilon : ℝ} (positive : 0 < epsilon) (smallDiameter : (n : ℝ)*epsilon ≤ 1)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (R : ℝ≥0∞) (finite : R ≠ ⊤)
    (inputBound : bolNormReal (Boltzmann.layerBeta L beta previous) input ≤ R)
    (gradientBound : bolNormReal (Boltzmann.layerBeta L beta previous)
      (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≤ R)
    (time : ℝ) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      tree.canonicalSignedPositiveInput epsilon tau time input (freeTransport (-(tau.val : ℝ)) phase) -
      tree.canonicalSignedZeroInput tau time input (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal (Real.sqrt epsilon * (section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ))^n) := by
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  have singleLayer (atom : M.data.incidence.Atom) : (M.data.layers.atomLayer atom).val = 1 := by
    have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).property
    have lower := tree.lowerLayer
    have upper := tree.upperLayer
    omega
  let positiveInput := fun phase : PhasePoint d =>
    definition73AssociatedEpsilonFactor d B.data.incidence epsilon *
      ∫ state, B.data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel tree.canonicalSchedule B.wellFormed.linePathWellFormed
          B.section14CanonicalPresentations epsilon (fun _ => freeTransport (-(tau.val : ℝ)) phase)
  have unsigned := M.section14_normalized_input_difference_half_rate tree.uniqueRoot tree.connected tree.hasAtom
    tree.allDescendants tree.rhoZero tree.canonicalSchedule B.section14CanonicalPresentations
    hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange positive
    (by simpa only [tree.atomCount] using smallDiameter) input measurable differentiable R finite inputBound gradientBound time
  have signed : bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      tree.canonicalSignedPositiveInput epsilon tau time input (freeTransport (-(tau.val : ℝ)) phase) -
      tree.canonicalSignedZeroInput tau time input (freeTransport (-(tau.val : ℝ)) phase)) ≤
      bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        positiveInput phase - tree.canonicalZeroInput tau time input (freeTransport (-(tau.val : ℝ)) phase)) := by
    apply bolNormReal_mono
    intro phase
    change |(-1 : ℝ)^M.data.incidence.overlapAtoms.card * positiveInput phase -
      (-1 : ℝ)^M.data.incidence.overlapAtoms.card * tree.canonicalZeroInput tau time input
        (freeTransport (-(tau.val : ℝ)) phase)| ≤ _
    rw [← mul_sub, abs_mul]
    simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul, le_refl]
  apply signed.trans
  simpa only [positiveInput, MoleculeData.section14TreeTimeInput,
    Section14DescendantTree.canonicalZeroInput, B, tree.atomCount] using unsigned

end
end Boltzmann.Molecule
