module

public import Boltzmann.Estimates.Section14TreeClassInputIntegral
public import Boltzmann.Estimates.Section14InputGaussianEnvelope

/-! # Proposition 14.4: the actual original class terms inherit the paper's uniform tree bound -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

private theorem singleLayer {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    (atom : M.data.incidence.Atom) : (M.data.layers.atomLayer atom).val = 1 := by
  have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).property
  have lower := tree.lowerLayer
  have upper := tree.upperLayer
  omega

private theorem bottomCount {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M) :
    Fintype.card (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.BottomEnd = n + 1 := by
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  have count : Fintype.card B.data.incidence.BottomEnd = B.data.incidence.bottomEndEdges.card := by
    exact (@Fintype.card_congr B.data.incidence.BottomEnd (↥B.data.incidence.bottomEndEdges) _ _ (Equiv.refl _)).trans
      (Fintype.card_coe B.data.incidence.bottomEndEdges)
  exact count.trans ((B.data.incidence.card_bottomEndEdges B.wellFormed.lineEndWellFormed).trans
    ((show Fintype.card B.data.incidence.Line = M.data.incidence.lineCount from Identity.card).trans tree.particleCount))

private theorem treeConstantNonnegative (d : ℕ) (T beta : ℝ) : 0 ≤ section14FirstLayerTreeConstant d T beta := by
  have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
  unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
  positivity

/-- The actual overlap-signed canonical integral satisfies (14.19), with
exactly n+1 copies of the original input norm. This is the bound consumed
by the original tree-class series in P14.4 on the path to P6.1/Theorem1. -/
theorem Section14DescendantTree.canonicalSignedZeroInput_bol_bound {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) :
    bolNormReal (section14IntermediateBeta L beta previous)
      (fun phase => tree.canonicalSignedZeroInput tau time input (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) ^ n) *
        bolNormReal (Boltzmann.layerBeta L beta previous) input ^ (n + 1) := by
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  have actual := (M.section14_zero_signed_inputProduct_bol_bound tree.uniqueRoot tree.connected tree.hasAtom tree.allDescendants
    tree.rhoZero tree.canonicalSchedule B.section14CanonicalPresentations hd positiveLayers betaPositive largeLayers
    tau timeBudget (singleLayer tree) previous inRange time (fun _ => input) (fun _ => measurable) (fun _ => spatial)
    (fun _ => finite)).2
  have signed : bolNormReal (section14IntermediateBeta L beta previous)
      (fun phase => tree.canonicalSignedZeroInput tau time input (freeTransport (-(tau.val : ℝ)) phase)) ≤
      bolNormReal (section14IntermediateBeta L beta previous)
        (fun phase => tree.canonicalZeroInput tau time input (freeTransport (-(tau.val : ℝ)) phase)) := by
    apply bolNormReal_mono
    intro phase
    simp only [Section14DescendantTree.canonicalSignedZeroInput, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact le_rfl
  apply signed.trans
  simpa only [Section14DescendantTree.canonicalZeroInput, B, Finset.prod_const, Finset.card_univ, tree.atomCount, bottomCount tree] using actual

/-- Each actual original class term has the explicit every-root Gaussian
bound needed for summing the original quotient. Its norm bound and input
multiplicity are produced, not supplied as premises. -/
theorem section14TreeClassSignedInput_abs_bound {n d L : ℕ} (treeClass : Section14DescendantTreeClass n)
    (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d) :
    |section14TreeClassSignedInput treeClass tau time input rootPhase| ≤
      (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) ^ n *
        (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal ^ (n + 1) *
          Real.exp (-section14IntermediateBeta L beta previous * ‖rootPhase.2‖ ^ 2) := by
  let tree := treeClass.out.2
  let F := fun phase : PhasePoint d => tree.canonicalSignedZeroInput tau time input (freeTransport (-(tau.val : ℝ)) phase)
  have bound := tree.canonicalSignedZeroInput_bol_bound hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite
  have rhsFinite : ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) ^ n) *
      bolNormReal (Boltzmann.layerBeta L beta previous) input ^ (n + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top finite)
  have outputFinite : bolNormReal (section14IntermediateBeta L beta previous) F ≠ ⊤ :=
    ne_top_of_le_ne_top rhsFinite bound
  have envelope := Estimates.section14_input_abs_gaussian (section14IntermediateBeta L beta previous) F outputFinite
    (freeTransport (tau.val : ℝ) rootPhase)
  have realBound := ENNReal.toReal_mono rhsFinite bound
  have powerNonnegative : 0 ≤ (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) ^ n :=
    pow_nonneg (mul_nonneg (treeConstantNonnegative d T beta) (Real.sqrt_nonneg _)) _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal powerNonnegative, ENNReal.toReal_pow] at realBound
  have final := envelope.trans (mul_le_mul_of_nonneg_right realBound (Real.exp_pos _).le)
  simp only [F, ← freeTransport_add, neg_add_cancel, freeTransport_zero] at final
  change |section14TreeClassSignedInput treeClass tau time input rootPhase| ≤
    (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) ^ n *
      (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal ^ (n + 1) *
        Real.exp (-section14IntermediateBeta L beta previous * ‖rootPhase.2‖ ^ 2) at final
  exact final

end
end Boltzmann.Molecule
