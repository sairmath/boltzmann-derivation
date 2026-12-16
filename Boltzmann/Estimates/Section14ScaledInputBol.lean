module

public import Boltzmann.Estimates.Section14OriginalInputBol
public import Boltzmann.Estimates.Section14VelocityTailWeights
public import Boltzmann.Estimates.Section14ScaledVelocityTails
public import Boltzmann.Estimates.Section14SpatialDyadicSum

/-!
# Proposition 14.4: original input estimate at the Gaussian velocity scale

The actual retained input-product estimate is summed using radius
2^n/sqrt(gamma), preserving the original Gaussian loss and output weight.
The spatial coefficient now has fixed Gaussian exponent 1/8. In the
paper's first-layer time frame, its scaled displacement is bounded
independently of L, as needed for (14.19) without a logarithmic factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators

noncomputable section

private theorem reweighted_input_norm {d : ℕ} {earlier later alpha : ℝ}
    (gap : later + alpha ≤ earlier) (f : PhasePoint d → ℝ≥0∞) :
    bolNorm later (fun phase => ENNReal.ofReal (Real.exp (alpha * ‖phase.2‖ ^ 2)) * f phase) ≤
      bolNorm earlier f := by
  apply ENNReal.tsum_le_tsum
  intro cell
  apply iSup_mono
  intro phase
  change ENNReal.ofReal (Real.exp (later * ‖phase.1.2‖ ^ 2)) *
    (ENNReal.ofReal (Real.exp (alpha * ‖phase.1.2‖ ^ 2)) * f phase.1) ≤ _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right gap (sq_nonneg ‖phase.1.2‖)]

private theorem bol_sum_scalars {d : ℕ} (beta : ℝ) (a : ℕ → ℝ≥0∞)
    (f : ℕ → PhasePoint d → ℝ≥0∞) :
    bolNorm beta (fun phase => ∑' index, a index * f index phase) ≤
      ∑' index, a index * bolNorm beta (f index) := by
  have cellBound (cell : Fin d → ℤ) :
      bolLocalSup beta (fun phase => ∑' index, a index * f index phase) cell ≤
        ∑' index, a index * bolLocalSup beta (f index) cell := by
    apply iSup_le
    intro phase
    change maxwellianWeight beta phase.1 * (∑' index, a index * f index phase.1) ≤ _
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro index
    rw [mul_left_comm]
    exact mul_le_mul_right
      (le_iSup (fun point : {z : PhasePoint d // ‖z.1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} =>
        bolIntegrand beta (f index) point.1) phase) (a index)
  calc
    _ ≤ ∑' cell : Fin d → ℤ, ∑' index, a index * bolLocalSup beta (f index) cell := ENNReal.tsum_le_tsum cellBound
    _ = ∑' index, ∑' cell : Fin d → ℤ, a index * bolLocalSup beta (f index) cell := ENNReal.tsum_comm
    _ = _ := tsum_congr (fun index => ENNReal.tsum_mul_left)

private theorem uniform_tail_integral_coefficient {d n : ℕ} {beta adjusted T : ℝ}
    (positive : 0 < beta) (lower : beta / 2 ≤ adjusted) (time : 0 ≤ T)
    (tau : PositiveLayerWidth) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    Estimates.collisionLocalizationMass (9 * adjusted / 20) d ^ n *
      ENNReal.ofReal ((C * Real.sqrt (40 * (2 * T) / adjusted) * Real.sqrt (tau.1 : ℝ)) ^ n) ≤
    Estimates.collisionLocalizationMass (9 * beta / 40) d ^ n *
      ENNReal.ofReal ((C * Real.sqrt (160 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ n) := by
  dsimp only
  have positiveAdjusted : 0 < adjusted := lt_of_lt_of_le (by positivity) lower
  have mass : Estimates.collisionLocalizationMass (9 * adjusted / 20) d ≤
      Estimates.collisionLocalizationMass (9 * beta / 40) d := by
    apply mul_le_mul_left
    apply lintegral_mono
    intro velocity
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ 9 * adjusted / 20 - 9 * beta / 40 by linarith) (sq_nonneg ‖velocity‖)]
  have quotient : 40 * (2 * T) / adjusted ≤ 160 * T / beta := by
    apply (div_le_div_iff₀ positiveAdjusted positive).mpr
    nlinarith [mul_nonneg time (show 0 ≤ adjusted - beta / 2 by linarith)]
  have nonnegativeConstant : 0 ≤ 4 + ActualAncestorWeightSummability.ancestorWeightConstant := by
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  gcongr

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
/-- The original input-product Bol estimate on the actual normalized
retained tree, WITHOUT a velocity cutoff. All tails are included in the
explicit finite spatial Gaussian sum; the output weight is the original
intermediate layer weight. -/
theorem section14_originalTree_inputProduct_scaled_bol_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (inRange : previous + 1 ≤ L)
    (query : ℝ) (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ≥0∞)
    (finite : ∀ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤)
    (Q : State → ℝ≥0∞) (hQ : Measurable Q)
    (inputBound : ∀ state, Q state ≤ ∏ edge, h edge (state.1 edge.1))
    (wholeDomain : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let slope := 2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|
    bolNorm (section14IntermediateBeta L beta previous)
      (M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query Q) ≤
      Estimates.section14SpatialDyadicCoefficient ((1 : ℝ) / 8) (slope / Real.sqrt (beta / (40 * (L : ℝ)))) d *
        ((∏ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge)) *
          (Estimates.collisionLocalizationMass (9 * beta / 40) d ^ M.data.incidence.atomCount *
            ENNReal.ofReal ((C * Real.sqrt (160 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount))) := by
  dsimp only
  obtain ⟨adjusted, lower, upper, adjustedRange, outputWeight, gap⟩ :=
    section14_exists_velocity_tail_weights positiveLayers betaPositive inRange
  let gamma := beta / (40 * (L : ℝ))
  let alpha := gamma / 2
  have positiveGamma : 0 < gamma := by dsimp only [gamma]; positivity
  have positiveAdjusted : 0 < adjusted := lt_of_lt_of_le (by positivity) lower
  have adjustedLarge : adjusted ≤ 40 * ((2 * L : ℕ) : ℝ) := by push_cast; linarith
  have adjustedTime : ((2 * L : ℕ) : ℝ) * (tau.1 : ℝ) ≤ 2 * T := by push_cast; linarith
  have timeNonnegative : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)).trans timeBudget
  have weightGap : Boltzmann.layerBeta (2 * L) adjusted (2 * previous) + alpha ≤ Boltzmann.layerBeta L beta previous := by
    convert gap using 1
    dsimp only [alpha, gamma]
    ring
  let inputs := fun (edge : (B).data.incidence.BottomEnd) (phase : PhasePoint d) =>
    ENNReal.ofReal (Real.exp (alpha * ‖phase.2‖ ^ 2)) * h edge phase
  have inputNorm (edge) : bolNorm (Boltzmann.layerBeta (2 * L) adjusted (2 * previous)) (inputs edge) ≤
      bolNorm (Boltzmann.layerBeta L beta previous) (h edge) := reweighted_input_norm weightGap (h edge)
  have inputFinite (edge) : bolNorm (Boltzmann.layerBeta (2 * L) adjusted (2 * previous)) (inputs edge) ≠ ⊤ :=
    ne_top_of_le_ne_top (finite edge) (inputNorm edge)
  let energy := fun state : State => ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let raised := fun state : State => ENNReal.ofReal (Real.exp (alpha * energy state)) * Q state
  let cutoff := fun index (state : State) => if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index / Real.sqrt gamma then raised state else 0
  let coefficient := fun index : ℕ => ENNReal.ofReal (Real.exp (-((1 : ℝ) / 8) * ((2 : ℝ) ^ index) ^ 2))
  have inputProduct (state : State) : (∏ edge, inputs edge (state.1 edge.1)) =
      ENNReal.ofReal (Real.exp (alpha * energy state)) * ∏ edge, h edge (state.1 edge.1) := by
    dsimp only [inputs]
    rw [Finset.prod_mul_distrib]
    congr 1
    have energies : (∑ edge : (B).data.incidence.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2) = energy state := by
      let index : (B).data.incidence.BottomEnd ≃ ↥(B).data.incidence.bottomEndEdges := Equiv.refl _
      exact (Fintype.sum_equiv index (fun edge => ‖(state.1 edge.1).2‖ ^ 2)
        (fun edge => ‖(state.1 edge.1).2‖ ^ 2) (fun _ => rfl)).trans
          (Finset.sum_coe_sort (B).data.incidence.bottomEndEdges (fun edge => ‖(state.1 edge).2‖ ^ 2))
    rw [← energies, Finset.mul_sum, Real.exp_sum]
    exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)).symm
  have cutoffInput (index) (state : State) : cutoff index state ≤ ∏ edge, inputs edge (state.1 edge.1) := by
    dsimp only [cutoff]
    split_ifs
    · rw [inputProduct]
      exact mul_le_mul_right (inputBound state) _
    · exact zero_le
  have cutoffSupport (index) (state : State) (nonzero : cutoff index state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index / Real.sqrt gamma := by
    have velocities : ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index / Real.sqrt gamma := by
      by_contra outside
      exact nonzero (ite_eq_right outside)
    have qNonzero : Q state ≠ 0 := by
      intro zero
      apply nonzero
      dsimp only [cutoff, raised]
      rw [ite_eq_left velocities, zero, mul_zero]
    exact ⟨wholeDomain state qNonzero, velocities⟩
  let density : (State → ℝ≥0∞) → PhasePoint d → ℝ≥0∞ :=
    M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query
  have sourceBound (phase : PhasePoint d) : density Q phase ≤ ∑' index, coefficient index * density (cutoff index) phase := by
    have actual := section14_retained_velocity_scaled_dyadic_bound schedule (B).wellFormed.linePathWellFormed presentations
      he (fun _ => freeTransport (-query) phase) positiveGamma Q hQ
    let prefactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon)
    let source : Measure State := retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
      (fun _ => freeTransport (-query) phase)
    calc
      _ ≤ prefactor * ∑' index, coefficient index * ∫⁻ state, cutoff index state ∂source := mul_le_mul_right actual prefactor
      _ = ∑' index, prefactor * (coefficient index * ∫⁻ state, cutoff index state ∂source) := ENNReal.tsum_mul_left.symm
      _ = _ := tsum_congr (fun index => by dsimp only [density, section14OriginalTreeRetainedDensity, prefactor, source]; ac_rfl)
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C := c * Real.exp (2 * c ^ 3)
  let K := Estimates.collisionLocalizationMass (9 * beta / 40) d ^ M.data.incidence.atomCount *
    ENNReal.ofReal ((C * Real.sqrt (160 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount)
  let norms := ∏ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge)
  let slope := 2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|
  let count := fun index : ℕ => (((2 * (Int.ceil (slope * ((2 : ℝ) ^ index / Real.sqrt gamma) + Real.sqrt (d : ℝ) + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞)
  have cutoffBound (index) : bolNorm (section14IntermediateBeta L beta previous) (density (cutoff index)) ≤ count index * (norms * K) := by
    have actual := M.section14_originalTree_inputProduct_cutoff_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd (show 0 < 2 * L by omega) positiveAdjusted adjustedLarge tau adjustedTime layer singleLayer he
      (2 * previous) adjustedRange query inputs inputFinite (cutoff index) (cutoffInput index) (by positivity) (cutoffSupport index)
    rw [outputWeight] at actual
    refine actual.trans ?_
    have product := Finset.prod_le_prod (fun edge (_ : edge ∈ (Finset.univ : Finset (B).data.incidence.BottomEnd)) => inputNorm edge)
    have integralConstant := uniform_tail_integral_coefficient (d := d) (n := M.data.incidence.atomCount) betaPositive lower timeNonnegative tau
    exact mul_le_mul_right (mul_le_mul' product integralConstant) (count index)
  calc
    _ ≤ bolNorm (section14IntermediateBeta L beta previous) (fun phase => ∑' index, coefficient index * density (cutoff index) phase) :=
      bolNorm_mono sourceBound
    _ ≤ ∑' index, coefficient index * bolNorm (section14IntermediateBeta L beta previous) (density (cutoff index)) := bol_sum_scalars _ _ _
    _ ≤ ∑' index, coefficient index * (count index * (norms * K)) := ENNReal.tsum_le_tsum (fun index => mul_le_mul_right (cutoffBound index) _)
    _ = (∑' index, coefficient index * count index) * (norms * K) := by
      simp only [← mul_assoc]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
    _ = _ := by
      unfold Estimates.section14SpatialDyadicCoefficient
      congr 1
      apply tsum_congr
      intro index
      dsimp only [coefficient, count]
      have scaling : slope * ((2 : ℝ) ^ index / Real.sqrt gamma) = (slope / Real.sqrt gamma) * (2 : ℝ) ^ index := by ring
      rw [scaling]

end LabeledMolecule

end

end Boltzmann.Molecule
