module

public import Boltzmann.HardSphere.Section5ActualErrorClassMarkedBound
public import Boltzmann.HardSphere.Section5RetainedNativeContraction

/-!
# The original error-region residual budget is finite and L1

Only the already defined absolute residual orbit is converted to a real
budget. Every such orbit is a finite sum of `ofReal` native PAPER integrals,
so this conversion preserves it at every root. No geometric positive row
is converted to real, and none is assumed integrable.

Native PAPER contraction, the actual root/nonroot chart and the full
nonroot permutation count give the literal coefficient-one class bound.
All original error classes and their own particle counts remain.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators ENNReal
noncomputable section

namespace ErrorResidualBound
section Native
variable {d N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private abbrev molecule := (fullErrorRetainedOneLayer retained).molecule
private abbrev roots := (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1

private def native (input : Configuration d (molecule retained).data.incidence.lineCount → ℝ) :=
  phaseFiberSumReal (fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
    Identity.equivFin hd positive tau initial tau.1)
    (fun initial => canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
      (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
      hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained) initial * input initial)

private def marginal (input : Configuration d (molecule retained).data.incidence.lineCount → ℝ)
    (head : Configuration d s) : ℝ :=
  associatedIntegralEpsilonFactor d (molecule retained).data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d (molecule retained).data,
      native retained hd positive tau input (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot (molecule retained) s (roots retained)
          ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

private theorem marginal_bound (capPositive : 1 ≤ parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (input : Configuration d (molecule retained).data.incidence.lineCount → ℝ)
    (inputL1 : Integrable input) :
    Integrable (marginal retained hd positive tau input) ∧
      (∫ head, |marginal retained hd positive tau input head|) ≤
        associatedIntegralEpsilonFactor d (molecule retained).data epsilon * ∫ initial, |input initial| := by
  let M := molecule retained
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  have nativeBound := canonicalNativePaperOperator_L1_bound (fullErrorRetainedOneLayer retained)
    (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1
    hd positive capPositive tau (fullErrorRetainedIndex retained) f0 finite input inputL1
  let coordinates := moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  have coordinatesMP := measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  let joint := fun point : MoleculeRootConfiguration d M.data × MoleculeNonrootConfiguration d M.data =>
    native retained hd positive tau input (coordinates.symm point)
  have jointL1 : Integrable joint (volume.prod volume) :=
    (coordinatesMP.symm coordinates).integrable_comp_of_integrable nativeBound.1
  let integral := fun root : MoleculeRootConfiguration d M.data => ∫ nonroot, joint (root, nonroot)
  have integralL1 : Integrable integral := jointL1.integral_prod_left
  have integralBound : (∫ root, |integral root|) ≤ ∫ output, |native retained hd positive tau input output| := by
    calc
      _ ≤ ∫ root, ∫ nonroot, |joint (root, nonroot)| := by
        apply integral_mono integralL1.abs jointL1.abs.integral_prod_left
        intro root
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun nonroot => joint (root, nonroot))
      _ = _ := (integral_integral jointL1.abs).trans
        ((coordinatesMP.symm coordinates).integral_comp coordinates.symm.measurableEmbedding
          (fun output => |native retained hd positive tau input output|))
  let rootIndex := (remark513RootLineEquivPaperParticleLabel M s (roots retained)).trans (paperParticleLabelEquivFin s)
  let chart := MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) rootIndex.symm
  have preserving : MeasurePreserving chart := volume_measurePreserving_piCongrLeft _ rootIndex.symm
  have rootRead (head : Configuration d s) : chart head = remark513PaperConfigurationToMoleculeRoot M s
      (roots retained) ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply rootIndex.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (rootIndex line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  have read : marginal retained hd positive tau input =
      fun head => associatedIntegralEpsilonFactor d M.data epsilon * integral (chart head) := by
    funext head
    rw [rootRead]
    rfl
  rw [read]
  refine ⟨(preserving.integrable_comp_of_integrable integralL1).const_mul _, ?_⟩
  simp_rw [abs_mul, abs_of_nonneg (associatedIntegralEpsilonFactor_pos positive).le]
  rw [integral_const_mul, preserving.integral_comp chart.measurableEmbedding (fun root => |integral root|)]
  exact mul_le_mul_of_nonneg_left (integralBound.trans nativeBound.2)
    (associatedIntegralEpsilonFactor_pos positive).le
end Native

private abbrev Anchor {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511FError parameters ell s) := Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

section Class
variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (cls : Definition511FError parameters ell s)

private abbrev base (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  errorAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FErrorParticleCount cls - s) le_rfl

private theorem class_finite (residual : ∀ N, Configuration d N → ℝ) (head : Configuration d s) :
    actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head ≠ ⊤ := by
  unfold actualErrorClassPropagatedAbsoluteResidual
  split
  · dsimp only
    split
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top))
    · exact ENNReal.zero_ne_top
  · exact ENNReal.zero_ne_top

private def classBound (residual : ∀ N, Configuration d N → ℝ) : ℝ :=
  epsilon ^ (-(((d - 1) * (definition537Definition511FErrorParticleCount cls - s) : ℕ) : ℤ)) *
    ∫ initial : Configuration d (definition537Definition511FErrorParticleCount cls),
      |residual (definition537Definition511FErrorParticleCount cls) initial|

private theorem class_bound (capPositive : 1 ≤ parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ) (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (fun head => (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal) ∧
      (∫ head, (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal) ≤
        classBound (epsilon := epsilon) cls residual := by
  have nonnegative : 0 ≤ classBound (epsilon := epsilon) cls residual :=
    mul_nonneg (zpow_pos positive _).le (integral_nonneg (fun _ => abs_nonneg _))
  by_cases present : Nonempty (Anchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · let term := fun permutation : NonrootLinePermutation anchor.representative.1 =>
        let retained := base cls anchor full permutation
        marginal retained hd positive tau (fun initial => |residual (molecule retained).data.incidence.lineCount initial|)
      have each (permutation : NonrootLinePermutation anchor.representative.1) :
          Integrable (fun head => max (term permutation head) 0) ∧
            (∫ head, max (term permutation head) 0) ≤ classBound (epsilon := epsilon) cls residual := by
        let retained := base cls anchor full permutation
        let M := molecule retained
        have bounded := marginal_bound retained hd positive tau capPositive f0 finite
          (fun initial => |residual M.data.incidence.lineCount initial|) (inputL1 _).abs
        have count : M.data.incidence.lineCount = definition537Definition511FErrorParticleCount cls :=
          (errorAnchorFullSectorClass_native cls le_rfl anchor full permutation
            (definition537Definition511FErrorParticleCount cls - s) le_rfl).2
        have nonroot := nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc M s (roots retained)
        have particles := M.data.incidence.particleLineNumber_eq_lineCount.trans count
        rw [particles] at nonroot
        have epsilonRead : associatedIntegralEpsilonFactor d M.data epsilon =
            epsilon ^ (-(((d - 1) * (definition537Definition511FErrorParticleCount cls - s) : ℕ) : ℤ)) := by
          unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
          rw [nonroot]
        have inputRead : (∫ initial : Configuration d M.data.incidence.lineCount,
            |(|residual M.data.incidence.lineCount initial|)|) =
            ∫ initial : Configuration d (definition537Definition511FErrorParticleCount cls),
              |residual (definition537Definition511FErrorParticleCount cls) initial| := by
          simp only [abs_abs]
          exact congrArg (fun n => ∫ initial : Configuration d n, |residual n initial|) count
        have positiveL1 := bounded.1.sup (integrable_zero _ _ _)
        refine ⟨positiveL1, (integral_mono positiveL1 bounded.1.abs
          (fun head => max_le (le_abs_self _) (abs_nonneg _))).trans (bounded.2.trans_eq ?_)⟩
        exact congrArg₂ (· * ·) epsilonRead inputRead
      have read : (fun head => (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal) =
          fun head => definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s) *
            ∑ permutation, max (term permutation head) 0 := by
        funext head
        unfold actualErrorClassPropagatedAbsoluteResidual
        rw [dite_eq_left present]
        change (if active : anchor.representative.1.data.IsFull then
          ENNReal.ofReal (definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s)) *
            ∑ permutation, ENNReal.ofReal (marginal (base cls anchor active permutation) hd positive tau
              (fun initial => |residual (molecule (base cls anchor active permutation)).data.incidence.lineCount initial|) head)
          else 0).toReal = _
        have coefficientNonnegative : 0 ≤ definition48InverseFactorialReal
            (definition537Definition511FErrorParticleCount cls - s) := ENNReal.toReal_nonneg
        rw [dite_eq_left full, ENNReal.toReal_mul, ENNReal.toReal_ofReal coefficientNonnegative,
          ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
        simp only [ENNReal.toReal_ofReal']
        rfl
      rw [read]
      have sumL1 := integrable_finsetSum Finset.univ (fun permutation _ => (each permutation).1)
      refine ⟨sumL1.const_mul _, ?_⟩
      rw [integral_const_mul, integral_finsetSum _ (fun permutation _ => (each permutation).1)]
      have coefficientNonnegative : 0 ≤ definition48InverseFactorialReal
          (definition537Definition511FErrorParticleCount cls - s) := ENNReal.toReal_nonneg
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun permutation _ => (each permutation).2)) coefficientNonnegative).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        anchor.permutation_card_eq_definition511Factorial, definition48InverseFactorialReal_eq, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FErrorParticleCount cls - s)), one_mul]
    · have read : (fun head => (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal) =
          fun _ => 0 := by
        funext head
        unfold actualErrorClassPropagatedAbsoluteResidual
        rw [dite_eq_left present]
        change (if active : anchor.representative.1.data.IsFull then
          ENNReal.ofReal (definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s)) *
            ∑ permutation, ENNReal.ofReal (marginal (base cls anchor active permutation) hd positive tau
              (fun initial => |residual (molecule (base cls anchor active permutation)).data.incidence.lineCount initial|) head)
          else 0).toReal = 0
        rw [dite_eq_right full, ENNReal.toReal_zero]
      rw [read]
      exact ⟨integrable_zero _ _ _, (integral_zero _ _).trans_le nonnegative⟩
  · have read : (fun head => (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal) =
        fun _ => 0 := by
      funext head
      rw [actualErrorClassPropagatedAbsoluteResidual, dite_eq_right present, ENNReal.toReal_zero]
    rw [read]
    exact ⟨integrable_zero _ _ _, (integral_zero _ _).trans_le nonnegative⟩
end Class
end ErrorResidualBound

/-- The real budget of the original error-region absolute residual orbit.
Only this pointwise finite native PAPER budget is converted to real. -/
def actualErrorResidualBudget {d ell s : ℕ} {parameters : Definition57Parameters}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (residual : ∀ N, Configuration d N → ℝ) (head : Configuration d s) : ℝ :=
  ∑' cls : Definition511FError parameters ell s,
    (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal

/-- The actual native error residual budget has genuine L1, reads back to
the complete original ENN class/orbit sum, and satisfies its coefficient-one
literal class bound. No symmetry of the residual is used. -/
theorem actualErrorResidualBudget_spec
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (capPositive : 1 ≤ parameters.Lambda) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ) (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (actualErrorResidualBudget (parameters := parameters) (ell := ell) (s := s) hd positive tau residual) ∧
      (∀ head : Configuration d s,
        0 ≤ actualErrorResidualBudget (parameters := parameters) (ell := ell) hd positive tau residual head ∧
        ENNReal.ofReal (actualErrorResidualBudget (parameters := parameters) (ell := ell) hd positive tau residual head) =
          ∑' cls : Definition511FError parameters ell s,
            actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head) ∧
      (∫ head : Configuration d s, actualErrorResidualBudget (parameters := parameters) (ell := ell) hd positive tau residual head) ≤
        ∑' cls : Definition511FError parameters ell s,
          epsilon ^ (-(((d - 1) * (definition537Definition511FErrorParticleCount cls - s) : ℕ) : ℤ)) *
            ∫ initial : Configuration d (definition537Definition511FErrorParticleCount cls),
              |residual (definition537Definition511FErrorParticleCount cls) initial| := by
  letI : Finite (Definition511FError parameters ell s) := definition511FError_finite
  letI : Fintype (Definition511FError parameters ell s) := Fintype.ofFinite _
  have each (cls : Definition511FError parameters ell s) :=
    ErrorResidualBound.class_bound hd positive tau cls capPositive f0 finite residual inputL1
  have sumL1 := integrable_finsetSum Finset.univ (fun cls _ => (each cls).1)
  unfold actualErrorResidualBudget
  simp only [tsum_fintype]
  refine ⟨sumL1, ?_, ?_⟩
  · intro head
    refine ⟨Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg), ?_⟩
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl (fun cls _ => ENNReal.ofReal_toReal
      (ErrorResidualBound.class_finite hd positive tau cls residual head))
  · rw [integral_finsetSum _ (fun cls _ => (each cls).1)]
    exact Finset.sum_le_sum (fun cls _ => (each cls).2)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological



namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped BigOperators

noncomputable section

/-- Public literal reader of the established real error-residual class
bound. Only the original finite native PAPER residual budget is used. -/
theorem actualErrorClassPropagatedAbsoluteResidual_L1_bound
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (cls : Definition511FError parameters ell s) (capPositive : 1 ≤ parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ)
    (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (fun head =>
      (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal) ∧
      (∫ head, (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal) ≤
        epsilon ^ (-(((d - 1) * (definition537Definition511FErrorParticleCount cls - s) : ℕ) : ℤ)) *
          ∫ initial : Configuration d (definition537Definition511FErrorParticleCount cls),
            |residual (definition537Definition511FErrorParticleCount cls) initial| := by
  simpa only [ErrorResidualBound.classBound] using
    ErrorResidualBound.class_bound hd positive tau cls capPositive f0 finite residual inputL1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
