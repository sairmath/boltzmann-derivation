module

public import Boltzmann.HardSphere.Section5ActualRegularClassMarkedExpansion
public import Boltzmann.HardSphere.Section5ActualSingleOrbitIntegrable

/-!
# The actual regular propagation has its literal finite-class L1 bound

Keep the complete signed native operator and every original nonroot
permutation. Its existing contraction survives the actual line chart and
the root marginal. The complete permutation count cancels the printed
inverse factorial in the upper bound, without any symmetry of the input
residual. Each class retains its own actual particle count.

This is the analytic finite-class bound. No logarithmic enumeration bound
or replacement of a class's particle count by the root count is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualPropagationBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

section OneSplit
variable {d N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev ownerRoots := definition57ExactFAtRoot_rootLabelSet_eq (owner split small)
private def ownerIso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule
    (owner split small).1 :=
  (canonicalSourceSplit split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)

private def nativeChart : Configuration d (owner split small).1.data.incidence.lineCount ≃ᵐ
    Configuration d (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount where
  toEquiv := (ownerIso split small roots).dataIso.configurationEquiv d
  measurable_toFun := Measurable.of_eval (fun _ => measurable_pi_apply _)
  measurable_invFun := Measurable.of_eval (fun _ => measurable_pi_apply _)

private theorem nativeChart_preserving : MeasurePreserving (nativeChart (d := d) split small roots) :=
  moleculeDataIso_configurationEquiv_measurePreserving (ownerIso split small roots).dataIso d

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

include f0 finite in
private theorem native_bound
    (density : Configuration d (owner split small).1.data.incidence.lineCount → ℝ)
    (inputL1 : Integrable density) :
    Integrable (markedActualNativeRetainedOperator split small roots hd positive tau density) ∧
      (∫ output, |markedActualNativeRetainedOperator split small roots hd positive tau density output|) ≤
        ∫ initial, |density initial| := by
  let chart := nativeChart (d := d) split small roots
  have preserving : MeasurePreserving chart := nativeChart_preserving split small roots
  let input := fun initial => density (chart.symm initial)
  have inputL1' : Integrable input := (preserving.symm chart).integrable_comp_of_integrable inputL1
  have original := retainedNativeOperator_L1_bound hd positive tau split small f0 finite input inputL1'
  let output := phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split)
    Identity.equivFin hd positive tau initial tau.1)
    (fun initial => retainedNativePenroseWeight hd positive tau split small initial * input initial)
  have read : markedActualNativeRetainedOperator split small roots hd positive tau density = output ∘ chart := rfl
  rw [read]
  refine ⟨preserving.integrable_comp_of_integrable original.1, ?_⟩
  change (∫ point, |output (chart point)|) ≤ _
  rw [preserving.integral_comp chart.measurableEmbedding (fun point => |output point|)]
  exact original.2.trans_eq ((preserving.symm chart).integral_comp chart.symm.measurableEmbedding
    (fun initial => |density initial|))

private def rootIntegral
    (density : Configuration d (owner split small).1.data.incidence.lineCount → ℝ)
    (head : Configuration d s) : ℝ :=
  associatedIntegralEpsilonFactor d (owner split small).1.data epsilon *
    ∫ nonroot, markedActualNativeRetainedOperator split small roots hd positive tau density
      (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot (owner split small).1 s (ownerRoots split small)
          ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

include f0 finite in
private theorem rootIntegral_bound
    (density : Configuration d (owner split small).1.data.incidence.lineCount → ℝ)
    (inputL1 : Integrable density) :
    Integrable (rootIntegral split small roots hd positive tau density) ∧
      (∫ head, |rootIntegral split small roots hd positive tau density head|) ≤
        associatedIntegralEpsilonFactor d (owner split small).1.data epsilon * ∫ initial, |density initial| := by
  let M := (owner split small).1
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  let operator := markedActualNativeRetainedOperator split small roots hd positive tau density
  have native := native_bound split small roots hd positive tau f0 finite density inputL1
  let coordinates := moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  have coordinatesMP := measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  let joint := fun point : MoleculeRootConfiguration d M.data × MoleculeNonrootConfiguration d M.data =>
    operator (coordinates.symm point)
  have jointL1 : Integrable joint (volume.prod volume) :=
    (coordinatesMP.symm coordinates).integrable_comp_of_integrable native.1
  let marginal := fun root : MoleculeRootConfiguration d M.data => ∫ nonroot, joint (root, nonroot)
  have marginalL1 : Integrable marginal := jointL1.integral_prod_left
  have marginalBound : (∫ root, |marginal root|) ≤ ∫ output, |operator output| := by
    calc
      _ ≤ ∫ root, ∫ nonroot, |joint (root, nonroot)| := by
        apply integral_mono marginalL1.abs jointL1.abs.integral_prod_left
        intro root
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun nonroot => joint (root, nonroot))
      _ = _ := (integral_integral jointL1.abs).trans
        ((coordinatesMP.symm coordinates).integral_comp coordinates.symm.measurableEmbedding
          (fun output => |operator output|))
  let rootIndex := (remark513RootLineEquivPaperParticleLabel M s (ownerRoots split small)).trans
    (paperParticleLabelEquivFin s)
  let rootChart := MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) rootIndex.symm
  have rootMP : MeasurePreserving rootChart := volume_measurePreserving_piCongrLeft _ rootIndex.symm
  have rootRead (head : Configuration d s) : rootChart head =
      remark513PaperConfigurationToMoleculeRoot M s (ownerRoots split small)
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply rootIndex.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (rootIndex line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  have read : rootIntegral split small roots hd positive tau density =
      fun head => associatedIntegralEpsilonFactor d M.data epsilon * marginal (rootChart head) := by
    funext head
    rw [rootRead]
    rfl
  rw [read]
  refine ⟨(rootMP.integrable_comp_of_integrable marginalL1).const_mul _, ?_⟩
  simp_rw [abs_mul, abs_of_nonneg (associatedIntegralEpsilonFactor_pos positive).le]
  rw [integral_const_mul, rootMP.integral_comp rootChart.measurableEmbedding (fun root => |marginal root|)]
  exact mul_le_mul_of_nonneg_left (marginalBound.trans native.2)
    (associatedIntegralEpsilonFactor_pos positive).le
end OneSplit

private abbrev Anchor {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511F parameters ell s) := Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset
        (definition537Definition511FParticleCount cls - s) cls le_rfl)

section ClassOrbit
variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (cls : Definition511F parameters ell s)

private abbrev base (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  regularAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FParticleCount cls - s) le_rfl
private abbrev orbitSplit (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit two (fullRegularRetainedPair
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (base cls anchor full permutation))
private abbrev orbitSmall (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  fullRegularRetainedPair_regular
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (base cls anchor full permutation)
private abbrev orbitRoots (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit_hasPaperRoots two (fullRegularRetainedPair
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (base cls anchor full permutation))

private theorem owner_count (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    (owner (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation)).1.data.incidence.lineCount =
      definition537Definition511FParticleCount cls :=
  (ownerIso (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation)
    (orbitRoots two cls anchor full permutation)).dataIso.lineCount_eq.trans
      (regularAnchorFullSectorClass_native cls le_rfl anchor full permutation
        (definition537Definition511FParticleCount cls - s) le_rfl two).2

private def classBound (residual : ∀ N, Configuration d N → ℝ) : ℝ :=
  epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls - s) : ℕ) : ℤ)) *
    ∫ initial : Configuration d (definition537Definition511FParticleCount cls),
      |residual (definition537Definition511FParticleCount cls) initial|

private theorem class_bound
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ) (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (actualRegularClassPropagatedResidual two hd positive tau cls residual) ∧
      (∫ head, |actualRegularClassPropagatedResidual two hd positive tau cls residual head|) ≤
        classBound (epsilon := epsilon) cls residual := by
  have nonnegative : 0 ≤ classBound (epsilon := epsilon) cls residual :=
    mul_nonneg (zpow_pos positive _).le (integral_nonneg (fun _ => abs_nonneg _))
  by_cases present : Nonempty (Anchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · let term := fun permutation : NonrootLinePermutation anchor.representative.1 =>
        let source := orbitSplit two cls anchor full permutation
        let bounded := orbitSmall two cls anchor full permutation
        rootIntegral source bounded (orbitRoots two cls anchor full permutation) hd positive tau
          (residual (owner source bounded).1.data.incidence.lineCount)
      have each (permutation : NonrootLinePermutation anchor.representative.1) :
          Integrable (term permutation) ∧ (∫ head, |term permutation head|) ≤
            classBound (epsilon := epsilon) cls residual := by
        let source := orbitSplit two cls anchor full permutation
        let bounded := orbitSmall two cls anchor full permutation
        let M := owner source bounded
        have boundedIntegral := rootIntegral_bound source bounded (orbitRoots two cls anchor full permutation)
          hd positive tau f0 finite (residual M.1.data.incidence.lineCount) (inputL1 _)
        have count : M.1.data.incidence.lineCount = definition537Definition511FParticleCount cls :=
          owner_count two cls anchor full permutation
        have nonroot := nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
          M.1 s (ownerRoots source bounded)
        have particles := M.1.data.incidence.particleLineNumber_eq_lineCount.trans count
        rw [particles] at nonroot
        have epsilonRead : associatedIntegralEpsilonFactor d M.1.data epsilon =
            epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls - s) : ℕ) : ℤ)) := by
          unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
          rw [nonroot]
        have inputRead := congrArg (fun n => ∫ initial : Configuration d n, |residual n initial|) count
        refine ⟨boundedIntegral.1, boundedIntegral.2.trans_eq ?_⟩
        exact congrArg₂ (· * ·) epsilonRead inputRead
      have sumL1 := integrable_finsetSum Finset.univ (fun permutation _ => (each permutation).1)
      have sumBound : (∫ head, |∑ permutation, term permutation head|) ≤
          (Fintype.card (NonrootLinePermutation anchor.representative.1) : ℝ) *
            classBound (epsilon := epsilon) cls residual := by
        calc
          _ ≤ ∫ head, ∑ permutation, |term permutation head| :=
            integral_mono sumL1.abs (integrable_finsetSum Finset.univ (fun permutation _ => (each permutation).1.abs))
              (fun head => Finset.abs_sum_le_sum_abs _ _)
          _ = ∑ permutation, ∫ head, |term permutation head| :=
            integral_finsetSum _ (fun permutation _ => (each permutation).1.abs)
          _ ≤ ∑ _permutation : NonrootLinePermutation anchor.representative.1,
              classBound (epsilon := epsilon) cls residual := Finset.sum_le_sum (fun permutation _ => (each permutation).2)
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have read : actualRegularClassPropagatedResidual two hd positive tau cls residual =
          fun head => definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
            ∑ permutation, term permutation head := by
        funext head
        unfold actualRegularClassPropagatedResidual
        rw [dite_eq_left present]
        change (if active : anchor.representative.1.data.IsFull then
          definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
            ∑ permutation, rootIntegral (orbitSplit two cls anchor active permutation)
              (orbitSmall two cls anchor active permutation) (orbitRoots two cls anchor active permutation)
              hd positive tau (residual (owner (orbitSplit two cls anchor active permutation)
                (orbitSmall two cls anchor active permutation)).1.data.incidence.lineCount) head
          else 0) = _
        rw [dite_eq_left full]
      rw [read]
      refine ⟨sumL1.const_mul _, ?_⟩
      change (∫ head, |definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
        ∑ permutation, term permutation head|) ≤ _
      have coefficientNonnegative : 0 ≤ definition48InverseFactorialReal
          (definition537Definition511FParticleCount cls - s) := ENNReal.toReal_nonneg
      simp_rw [abs_mul, abs_of_nonneg coefficientNonnegative]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left sumBound coefficientNonnegative).trans_eq ?_
      rw [anchor.permutation_card_eq_definition511Factorial, definition48InverseFactorialReal_eq, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FParticleCount cls - s)), one_mul]
    · have read : actualRegularClassPropagatedResidual two hd positive tau cls residual =
          fun _ => 0 := by
        funext head
        unfold actualRegularClassPropagatedResidual
        rw [dite_eq_left present]
        change (if active : anchor.representative.1.data.IsFull then
          definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
            ∑ permutation, rootIntegral (orbitSplit two cls anchor active permutation)
              (orbitSmall two cls anchor active permutation) (orbitRoots two cls anchor active permutation)
              hd positive tau (residual (owner (orbitSplit two cls anchor active permutation)
                (orbitSmall two cls anchor active permutation)).1.data.incidence.lineCount) head
          else 0) = 0
        rw [dite_eq_right full]
      rw [read]
      simp only [abs_zero, integral_zero]
      exact ⟨integrable_zero _ _ _, nonnegative⟩
  · have read : actualRegularClassPropagatedResidual two hd positive tau cls residual =
        fun _ => 0 := by
      funext head
      exact dite_eq_right present
    rw [read]
    simp only [abs_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, nonnegative⟩
end ClassOrbit

/-- The unchanged finite regular-class propagation is genuinely L1 and is
bounded by the literal sum at each class's own particle count, with the
original epsilon exponent and coefficient one after the complete orbit. -/
theorem actualRegularPropagatedResidualSum_L1_bound
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ) (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (fun head : Configuration d s => ∑' cls : Definition511F parameters ell s,
      actualRegularClassPropagatedResidual two hd positive tau cls residual head) ∧
      (∫ head : Configuration d s, |∑' cls : Definition511F parameters ell s,
        actualRegularClassPropagatedResidual two hd positive tau cls residual head|) ≤
        ∑' cls : Definition511F parameters ell s,
          epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls - s) : ℕ) : ℤ)) *
            ∫ initial : Configuration d (definition537Definition511FParticleCount cls),
              |residual (definition537Definition511FParticleCount cls) initial| := by
  letI : Finite (Definition511F parameters ell s) := definition511F_finite
  letI : Fintype (Definition511F parameters ell s) := Fintype.ofFinite _
  have each (cls : Definition511F parameters ell s) := class_bound two hd positive tau cls f0 finite residual inputL1
  simp only [tsum_fintype]
  have sumL1 := integrable_finsetSum Finset.univ (fun cls _ => (each cls).1)
  refine ⟨sumL1, ?_⟩
  calc
    _ ≤ ∫ head : Configuration d s, ∑ cls : Definition511F parameters ell s,
        |actualRegularClassPropagatedResidual two hd positive tau cls residual head| :=
      integral_mono sumL1.abs (integrable_finsetSum Finset.univ (fun cls _ => (each cls).1.abs))
        (fun head => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ cls : Definition511F parameters ell s,
        ∫ head, |actualRegularClassPropagatedResidual two hd positive tau cls residual head| :=
      integral_finsetSum _ (fun cls _ => (each cls).1.abs)
    _ ≤ _ := Finset.sum_le_sum (fun cls _ => (each cls).2)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualPropagationBound



namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualPropagationBound

open MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped BigOperators

noncomputable section

/-- Public literal reader of the established coefficient-one regular class
bound, retaining the original class particle count and input residual. -/
theorem actualRegularClassPropagatedResidual_L1_bound
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (cls : Definition511F parameters ell s)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ)
    (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (actualRegularClassPropagatedResidual two hd positive tau cls residual) ∧
      (∫ head, |actualRegularClassPropagatedResidual two hd positive tau cls residual head|) ≤
        epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls - s) : ℕ) : ℤ)) *
          ∫ initial : Configuration d (definition537Definition511FParticleCount cls),
            |residual (definition537Definition511FParticleCount cls) initial| := by
  simpa only [classBound] using
    class_bound two hd positive tau cls f0 finite residual inputL1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualPropagationBound
