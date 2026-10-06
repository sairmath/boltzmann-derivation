module

public import Boltzmann.HardSphere.Section5ActualCoherentTensorMarkedInput
public import Boltzmann.HardSphere.Section5ActualRegularClassMarkedExpansion
public import Boltzmann.HardSphere.Section5ActualSingleOrbitIntegrable
public import Boltzmann.HardSphere.Section5CoherentNormalizedSector

/-!
# The actual tensor input gives the original regular marked products

Use the original complete signed retained operator and its finite raw
fibers. Genuine marked-input L1 supplies the nonroot finite-sum exchange,
and the actual equation-(5.60) factorization supplies each component
product. The original full-tail marginal and complete nonroot permutation
average then read this as the original normalized native sector.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

local instance tensorComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

section OneSplit
variable {d N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Marks := {H : Finset ℕ // H ∈ (owner split small).1.labels.labelSet.powerset}
private abbrev marked (H : Marks split small) : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s) :=
  ⟨owner split small, H.val, Finset.mem_powerset.mp H.property⟩
private def ownerIso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule
    (owner split small).1 :=
  (canonicalSourceSplit split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)
private abbrev ownerRoots := definition57ExactFAtRoot_rootLabelSet_eq (owner split small)
private abbrev originalRoots := (ownerIso split small roots).rootLabelSet_eq.symm.trans (ownerRoots split small)
private def rootAt (head : Configuration d s) :=
  remark513PaperConfigurationToMoleculeRoot (owner split small).1 s (ownerRoots split small)
    ((paperConfigurationMeasurableEquiv d s).symm head)

private def tensor (fA : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (initial : Configuration d (owner split small).1.data.incidence.lineCount) : ℝ :=
  ∑ H : Marks split small,
    definition514MarkedEquation542Input d (marked split small H) fA (cumulant.coherent.value H.val) initial

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def componentProduct
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (H : Marks split small) (root : MoleculeRootConfiguration d (owner split small).1.data) : ℝ :=
  let partRoots := (definition514RootConfigurationMeasurableEquiv (owner split small) H.val d).symm root
  (associatedIntegralEpsilonFactor d
      (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small H)).molecule.1.data epsilon *
    ∫ nonroot, markedActualNativeLocalOperator split small H.val roots hd positive tau none
      (definition514CanonicalMarkedComponentEquation542Input d (marked split small H) fA cumulant none)
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small H)).molecule.1.data)
        (partRoots.1, nonroot))) *
    ∏ single : Definition514SingleRoot (owner split small) H.val,
      associatedIntegralEpsilonFactor d
          (definition514CanonicalSingleEmptyMarkedComponent (marked split small H) single).molecule.1.data epsilon *
        ∫ nonroot, markedActualNativeLocalOperator split small H.val roots hd positive tau (some single)
          (definition514CanonicalMarkedComponentEquation542Input d (marked split small H) fA cumulant (some single))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              (definition514CanonicalSingleEmptyMarkedComponent (marked split small H) single).molecule.1.data)
            (partRoots.2 single, nonroot))

private theorem native_finite_sum
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (output : Configuration d (owner split small).1.data.incidence.lineCount) :
    markedActualNativeRetainedOperator split small roots hd positive tau (tensor split small fA cumulant) output =
      ∑ H : Marks split small, markedActualNativeRetainedOperator split small roots hd positive tau
        (definition514MarkedEquation542Input d (marked split small H) fA (cumulant.coherent.value H.val)) output := by
  unfold markedActualNativeRetainedOperator tensor
  have law := phaseFiberSumReal_finite_weighted_sum
    (fun initial => geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin hd positive tau initial tau.1)
    (finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning (retainedCanonicalDeletion split) Identity.equivFin tau) tau.1)
    (retainedNativePenroseWeight hd positive tau split small)
    (fun H : Marks split small => fun initial => definition514MarkedEquation542Input d
      (marked split small H) fA (cumulant.coherent.value H.val)
      (((ownerIso split small roots).dataIso.configurationEquiv d).symm initial))
    ((ownerIso split small roots).dataIso.configurationEquiv d output)
  simp only [tsum_fintype] at law
  exact law.symm

private theorem ae_tensor_component_sum
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H)) :
    ∀ᵐ root : MoleculeRootConfiguration d (owner split small).1.data ∂volume,
      associatedIntegralEpsilonFactor d (owner split small).1.data epsilon *
        (∫ nonroot, markedActualNativeRetainedOperator split small roots hd positive tau
          (tensor split small fA cumulant) (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) =
        ∑ H : Marks split small, componentProduct split small roots hd positive tau fA cumulant H root := by
  have each := ae_all_iff.mpr (fun H : Marks split small =>
    ae_markedActualEquation560_epsilonIntegral_factorization split small H.val roots hd positive tau
      (Finset.mem_powerset.mp H.property) f0 finite fA cumulant
      (definition514MarkedEquation542Input_integrable (marked split small H)
        factorL1 (previousL1 H.val)))
  filter_upwards [each] with root laws
  let perMarkIntegrand : Marks split small → MoleculeNonrootConfiguration d (owner split small).1.data → ℝ :=
    fun H nonroot => markedActualNativeRetainedOperator split small roots hd positive tau
      (definition514MarkedEquation542Input d (marked split small H) fA (cumulant.coherent.value H.val))
      (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))
  have sectionL1 (H : Marks split small) : Integrable (perMarkIntegrand H) := (laws H).1
  have inputRead :
      (∫ nonroot : MoleculeNonrootConfiguration d (owner split small).1.data,
        markedActualNativeRetainedOperator split small roots hd positive tau (tensor split small fA cumulant)
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) =
        ∫ nonroot, ∑ H : Marks split small, perMarkIntegrand H nonroot :=
    integral_congr_ae (Filter.Eventually.of_forall (fun nonroot =>
      native_finite_sum split small roots hd positive tau fA cumulant
        (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))))
  have exchange : (∫ nonroot, ∑ H : Marks split small, perMarkIntegrand H nonroot) =
      ∑ H : Marks split small, ∫ nonroot, perMarkIntegrand H nonroot :=
    integral_finsetSum Finset.univ (fun H _ => sectionL1 H)
  have scale : associatedIntegralEpsilonFactor d (owner split small).1.data epsilon *
        (∑ H : Marks split small, ∫ nonroot, perMarkIntegrand H nonroot) =
      ∑ H : Marks split small, associatedIntegralEpsilonFactor d (owner split small).1.data epsilon *
        ∫ nonroot, perMarkIntegrand H nonroot := Finset.mul_sum _ _ _
  exact ((congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d (owner split small).1.data epsilon * value)
    (inputRead.trans exchange)).trans scale).trans (Finset.sum_congr rfl (fun H _ => (laws H).2))

private theorem ae_paper_tensor_component_sum
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H)) :
    ∀ᵐ head : Configuration d s ∂volume,
      associatedIntegralEpsilonFactor d (owner split small).1.data epsilon *
        (∫ nonroot, markedActualNativeRetainedOperator split small roots hd positive tau
          (tensor split small fA cumulant)
          (assembleMoleculeConfiguration Identity.equivFin (rootAt split small head, nonroot))) =
        ∑ H : Marks split small,
          componentProduct split small roots hd positive tau fA cumulant H (rootAt split small head) := by
  let emptyMarked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s) :=
    ⟨owner split small, ∅, Finset.empty_subset _⟩
  have original := (definition514RootConfigurationOfLabels_measurePreserving emptyMarked d).quasiMeasurePreserving.ae
    (ae_tensor_component_sum split small roots hd positive tau f0 finite fA factorL1 cumulant previousL1)
  have pulled := ((measurePreserving_paperConfigurationToConfiguration d s).symm
    (paperConfigurationMeasurableEquiv d s)).quasiMeasurePreserving.ae original
  exact pulled

private theorem tensor_marginal_readback
    (labelsFull : (owner split small).1.labels.labelSet = Finset.Icc 1 N)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (native : Configuration d (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount) :
    (∫ complement : Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset N (retainedCanonicalOneLayer split).molecule),
      actualCoherentTensorDensity N fA cumulant
        ((canonicalProductCoordinates (retainedCanonicalOneLayer split) (retainedCanonical_labelBounds split) d).symm
          (native, complement))) =
      tensor split small fA cumulant (((ownerIso split small roots).dataIso.configurationEquiv d).symm native) := by
  let chart := canonicalProductCoordinates (retainedCanonicalOneLayer split) (retainedCanonical_labelBounds split) d
  let iso := (ownerIso split small roots).dataIso.configurationEquiv d
  have originalFull : (retainedCanonicalOneLayer split).molecule.labels.labelSet = Finset.Icc 1 N :=
    (ownerIso split small roots).labelSet_eq.symm.trans labelsFull
  letI : IsEmpty (Definition51ComplementLabel
      (definition510Equation517LabeledMoleculeParticleSubset N (retainedCanonicalOneLayer split).molecule)) :=
    ⟨fun label => label.property
      ((mem_definition510Equation517LabeledMoleculeParticleSubset_iff _ label.val).mpr
        (originalFull.symm ▸ label.val.property))⟩
  have read (complement : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N (retainedCanonicalOneLayer split).molecule)) :
      actualCoherentTensorDensity N fA cumulant (chart.symm (native, complement)) =
        tensor split small fA cumulant (iso.symm native) := by
    have first := congrArg Prod.fst (chart.apply_symm_apply (native, complement))
    change (canonicalProductCoordinates (retainedCanonicalOneLayer split)
      (retainedCanonical_labelBounds split) d (chart.symm (native, complement))).1 = native at first
    rw [canonicalProductCoordinates_fst] at first
    have physical := canonicalPhysicalInput_physical (retainedCanonical_labelBounds split)
      (markedActualRootedBounds split small roots) (ownerIso split small roots) (chart.symm (native, complement))
    have ownerRead : canonicalPhysicalInput (markedActualRootedOneLayer split small)
        (markedActualRootedBounds split small roots) (chart.symm (native, complement)) = iso.symm native :=
      iso.injective ((physical.symm.trans first).trans (iso.apply_symm_apply native).symm)
    have term := actualCoherentTensorDensity_eq_markedInputSum (owner split small)
      (markedActualRootedBounds split small roots) labelsFull fA cumulant (chart.symm (native, complement))
    have ownerRead' : canonicalPhysicalInput
        (definition514ExactFAtRootOneLayerMolecule (owner split small))
        (markedActualRootedBounds split small roots) (chart.symm (native, complement)) = iso.symm native := ownerRead
    rw [ownerRead'] at term
    simp only [tsum_fintype] at term
    exact term
  change (∫ complement, actualCoherentTensorDensity N fA cumulant (chart.symm (native, complement))) = _
  simp_rw [read]
  rw [Measure.volume_pi_eq_dirac]
  simp only [integral_dirac]
  rfl

end OneSplit

section Retained
variable {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))

private abbrev split := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained)
private abbrev small :
    (definition510RootedTruncatedPenroseData (retainedBaseOriginal (split (fits := fits) two retained)) fits).AllRootComponentsSmall
      parameters.Lambda (split (fits := fits) two retained).source.2.1.1 :=
  fullRegularRetainedPair_regular (s_le_N := fits) two retained
private abbrev roots := actualRealizedPairSplit_hasPaperRoots two (fullRegularRetainedPair (s_le_N := fits) two retained)

private theorem owner_labels_full
    (nativeCount : (retainedCanonicalOneLayer (split (fits := fits) two retained)).molecule.data.incidence.lineCount = s + n) :
    (owner (split (fits := fits) two retained) (small (fits := fits) two retained)).1.labels.labelSet = Finset.Icc 1 (s + n) := by
  let source := split (fits := fits) two retained
  let bounded := small (fits := fits) two retained
  have count : (owner source bounded).1.data.incidence.particleLineNumber = s + n :=
    (owner source bounded).1.data.incidence.particleLineNumber_eq_lineCount.trans
      ((ownerIso source bounded (roots (fits := fits) two retained)).dataIso.lineCount_eq.trans nativeCount)
  apply Finset.eq_of_subset_of_card_le
  · intro label member
    obtain ⟨line, rfl⟩ := ((owner source bounded).1.labels.mem_labelSet label).mp member
    exact markedActualRootedBounds source bounded (roots (fits := fits) two retained) line
  · simp only [LineLabeling.card_labelSet, Nat.card_Icc, Nat.add_sub_cancel]
    change s + n ≤ (owner source bounded).1.data.incidence.particleLineNumber
    exact count.ge

private theorem ae_retained_tensor_component_sum
    (nativeCount : (retainedCanonicalOneLayer (split (fits := fits) two retained)).molecule.data.incidence.lineCount = s + n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H)) :
    ∀ᵐ head : Configuration d s ∂volume,
      associatedIntegralEpsilonFactor d (owner (split (fits := fits) two retained) (small (fits := fits) two retained)).1.data epsilon *
        (∫ tail : Configuration d n,
          fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained
            (actualCoherentTensorDensity (s + n) fA cumulant) (actualTailAppend head tail)) =
        ∑ H : Marks (split (fits := fits) two retained) (small (fits := fits) two retained),
          componentProduct (split (fits := fits) two retained) (small (fits := fits) two retained)
            (roots (fits := fits) two retained) hd positive tau fA cumulant H
            (rootAt (split (fits := fits) two retained) (small (fits := fits) two retained) head) := by
  let source := split (fits := fits) two retained
  let bounded := small (fits := fits) two retained
  let rooted := roots (fits := fits) two retained
  let originalOperator := phaseFiberSumReal
    (fun initial => geometricTrajectory (retainedCanonicalDeletion source) Identity.equivFin hd positive tau initial tau.1)
    (fun initial => retainedNativePenroseWeight hd positive tau source bounded initial *
      tensor source bounded fA cumulant (((ownerIso source bounded rooted).dataIso.configurationEquiv d).symm initial))
  have marginal := ae_fullRegularRetainedTerm_rootMarginal (ell := ell) (fits := fits)
    two hd positive tau retained (actualCoherentTensorDensity (s + n) fA cumulant)
    (actualCoherentTensorDensity_integrable (s + n) fA cumulant factorL1 previousL1)
  have operatorRead :
      phaseFiberSumReal
        (fun initial => geometricTrajectory (retainedCanonicalDeletion source) Identity.equivFin hd positive tau initial tau.1)
        (fun initial => retainedNativePenroseWeight hd positive tau source bounded initial *
          ∫ complement : Definition51ComplementConfiguration d
              (definition510Equation517LabeledMoleculeParticleSubset (s + n) (retainedCanonicalOneLayer source).molecule),
            actualCoherentTensorDensity (s + n) fA cumulant
              ((canonicalProductCoordinates (retainedCanonicalOneLayer source)
                (retainedCanonical_labelBounds source) d).symm (initial, complement))) = originalOperator :=
    congrArg (phaseFiberSumReal
      (fun initial => geometricTrajectory (retainedCanonicalDeletion source) Identity.equivFin hd positive tau initial tau.1))
      (funext (fun initial => congrArg (fun value : ℝ => retainedNativePenroseWeight hd positive tau source bounded initial * value)
        (tensor_marginal_readback source bounded rooted
          (owner_labels_full (fits := fits) two retained nativeCount) fA cumulant initial)))
  have integralRead (head : Configuration d s) := congrArg
    (fun operator : Configuration d (retainedCanonicalOneLayer source).molecule.data.incidence.lineCount → ℝ =>
      ∫ nonroot : MoleculeNonrootConfiguration d (retainedCanonicalOneLayer source).molecule.data,
        operator (assembleMoleculeConfiguration Identity.equivFin
          (remark513PaperConfigurationToMoleculeRoot (retainedCanonicalOneLayer source).molecule s
            (originalRoots source bounded rooted) ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)))
    operatorRead
  have transport := ae_actualPaperNonrootIntegral_physical (ownerIso source bounded rooted)
    (originalRoots source bounded rooted) (ownerRoots source bounded) originalOperator
    (markedActualNativeRetainedOperator source bounded rooted hd positive tau (tensor source bounded fA cumulant))
    (Filter.Eventually.of_forall (fun _ => rfl))
  have products := ae_paper_tensor_component_sum source bounded rooted hd positive tau
    f0 finite fA factorL1 cumulant previousL1
  filter_upwards [marginal, transport, products] with head original moved product
  exact (congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d (owner source bounded).1.data epsilon * value)
    ((original.trans (integralRead head)).trans moved)).trans product

end Retained

private abbrev RegularAnchor {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511F parameters ell s) := Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset (definition537Definition511FParticleCount cls - s) cls le_rfl)

section ClassOrbit
variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (cls : Definition511F parameters ell s)

private abbrev base (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  regularAnchorFullSectorClass cls le_rfl anchor full permutation (definition537Definition511FParticleCount cls - s) le_rfl

private theorem orbit_native_count (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    (retainedCanonicalOneLayer (split (fits := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
      two (base cls anchor full permutation))).molecule.data.incidence.lineCount =
      s + (definition537Definition511FParticleCount cls - s) := by
  have result := (regularAnchorFullSectorClass_native cls le_rfl anchor full permutation
    (definition537Definition511FParticleCount cls - s) le_rfl two).2
  have fits := definition537_rootIndex_le_definition511FParticleCount cls
  exact result.trans (by omega)

private theorem orbit_epsilon (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    associatedIntegralEpsilonFactor d
      (owner (split (fits := Nat.le_add_right s (definition537Definition511FParticleCount cls - s)) two (base cls anchor full permutation))
        (small (fits := Nat.le_add_right s (definition537Definition511FParticleCount cls - s)) two (base cls anchor full permutation))).1.data epsilon =
      epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls - s) : ℕ) : ℤ)) := by
  let retained := base cls anchor full permutation
  let source := split (fits := Nat.le_add_right s (definition537Definition511FParticleCount cls - s)) two retained
  let bounded := small (fits := Nat.le_add_right s (definition537Definition511FParticleCount cls - s)) two retained
  have count : (owner source bounded).1.data.incidence.particleLineNumber =
      s + (definition537Definition511FParticleCount cls - s) :=
    (owner source bounded).1.data.incidence.particleLineNumber_eq_lineCount.trans
      ((ownerIso source bounded
        (roots (fits := Nat.le_add_right s (definition537Definition511FParticleCount cls - s)) two retained)).dataIso.lineCount_eq.trans
          (orbit_native_count two cls anchor full permutation))
  have nonroot := nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
    (owner source bounded).1 s (ownerRoots source bounded)
  rw [count, Nat.add_sub_cancel_left] at nonroot
  change epsilon ^ (-(((d - 1) * (owner source bounded).1.data.layers.nonrootLineNumber : ℕ) : ℤ)) = _
  rw [nonroot]

/-- The actual all-mark sum of the original regular class is the native
normalized tensor sector, with the literal epsilon exponent and every
original nonroot permutation. Absent and nonfull classes keep their zero
branches. Neither the current raw cumulant nor its symmetry is an input. -/
theorem ae_actualRegularClassMarkedProducts_eq_tensorSector
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H)) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head =
        epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls - s) : ℕ) : ℤ)) *
          normalizedFullRegularSectorTerm (fits := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
            two hd positive tau cls
            (actualCoherentTensorDensity (s + (definition537Definition511FParticleCount cls - s)) fA cumulant) head := by
  by_cases present : Nonempty (RegularAnchor cls)
  · let anchor := Classical.choice present
    have normalized (head : Configuration d s) := normalizedFullRegularSectorTerm_coherent
      cls le_rfl anchor two hd positive tau 0
      (actualCoherentTensorDensity (s + (definition537Definition511FParticleCount cls - s)) fA cumulant) head
    by_cases full : anchor.representative.1.data.IsFull
    · have each := ae_all_iff.mpr (fun permutation : NonrootLinePermutation anchor.representative.1 =>
        ae_retained_tensor_component_sum (fits := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
          two hd positive tau (base cls anchor full permutation) (orbit_native_count two cls anchor full permutation)
          f0 finite fA factorL1 cumulant previousL1)
      filter_upwards [each] with head terms
      rw [actualRegularClassMarkedProducts, dite_eq_left present, dite_eq_left full]
      rw [normalized head, dite_eq_left full]
      simp only [definition48InverseFactorialReal_eq, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
      rw [mul_left_comm]
      apply congrArg (fun value : ℝ => (Nat.factorial (definition537Definition511FParticleCount cls - s) : ℝ)⁻¹ * value)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro permutation _
      have term := terms permutation
      rw [orbit_epsilon two cls anchor full permutation] at term
      exact term.symm
    · exact Filter.Eventually.of_forall fun head => by
        rw [actualRegularClassMarkedProducts, dite_eq_left present, dite_eq_right full,
          normalized head, dite_eq_right full, mul_zero]
  · exact Filter.Eventually.of_forall fun head => by
      rw [actualRegularClassMarkedProducts, dite_eq_right present,
        normalizedFullRegularSectorTerm_zero_of_no_anchor cls present two hd positive tau, mul_zero]

end ClassOrbit

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
