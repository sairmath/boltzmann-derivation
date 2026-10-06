module

public import Boltzmann.HardSphere.Section5ActualCorrelationExpansion
public import Boltzmann.HardSphere.Section5ActualRegularClassMarkedExpansion
public import Boltzmann.HardSphere.Section5ActualCoherentTensorMarkedInput
public import Boltzmann.HardSphere.Section5ActualNextCoherentCumulant

/-!
# One actual correlation step with the coherent next cumulant

The only expansion input is the actual previous correlation formula at every
particle count, with its original residual and genuine input L1. The complete
literal tensor sum reads into each native regular molecule by its finite label
bijection. The existing regular-class marked expansion, the complete class
product sum, and the actual one-layer correlation expansion then combine.

The residual is the unchanged previous residual propagated by the original
signed operators. The additional one-layer error is the original actual
error, with its already proved original-class bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualCorrelationCoherentRecurrence
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal BigOperators
noncomputable section

section NativeTensor
variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  (M : Definition57ExactFAtRoot parameters ell Q)
  (bounds : ∀ line, M.1.labels line ∈ Finset.Icc 1 M.1.data.incidence.lineCount)
  (labelsFull : M.1.labels.labelSet = Finset.Icc 1 M.1.data.incidence.lineCount)

private def nativeLabels : Fin M.1.data.incidence.lineCount ≃
    Definition46ParticleLabel M.1.data.incidence.lineCount :=
  Equiv.ofBijective (fun index => ⟨M.1.labels (Identity.equivFin.symm index), bounds _⟩) (by
    constructor
    · intro first second equal
      exact Identity.equivFin.symm.injective (M.1.labels.injective (congrArg Subtype.val equal))
    · intro label
      obtain ⟨line, same⟩ := (M.1.labels.mem_labelSet label.1).mp (labelsFull.symm ▸ label.2)
      refine ⟨Identity.equivFin line, Subtype.ext ?_⟩
      simpa only [Equiv.symm_apply_apply] using same)

include bounds labelsFull in
private theorem native_tensor_read {d : ℕ} (fA : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (initial : Configuration d M.1.data.incidence.lineCount) :
    actualCoherentTensorDensity M.1.data.incidence.lineCount fA cumulant
        ((paperConfigurationMeasurableEquiv d M.1.data.incidence.lineCount).symm initial) =
      ∑' H : {H : Finset ℕ // H ∈ M.1.labels.labelSet.powerset},
        definition514MarkedEquation542Input d
          ⟨M, H.1, Finset.mem_powerset.mp H.2⟩ fA (cumulant.coherent.value H.1) initial := by
  let labels := nativeLabels M bounds labelsFull
  let paper := (paperConfigurationMeasurableEquiv d M.1.data.incidence.lineCount).symm initial
  let physical : Definition51FullConfiguration d M.1.data.incidence.lineCount :=
    fun label => initial (labels.symm label)
  let permutation := labels.symm.trans (paperParticleLabelEquivFin M.1.data.incidence.lineCount).symm
  have physical_read : (fun label => paper (permutation label)) = physical := by
    funext label
    change (paperConfigurationMeasurableEquiv d M.1.data.incidence.lineCount).symm initial
      ((paperParticleLabelEquivFin M.1.data.incidence.lineCount).symm (labels.symm label)) = _
    rw [paperConfigurationMeasurableEquiv_symm_apply, Equiv.apply_symm_apply]
  have native_read : canonicalPhysicalInput (definition514ExactFAtRootOneLayerMolecule M)
      bounds physical = initial := by
    funext index
    let line : M.1.data.incidence.Line := Identity.equivFin.symm index
    have read := canonicalPhysicalInput_line (definition514ExactFAtRootOneLayerMolecule M)
      bounds physical line
    change canonicalPhysicalInput (definition514ExactFAtRootOneLayerMolecule M) bounds physical
      (Identity.equivFin line) = initial index
    rw [read]
    change initial (labels.symm (labels index)) = initial index
    rw [Equiv.symm_apply_apply]
  have tensor := actualCoherentTensorDensity_eq_markedInputSum M bounds labelsFull fA cumulant physical
  rw [native_read] at tensor
  have symmetric := actualCoherentTensorDensity_symmetric M.1.data.incidence.lineCount
    fA cumulant permutation paper
  have readTensor := congrArg
    (fun configuration : Definition51FullConfiguration d M.1.data.incidence.lineCount =>
      actualCoherentTensorDensity M.1.data.incidence.lineCount fA cumulant configuration)
    physical_read
  exact symmetric.symm.trans (readTensor.trans tensor)
end NativeTensor

section ActualOrbit
variable {ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (cls : Definition511F parameters ell s)

private abbrev Anchor := Definition537PhysicalRegularTailPlacementAnchor cls
  (definition537PhysicalRegularNormalizedAdmissibleTailSubset (definition537Definition511FParticleCount cls - s) cls le_rfl)

private abbrev base (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  regularAnchorFullSectorClass cls le_rfl anchor full permutation (definition537Definition511FParticleCount cls - s) le_rfl

private abbrev split (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit two (fullRegularRetainedPair
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (base cls anchor full permutation))

private abbrev small (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  fullRegularRetainedPair_regular
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (base cls anchor full permutation)

private abbrev roots (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit_hasPaperRoots two (fullRegularRetainedPair
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (base cls anchor full permutation))

private abbrev owner (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  (canonicalSourceSplit (split two cls anchor full permutation)).retainedOwnerMolecule
    (small two cls anchor full permutation)

private theorem owner_count (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    (owner two cls anchor full permutation).1.data.incidence.lineCount =
      s + (definition537Definition511FParticleCount cls - s) := by
  let source := split two cls anchor full permutation
  let bounded := small two cls anchor full permutation
  let rooted := roots two cls anchor full permutation
  let physical := (canonicalSourceSplit source).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ rooted)
  have native := (regularAnchorFullSectorClass_native cls le_rfl anchor full permutation
    (definition537Definition511FParticleCount cls - s) le_rfl two).2
  have contains := definition537_rootIndex_le_definition511FParticleCount cls
  exact (physical.dataIso.lineCount_eq.trans native).trans (by omega)

private theorem owner_bounds (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (line : (owner two cls anchor full permutation).1.data.incidence.Line) :
    (owner two cls anchor full permutation).1.labels line ∈
      Finset.Icc 1 (owner two cls anchor full permutation).1.data.incidence.lineCount := by
  have original := markedActualRootedBounds (split two cls anchor full permutation)
    (small two cls anchor full permutation) (roots two cls anchor full permutation) line
  exact (Iff.of_eq (congrArg (fun n => (owner two cls anchor full permutation).1.labels line ∈ Finset.Icc 1 n)
    (owner_count two cls anchor full permutation))).mpr original

private theorem owner_labels_full (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    (owner two cls anchor full permutation).1.labels.labelSet =
      Finset.Icc 1 (owner two cls anchor full permutation).1.data.incidence.lineCount := by
  apply Finset.eq_of_subset_of_card_le
  · intro label member
    obtain ⟨line, rfl⟩ := ((owner two cls anchor full permutation).1.labels.mem_labelSet label).mp member
    exact owner_bounds two cls anchor full permutation line
  · simp only [LineLabeling.card_labelSet, Nat.card_Icc, Nat.add_sub_cancel]
    exact (owner two cls anchor full permutation).1.data.incidence.particleLineNumber_eq_lineCount.ge
end ActualOrbit

/-- The original actual next correlation satisfies the full coherent
recurrence. Previous residuals are propagated unchanged; the new one-layer
error and its original error-class estimate are both retained. -/
theorem ae_actualCorrelation_coherent_recurrence
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (ellPositive : 1 ≤ ell) (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (capNext : caps (L + 1) = parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (residual : ∀ N, Configuration d N → ℝ) (residualL1 : ∀ N, Integrable (residual N))
    (previousExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0) N initial =
        actualCoherentTensorDensity N fA cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 (L + 1) f0) s head =
        (∑' H : {H : Finset ℕ // H ⊆ Finset.Icc 1 s},
          (actualNextLayerCoherentCumulant (ell := ell) two hd positive tau fA cumulant).coherent.value H.1
              (fun label => (paperConfigurationMeasurableEquiv d s).symm head ⟨label.1, H.2 label.2⟩) *
            ∏ root : {root : ℕ // root ∈ Finset.Icc 1 s \ H.1},
              actualNextLayerFactor parameters ell two hd positive tau fA
                ((paperConfigurationMeasurableEquiv d s).symm head
                  ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩)) +
          (∑' cls : Definition511F parameters ell s,
            actualRegularClassPropagatedResidual two hd positive tau cls residual head) +
          actualOneLayerCorrelationError (ell := ell) two hd positive tau caps L f0 head ∧
      |actualOneLayerCorrelationError (ell := ell) two hd positive tau caps L f0 head| ≤
        ∑' cls : Definition511FError parameters ell s,
          actualErrorCorrelationClassTerm hd positive tau caps L f0 cls head := by
  letI : Finite (Definition511F parameters ell s) := definition511F_finite
  letI : Fintype (Definition511F parameters ell s) := Fintype.ofFinite _
  have each (cls : Definition511F parameters ell s) :=
    ae_actualRegularCorrelationClassTerm_markedExpansion two hd positive tau caps L f0 cls finite
      fA factorL1 cumulant previousL1 residual residualL1 (by
        intro present full permutation
        let anchor := Classical.choice present
        let M := owner two cls anchor full permutation
        have read := native_tensor_read M (owner_bounds two cls anchor full permutation)
          (owner_labels_full two cls anchor full permutation) fA cumulant
        filter_upwards [previousExpansion M.1.data.incidence.lineCount] with initial equal
        have tensor := read initial
        have equal' : actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            M.1.data.incidence.lineCount initial =
          actualCoherentTensorDensity M.1.data.incidence.lineCount fA cumulant
            ((paperConfigurationMeasurableEquiv d M.1.data.incidence.lineCount).symm initial) +
              residual M.1.data.incidence.lineCount initial := equal
        rw [← tsum_fintype (L := .unconditional _)]
        exact equal'.trans
          (congrArg (fun value => value + residual M.1.data.incidence.lineCount initial) tensor))
  have productSum := ae_actualRegularClassMarkedProducts_sum_eq_coherent_nextLayer
    (parameters := parameters) (ell := ell) two hd positive tau fA cumulant
    ellPositive f0 finite factorL1 previousL1 s
  filter_upwards [ae_actualCorrelation_expansion (s := s) two hd positive tau ellPositive
    caps L capPositive capNext f0 finite, ae_all_iff.mpr each, productSum]
      with head original marked products
  refine ⟨original.1.trans ?_, original.2⟩
  have sum : (∑' cls : Definition511F parameters ell s,
      actualRegularCorrelationClassTerm two hd positive tau caps L f0 cls head) =
      (∑' cls : Definition511F parameters ell s,
        actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head) +
      (∑' cls : Definition511F parameters ell s,
        actualRegularClassPropagatedResidual two hd positive tau cls residual head) := by
    simp only [tsum_fintype]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun cls _ => marked cls)
  rw [sum, products]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualCorrelationCoherentRecurrence
