module

public import Boltzmann.HardSphere.Section5InitialGainErrorSourceTarget
public import Boltzmann.HardSphere.Section5InitialGainErrorHistoryIntegral

/-!
# The actual exceptional error in its finite gain-preserving whole image

Keep the original class, every previous H and every corrected full prefix.
The proved complete PAPER orbit collapse already supplies the identity
retained endpoint. Each actual source reaches its own decorated whole Q,
and the proved source injection reindexes this sum once per attained class.
Weights are defined only on this true finite image using its unique source;
no coordinate-invariance assertion or extension outside the image is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorWholeSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperSum
open Section5InitialGainErrorPaperBound Section5InitialGainErrorSourceTarget
open Section5InitialGainErrorHistoryIntegral Section5ActualErrorSplit
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
  (two : 2 ≤ ell.1) (hd : 2 ≤ d)
  (compatible : parameters.DimensionCompatible d) (terminalRootCap : s ≤ parameters.A ell.1)

private abbrev Anchor (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  Definition537PhysicalErrorTailPlacementAnchor cls
    (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)
private abbrev present (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Classical.choose cls.2
private abbrev anchor (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Classical.choice (present cls)
private theorem anchor_full (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    (anchor cls).representative.1.data.IsFull := Classical.choose_spec cls.2
private abbrev terminal (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  (fullErrorRetainedOneLayer (identityRetained cls)).molecule

private instance errorFinite : Finite
    (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := definition511FError_finite
private instance errorFintype : Fintype
    (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := Fintype.ofFinite _
private instance supportedFintype : Fintype (SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Subtype.fintype (fun cls => ∃ present : Nonempty (Anchor cls),
    (Classical.choice present).representative.1.data.IsFull)
private instance prefixFinite (H : Finset ℕ) : Finite (FullSource parameters (prefixLayer two) H) := by
  letI := sourceChoice_finite (normalizedSections parameters) (ell.1 - 1) H
  infer_instance
private instance prefixFintype (H : Finset ℕ) : Fintype (FullSource parameters (prefixLayer two) H) :=
  Fintype.ofFinite _
private instance sourceFintype : Fintype (Source (s := s) two) := Sigma.instFintype

private def sourceForImage
    (target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalRootCap)) : Source (s := s) two :=
  Classical.choose (Finset.mem_image.mp target.2)

private theorem sourceForImage_class
    (target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalRootCap)) :
    identitySourceToRootClass two hd compatible terminalRootCap
        (sourceForImage two hd compatible terminalRootCap target) = target.1 :=
  (Classical.choose_spec (Finset.mem_image.mp target.2)).2

private def sourceImageEquiv :
    Source (s := s) two ≃ ↥(identitySourceTargetImage two hd compatible terminalRootCap) where
  toFun source := ⟨identitySourceToRootClass two hd compatible terminalRootCap source,
    by
      apply Finset.mem_image.mpr
      refine ⟨source, ?_, rfl⟩
      simp only [Finset.mem_univ]⟩
  invFun := sourceForImage two hd compatible terminalRootCap
  left_inv _source := identitySourceToRootClass_injective two hd compatible terminalRootCap
    (sourceForImage_class two hd compatible terminalRootCap _)
  right_inv target := Subtype.ext (sourceForImage_class two hd compatible terminalRootCap target)

/-- On the actual finite image, choose its unique source's decorated whole,
with the same complete initial gains and original terminal root labels. -/
def errorSourceImageRepresentative
    (target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalRootCap)) :
    InitialGainExactFErrorRootRepresentative (parameters.fParameters ell) (Finset.Icc 1 s) :=
  identitySourceTargetRepresentative two hd compatible terminalRootCap
    (sourceForImage two hd compatible terminalRootCap target)

/-- The selected representative has exactly this gain-preserving class,
the original bounded error qualification, fullness and literal roots. -/
theorem errorSourceImageRepresentative_spec
    (target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalRootCap)) :
    Quotient.mk _ (errorSourceImageRepresentative two hd compatible terminalRootCap target) = target.1 ∧
      (errorSourceImageRepresentative two hd compatible terminalRootCap target).1.ExactIsFErrorRepresentativeBounded
        (parameters.fParameters ell) ∧
      (errorSourceImageRepresentative two hd compatible terminalRootCap target).1.molecule.data.IsFull ∧
      (errorSourceImageRepresentative two hd compatible terminalRootCap target).1.molecule.labels.rootLabelSet
        (errorSourceImageRepresentative two hd compatible terminalRootCap target).1.molecule.data.layers = Finset.Icc 1 s :=
  ⟨sourceForImage_class two hd compatible terminalRootCap target,
    (errorSourceImageRepresentative two hd compatible terminalRootCap target).2⟩

private theorem mark_positive (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s))
    (H : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset}) :
    ∀ label ∈ H.1, 1 ≤ label := by
  intro label member
  obtain ⟨line, named⟩ := ((terminal cls).labels.mem_labelSet label).mp
    (Finset.mem_powerset.mp H.2 member)
  rw [← named]
  exact (Finset.mem_Icc.mp (fullErrorRetained_labelBounds (identityRetained cls) line)).1

private def sourceRoot (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s))
    (head : Configuration d s) : MoleculeRootConfiguration d (terminal cls).data :=
  remark513PaperConfigurationToMoleculeRoot (terminal cls) s
    (fullErrorRetainedRepresentative_conditions (identityRetained cls)).1.1.1.2.2.1
    ((paperConfigurationMeasurableEquiv d s).symm head)

private theorem pull_roots (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s))
    {P : MoleculeRootConfiguration d (terminal cls).data → Prop}
    (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume, P (sourceRoot cls head) := by
  let roots := (fullErrorRetainedRepresentative_conditions (identityRetained cls)).1.1.1.2.2.1
  let index := (remark513RootLineEquivPaperParticleLabel (terminal cls) s roots).trans (paperParticleLabelEquivFin s)
  have pulled := (volume_measurePreserving_piCongrLeft (fun _ : RootLine (terminal cls).data.layers => PhasePoint d)
    index.symm).quasiMeasurePreserving.ae good
  filter_upwards [pulled] with head law
  have read : MeasurableEquiv.piCongrLeft (fun _ : RootLine (terminal cls).data.layers => PhasePoint d) index.symm head =
      sourceRoot cls head := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine (terminal cls).data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate]
    change head _ = remark513PaperConfigurationToMoleculeRoot (terminal cls) s roots
      ((paperConfigurationMeasurableEquiv d s).symm head) line
    rw [remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  exact read ▸ law

variable {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (leaf : Equation571InitialGainForest H0), leaf.Edge → InitialLinkBoundaryConvention)

private def sourceRow (source : Source (s := s) two) (head : Configuration d s) : ℝ≥0∞ :=
  errorSourceTerminalGeometricRow two (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) (mark_positive source.1 source.2.1) source.2.2
    hd positive tau fA (boundaries _ (forest (normalizedSections parameters) source.2.2.1))
    (sourceRoot source.1 head)

private def sourceWholeValue (source : Source (s := s) two) (head : Configuration d s) : ℝ≥0∞ :=
  errorSourceWholeGeometricMajorant two (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 source.2.2.2 hd positive tau fA
    (boundaries _ (forest (normalizedSections parameters) source.2.2.1)) (sourceRoot source.1 head)

/-- The actual whole-Q integral of the unique source representative. It
is defined only on the true finite image, with no artificial outside value. -/
def errorSourceImageWholeGeometricMajorant
    (target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalRootCap))
    (head : Configuration d s) : ℝ≥0∞ :=
  sourceWholeValue two hd positive tau fA boundaries
    (sourceForImage two hd compatible terminalRootCap target) head

private theorem whole_sum_reindex (head : Configuration d s) :
    (∑ source : Source (s := s) two, sourceWholeValue two hd positive tau fA boundaries source head) =
      ∑ target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalRootCap),
        errorSourceImageWholeGeometricMajorant two hd compatible terminalRootCap positive tau fA boundaries target head := by
  symm
  exact (sourceImageEquiv two hd compatible terminalRootCap).symm.sum_comp
    (fun source => sourceWholeValue two hd positive tau fA boundaries source head)

private theorem supported_row_read
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) (head : Configuration d s) :
    actualErrorClassPrefixSourceRow two hd positive tau fA boundaries cls.1 head =
      ∑ H : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset},
        ∑ source : FullSource parameters (prefixLayer two) H.1,
          sourceRow two hd positive tau fA boundaries ⟨cls, H, source⟩ head := by
  rw [actualErrorClassPrefixSourceRow, dite_eq_left (present cls), dite_eq_left (anchor_full cls)]
  rfl

private theorem unsupported_row_zero
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (unsupported : ¬∃ present : Nonempty (Anchor cls),
      (Classical.choice present).representative.1.data.IsFull) (head : Configuration d s) :
    actualErrorClassPrefixSourceRow two hd positive tau fA boundaries cls head = 0 := by
  by_cases present : Nonempty (Anchor cls)
  · have notFull : ¬(Classical.choice present).representative.1.data.IsFull :=
      fun full => unsupported ⟨present, full⟩
    rw [actualErrorClassPrefixSourceRow, dite_eq_left present, dite_eq_right notFull]
  · rw [actualErrorClassPrefixSourceRow, dite_eq_right present]

private theorem class_sum_eq_source_sum (head : Configuration d s) :
    (∑' cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
      actualErrorClassPrefixSourceRow two hd positive tau fA boundaries cls head) =
        ∑ source : Source (s := s) two, sourceRow two hd positive tau fA boundaries source head := by
  rw [tsum_fintype]
  let value := fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    actualErrorClassPrefixSourceRow two hd positive tau fA boundaries cls head
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
      ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull) value
  have vanish : (∑ cls : {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
      ¬∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}, value cls.1) = 0 := by
    apply Finset.sum_eq_zero
    intro cls _
    exact unsupported_row_zero two hd positive tau fA boundaries cls.1 cls.2 head
  rw [vanish, add_zero] at split
  calc
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s), value cls.1 := split.symm
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
        ∑ H : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset},
          ∑ source : FullSource parameters (prefixLayer two) H.1,
            sourceRow two hd positive tau fA boundaries ⟨cls, H, source⟩ head := by
      apply Finset.sum_congr rfl
      intro cls _
      exact supported_row_read two hd positive tau fA boundaries cls head
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro cls _
      rw [Fintype.sum_sigma]

/-- Every term of the actual complete class/H/prefix sum reaches its same
decorated whole Q, and each attained class occurs once. No geometric L1,
target estimate or unbounded previous-layer induction premise is used. -/
theorem ae_prefixSourceRows_le_imageWholeSum :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑' cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
        actualErrorClassPrefixSourceRow two hd positive tau fA boundaries cls head) ≤
      ∑ target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalRootCap),
        errorSourceImageWholeGeometricMajorant two hd compatible terminalRootCap positive tau fA boundaries target head := by
  have each := ae_all_iff.mpr (fun source : Source (s := s) two =>
    pull_roots source.1
      (ae_errorSourceTerminalGeometricRow_le_wholeMajorant two (identityRetained source.1) source.2.1.1
        (Finset.mem_powerset.mp source.2.1.2) (mark_positive source.1 source.2.1) source.2.2
        hd positive tau fA (boundaries _ (forest (normalizedSections parameters) source.2.2.1))))
  filter_upwards [each] with head good
  rw [class_sum_eq_source_sum]
  apply le_trans (Finset.sum_le_sum (fun source _ => good source))
  exact (whole_sum_reindex two hd compatible terminalRootCap positive tau fA boundaries head).le

/-- The original actual Err1 reaches its finite gain-preserving whole
image. The same normalized cumulant, prior cutoff, source L1, previous
expansion and residual are consumed by the existing PAPER estimate. -/
theorem ae_actualNextErrorOne_le_imageWholeSum
    (twoCap : 2 ≤ parameters.Lambda ell.1) (small : epsilon ≤ 1)
    (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
    (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (residual : ∀ N, Configuration d N → ℝ) (residualL1 : ∀ N, Integrable (residual N))
    (previousExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive parameters.Lambda parameters.Gamma tau.1
            (ell.1 - 1) f0) N initial =
        actualCoherentTensorDensity N (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial)
    (inductionBound : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
      H.card ≤ parameters.A (ell.1 - 1) →
      ∀ᵐ root : LabelConfiguration d H ∂volume,
        |cumulant.coherent.value H root| ≤ fullSourcePaperSum parameters (prefixLayer two)
          hd positive tau fA boundaries H positiveH root) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualNextErrorOne
        (parameters := parameters.definition57ParametersAt ell) (ell := ell.1)
        twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual head| ≤
      ∑ target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalRootCap),
        errorSourceImageWholeGeometricMajorant two hd compatible terminalRootCap positive tau fA boundaries target head := by
  have paper := ae_actualNextErrorOne_le_prefixSourceRows two twoCap hd compatible terminalRootCap
    positive small tau fA boundaries prefixCap f0 finite initialL1 prefixFactorL1 terminalFactorL1
    cumulant previousL1 residual residualL1 previousExpansion inductionBound
  have whole := ae_prefixSourceRows_le_imageWholeSum two hd compatible terminalRootCap
    positive tau fA boundaries
  filter_upwards [paper, whole] with head paperBound wholeBound
  exact paperBound.trans wholeBound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorWholeSum

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorWholeSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorHistoryIntegral
open Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open scoped BigOperators ENNReal
noncomputable section

/-- Reindex the values of the individual whole-Q integrals by the proved
coefficient-one finite source image; no measurability of Q is required. -/
theorem errorSourceWholeIntegral_sum_eq_image_sum
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
    (two : 2 ≤ ell.1) (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
    (terminalCap : s ≤ parameters.A ell.1)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundaries : ∀ H0 (leaf : Equation571InitialGainForest H0), leaf.Edge → InitialLinkBoundaryConvention) :
    (∑ source : Source (s := s) two, ∫⁻ head : Configuration d s,
      errorSourceWholeGeometricMajorant two (identityRetained source.1) source.2.1.1
        (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 source.2.2.2 hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) source.2.2.1))
        (remark513PaperConfigurationToMoleculeRoot
          (fullErrorRetainedOneLayer (identityRetained source.1)).molecule s
          (fullErrorRetainedRepresentative_conditions (identityRetained source.1)).1.1.1.2.2.1
          ((paperConfigurationMeasurableEquiv d s).symm head))) =
      ∑ target : ↥(identitySourceTargetImage (s := s) two hd compatible terminalCap),
        ∫⁻ head : Configuration d s,
          errorSourceImageWholeGeometricMajorant two hd compatible terminalCap positive tau fA boundaries target head := by
  symm
  exact (sourceImageEquiv two hd compatible terminalCap).symm.sum_comp
    (fun source => ∫⁻ head : Configuration d s, sourceWholeValue two hd positive tau fA boundaries source head)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorWholeSum
