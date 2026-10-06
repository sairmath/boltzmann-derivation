module

public import Boltzmann.HardSphere.Section5InitialGainActualErrorWholeBound

/-!
# The actual later first-error L1 bound on its finite whole-source image

Split only the genuinely integrable finite PAPER sum. Its terms are the
original identity retained endpoint, every previous subset, and every full
corrected prefix. The existing complete permutation/factorial identity is
used once. Each PAPER term is then bounded by its own terminal geometric
row and the same decorated whole Q. Finally reindex the individual integral
values by the already proved coefficient-one source injection.

The final consumer supplies the bounded prior and all L1/expansion data
from the same actual constructed state. No geometric measurability, finite
geometric integral, target estimate, or induction hypothesis is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstErrorIntegralSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere
open Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualResidualFamilyIteration Section5ActualMeasurableLayerApproximation
open Section5ActualConstructedErrorFamily Section5InitialGainActualLayerPaperBound
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperSum
open Section5InitialGainErrorPaperBound Section5InitialGainErrorSourceTarget
open Section5InitialGainErrorWholeSum Section5InitialGainErrorHistoryIntegral
open Section5ActualFullErrorPaperPriorSum Section5ActualErrorPaperOrbitCollapse
open Section5ActualErrorSplit
open Section5FullSourcePaperHistory (normalizedSections)
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
  (later : 2 ≤ ell.1) (hd : 2 ≤ d)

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
private instance prefixFinite (H : Finset ℕ) : Finite (FullSource parameters (prefixLayer later) H) := by
  letI := sourceChoice_finite (normalizedSections parameters) (ell.1 - 1) H
  infer_instance
private instance prefixFintype (H : Finset ℕ) : Fintype (FullSource parameters (prefixLayer later) H) :=
  Fintype.ofFinite _
private instance sourceFintype : Fintype (Source (s := s) later) := Sigma.instFintype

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

private theorem sourceRoot_preserving
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    MeasurePreserving (sourceRoot (d := d) cls) volume volume := by
  let roots := (fullErrorRetainedRepresentative_conditions (identityRetained cls)).1.1.1.2.2.1
  let index := (remark513RootLineEquivPaperParticleLabel (terminal cls) s roots).trans (paperParticleLabelEquivFin s)
  have read : (fun head : Configuration d s => MeasurableEquiv.piCongrLeft
      (fun _ : RootLine (terminal cls).data.layers => PhasePoint d) index.symm head) =
      sourceRoot (d := d) cls := by
    funext head line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine (terminal cls).data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate]
    change head _ = remark513PaperConfigurationToMoleculeRoot (terminal cls) s roots
      ((paperConfigurationMeasurableEquiv d s).symm head) line
    rw [remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  rw [← read]
  exact volume_measurePreserving_piCongrLeft
    (fun _ : RootLine (terminal cls).data.layers => PhasePoint d) index.symm

variable (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)

private def sourcePaper (source : Source (s := s) later) (head : Configuration d s) : ℝ :=
  fullErrorPaperPriorIntegral (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) hd parameters.epsilon_positive parameters.tau
    (fun point => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1) point|)
    (fullSourcePaperValue source.2.2 (mark_positive source.1 source.2.1) hd
      parameters.epsilon_positive parameters.tau fA (fun _ => convention))
    (sourceRoot source.1 head)

private def sourceWhole (source : Source (s := s) later) (head : Configuration d s) : ℝ≥0∞ :=
  errorSourceWholeGeometricMajorant later (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 source.2.2.2
    hd parameters.epsilon_positive parameters.tau fA (fun _ => convention) (sourceRoot source.1 head)

private def classPaper
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (head : Configuration d s) : ℝ≥0∞ :=
  if supported : ∃ present : Nonempty (Anchor cls),
      (Classical.choice present).representative.1.data.IsFull then
    ∑ H : {H : Finset ℕ // H ∈ (terminal ⟨cls, supported⟩).labels.labelSet.powerset},
      ∑ source : FullSource parameters (prefixLayer later) H.1,
        ENNReal.ofReal (sourcePaper later hd fA convention ⟨⟨cls, supported⟩, H, source⟩ head)
  else 0

private theorem class_sum_eq_source_sum (head : Configuration d s) :
    (∑' cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
      classPaper later hd fA convention cls head) =
        ∑ source : Source (s := s) later, ENNReal.ofReal (sourcePaper later hd fA convention source head) := by
  rw [tsum_fintype]
  let value := fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    classPaper later hd fA convention cls head
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
      ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull) value
  have vanish : (∑ cls : {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
      ¬∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}, value cls.1) = 0 := by
    apply Finset.sum_eq_zero
    intro cls _
    exact dite_eq_right cls.2
  rw [vanish, add_zero] at split
  calc
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s), value cls.1 := split.symm
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
        ∑ H : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset},
          ∑ source : FullSource parameters (prefixLayer later) H.1,
            ENNReal.ofReal (sourcePaper later hd fA convention ⟨cls, H, source⟩ head) := by
      apply Finset.sum_congr rfl
      intro cls _
      exact dite_eq_left cls.2
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro cls _
      rw [Fintype.sum_sigma]

variable (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 →
    Integrable (fA ((n : ℝ≥0) * parameters.tau.1)))
  (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)))

include two in
private theorem prefixCap (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    1 ≤ parameters.Lambda piece.1 := by
  have member := Finset.mem_Icc.mp piece.2
  have bounds := Finset.mem_Icc.mp ell.2
  exact (by omega : 1 ≤ 2).trans (two piece.1 member.1 (by omega))

include two f0 finite initialL1 prefixFactorL1 terminalFactorL1 in
private theorem paper_spec (source : Source (s := s) later) :
    Integrable (sourcePaper later hd fA convention source) ∧
      ∀ head, 0 ≤ sourcePaper later hd fA convention source head := by
  have lowerL1 := integrable_fullSourcePaperValue source.2.2 (mark_positive source.1 source.2.1)
    hd parameters.epsilon_positive parameters.tau fA (fun _ => convention)
    parameters.epsilon_lt_one.le (prefixCap two) f0 finite initialL1 prefixFactorL1
  have law := fullErrorPaperPriorIntegral_L1_nonnegative
    (identityRetained source.1) source.2.1.1 (Finset.mem_powerset.mp source.2.1.2)
    hd parameters.epsilon_positive parameters.tau
    (le_trans (by omega : 1 ≤ 2) (two ell.1 (Finset.mem_Icc.mp ell.2).1 (Finset.mem_Icc.mp ell.2).2))
    f0 finite _ terminalFactorL1.abs (fun _ => abs_nonneg _)
    _ lowerL1 (fullSourcePaperValue_nonnegative source.2.2 (mark_positive source.1 source.2.1)
      hd parameters.epsilon_positive parameters.tau fA (fun _ => convention))
  exact ⟨(sourceRoot_preserving source.1).integrable_comp_of_integrable law.1,
    fun head => law.2 (sourceRoot source.1 head)⟩

include two f0 finite initialL1 prefixFactorL1 terminalFactorL1 in
private theorem ae_paper_le_whole (source : Source (s := s) later) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal (sourcePaper later hd fA convention source head) ≤
        sourceWhole later hd fA convention source head := by
  have first := ae_errorSourcePaperHistory_integral_majorant later
    (identityRetained source.1) source.2.1.1 (Finset.mem_powerset.mp source.2.1.2)
    (mark_positive source.1 source.2.1) source.2.2 hd parameters.epsilon_positive parameters.tau
    fA (fun _ => convention) parameters.epsilon_lt_one.le (prefixCap two)
    (le_trans (by omega : 1 ≤ 2) (two ell.1 (Finset.mem_Icc.mp ell.2).1 (Finset.mem_Icc.mp ell.2).2))
    f0 finite initialL1 prefixFactorL1 terminalFactorL1
  have second := ae_errorSourceTerminalGeometricRow_le_wholeMajorant later
    (identityRetained source.1) source.2.1.1 (Finset.mem_powerset.mp source.2.1.2)
    (mark_positive source.1 source.2.1) source.2.2 hd parameters.epsilon_positive parameters.tau
    fA (fun _ => convention)
  exact (sourceRoot_preserving source.1).quasiMeasurePreserving.ae
    ((first.and second).mono (fun _ law => law.1.2.2.trans law.2))

variable (compatible : parameters.DimensionCompatible d) (rootCap : s ≤ parameters.A ell.1)
  (cumulant : Definition514RelabelingCoherentCumulant d)
  (priorBound : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
    H.card ≤ parameters.A (ell.1 - 1) →
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.value H root| ≤ fullSourcePaperSum parameters (prefixLayer later)
        hd parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention) H positiveH root)

include two f0 finite initialL1 prefixFactorL1 terminalFactorL1 compatible rootCap priorBound in
private theorem ae_class_le_paper
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualErrorClassPaperMarkedRow hd parameters.epsilon_positive parameters.tau cls
        (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)) cumulant head ≤
      classPaper later hd fA convention cls head := by
  by_cases supported : ∃ present : Nonempty (Anchor cls),
      (Classical.choice present).representative.1.data.IsFull
  · let supportedCls : SupportedClass (parameters := parameters) (ell := ell) (s := s) := ⟨cls, supported⟩
    let retained := identityRetained supportedCls
    let factor := fun point => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1) point|
    have each := ae_all_iff.mpr (fun H : {H : Finset ℕ // H ∈ (terminal supportedCls).labels.labelSet.powerset} =>
      (sourceRoot_preserving supportedCls).quasiMeasurePreserving.ae
        (ae_fullErrorPaperPriorIntegral_le_finiteSum retained H.1 (Finset.mem_powerset.mp H.2)
          hd parameters.epsilon_positive parameters.tau factor (fun _ => abs_nonneg _)
          (le_trans (by omega : 1 ≤ 2) (two ell.1 (Finset.mem_Icc.mp ell.2).1 (Finset.mem_Icc.mp ell.2).2))
          f0 finite terminalFactorL1.abs (fun root => |cumulant.value H.1 root|) (fun _ => abs_nonneg _)
          (fun source : FullSource parameters (prefixLayer later) H.1 =>
            fullSourcePaperValue source (mark_positive supportedCls H) hd parameters.epsilon_positive
              parameters.tau fA (fun _ => convention))
          (fun source => integrable_fullSourcePaperValue source (mark_positive supportedCls H) hd
            parameters.epsilon_positive parameters.tau fA (fun _ => convention)
            parameters.epsilon_lt_one.le (prefixCap two) f0 finite initialL1 prefixFactorL1)
          (fun source => fullSourcePaperValue_nonnegative source (mark_positive supportedCls H) hd
            parameters.epsilon_positive parameters.tau fA (fun _ => convention))
          (priorBound H.1 (mark_positive supportedCls H)
            (identityErrorPrevious_card_le hd compatible rootCap cls (anchor supportedCls)
              (anchor_full supportedCls) H))))
    have collapsed := ae_actualErrorClassPaperMarkedRow_eq_identity cls
      (present supportedCls) (anchor_full supportedCls) hd parameters.epsilon_positive parameters.tau
      (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)) cumulant
    filter_upwards [each, collapsed] with head bounds equal
    change actualErrorClassPaperMarkedRow hd parameters.epsilon_positive parameters.tau cls
        (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)) cumulant head =
      ∑ H : {H : Finset ℕ // H ∈ (terminal supportedCls).labels.labelSet.powerset},
        ENNReal.ofReal (fullErrorPaperPriorIntegral retained H.1 (Finset.mem_powerset.mp H.2)
          hd parameters.epsilon_positive parameters.tau factor
          (fun root => |cumulant.value H.1 root|) (sourceRoot supportedCls head)) at equal
    rw [equal, classPaper, dite_eq_left supported]
    apply Finset.sum_le_sum
    intro H _
    have bound := ENNReal.ofReal_le_ofReal (bounds H)
    exact bound.trans_eq (ENNReal.ofReal_sum_of_nonneg (fun source _ =>
      (paper_spec later hd fA convention two f0 finite initialL1 prefixFactorL1 terminalFactorL1
        ⟨supportedCls, H, source⟩).2 head))
  · filter_upwards [] with head
    rw [classPaper, dite_eq_right supported]
    by_cases available : Nonempty (Anchor cls)
    · have notFull : ¬(Classical.choice available).representative.1.data.IsFull :=
        fun full => supported ⟨available, full⟩
      rw [actualErrorClassPaperMarkedRow, dite_eq_left available, dite_eq_right notFull]
    · rw [actualErrorClassPaperMarkedRow, dite_eq_right available]

include two f0 finite initialL1 prefixFactorL1 terminalFactorL1 in
private theorem paperIntegral_le_imageIntegralSum :
    (∫⁻ head : Configuration d s,
      ∑ source : Source (s := s) later, ENNReal.ofReal (sourcePaper later hd fA convention source head)) ≤
      ∑ target : ↥(identitySourceTargetImage (s := s) later hd compatible rootCap),
        ∫⁻ head : Configuration d s,
          errorSourceImageWholeGeometricMajorant later hd compatible rootCap
            parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention) target head := by
  calc
    _ = ∑ source : Source (s := s) later,
        ∫⁻ head : Configuration d s, ENNReal.ofReal (sourcePaper later hd fA convention source head) :=
      lintegral_finsetSum' Finset.univ (fun source _ =>
        (paper_spec later hd fA convention two f0 finite initialL1 prefixFactorL1 terminalFactorL1 source).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _ ≤ ∑ source : Source (s := s) later,
        ∫⁻ head : Configuration d s, sourceWhole later hd fA convention source head :=
      Finset.sum_le_sum (fun source _ => lintegral_mono_ae
        (ae_paper_le_whole later hd fA convention two f0 finite initialL1 prefixFactorL1 terminalFactorL1 source))
    _ = _ := errorSourceWholeIntegral_sum_eq_image_sum later hd compatible rootCap
      parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention)

/-- For the SAME actual later first error, the extended L1 norm is bounded
by the sum of the individual Q integrals on its genuine finite gain-class
image. The bounded prior, input L1 and original expansion are all supplied
from the actual constructed family; the whole functions need not be measurable. -/
theorem exists_pos_actualConstructedFirstErrorFamily_later_lintegral_le_imageWholeIntegralSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        (compatible : parameters.DimensionCompatible d) → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L) (later : 2 ≤ ell.1)
            (s : ℕ) (rootCap : s ≤ parameters.A ell.1),
            let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head|) ≤
              ∑ target : ↥(identitySourceTargetImage later hd compatible rootCap),
                ∫⁻ head : Configuration d s,
                  errorSourceImageWholeGeometricMajorant later hd compatible rootCap
                    parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention) target head := by
  obtain ⟨epsilon0, positive0, paperBound⟩ :=
    exists_pos_ae_actualLayerCoherent_le_fullSourcePaperSum_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial convention ell later s rootCap
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let prior := actualConstructedLayerState parameters hd two
    (fun point => (f0 point).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) (ell.1 - 1)
  have bounds := Finset.mem_Icc.mp ell.2
  have spec := actualMeasurableLayerApproximation_spec parameters hd two f0 finite
  have previous := spec.2 (ell.1 - 1) (by omega)
  have initialL1 : Integrable (fA 0) := by
    simpa only [Nat.cast_zero, zero_mul] using (spec.2 0 (Nat.zero_le _)).2.1
  have prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 →
      Integrable (fA ((n : ℝ≥0) * parameters.tau.1)) := by
    intro n before
    exact (spec.2 n (by omega)).2.1
  have actualPrior : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
      H.card ≤ parameters.A (ell.1 - 1) →
      ∀ᵐ root : LabelConfiguration d H ∂volume,
        |prior.2.coherent.value H root| ≤ fullSourcePaperSum parameters (prefixLayer later)
          hd parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention) H positiveH root := by
    intro H positiveH cap
    exact paperBound parameters compatible sameL small two f0 finite spatial convention
      (prefixLayer later) H positiveH cap
  have capPositive : ∀ n, 1 ≤ n → n ≤ ell.1 - 1 → 1 ≤ parameters.Lambda n := by
    intro n positive bounded
    exact (by omega : 1 ≤ 2).trans (two n positive (by omega))
  have capNext : parameters.Lambda (ell.1 - 1 + 1) =
      (parameters.definition57ParametersAt ell).Lambda := by
    change parameters.Lambda (ell.1 - 1 + 1) = parameters.Lambda ell.1
    congr 1
    omega
  have first := ae_actualNextErrorOne_paperMarkedBound
    (parameters := parameters.definition57ParametersAt ell) (ell := ell.1) (s := s)
    (two ell.1 bounds.1 bounds.2) hd parameters.epsilon_positive parameters.tau
    parameters.Lambda (ell.1 - 1) f0
    (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1)) bounds.1 capPositive capNext finite
    (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)) previous.2.1
    prior.2 previous.2.2.1 previous.2.2.2.1 previous.2.2.2.2
  have classes := ae_all_iff.mpr (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    ae_class_le_paper later hd fA convention two f0 finite initialL1 prefixFactorL1 previous.2.1
      compatible rootCap prior.2.coherent actualPrior cls)
  have total : ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| ≤
        ∑ source : Source (s := s) later, ENNReal.ofReal (sourcePaper later hd fA convention source head) := by
    filter_upwards [first, classes] with head firstBound each
    have firstBound' : ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| ≤
        ∑' cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
          actualErrorClassPaperMarkedRow hd parameters.epsilon_positive parameters.tau cls
            (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * parameters.tau.1)) prior.2.coherent head := by
      simpa only [actualConstructedFirstErrorFamily, dite_eq_left bounds,
        Proposition325Parameters.definition57ParametersAt] using firstBound
    apply firstBound'.trans
    rw [← class_sum_eq_source_sum later hd fA convention head]
    simp only [tsum_fintype]
    exact Finset.sum_le_sum (fun cls _ => each cls)
  exact (lintegral_mono_ae total).trans
    (paperIntegral_le_imageIntegralSum later hd fA convention two f0 finite initialL1
      prefixFactorL1 previous.2.1 compatible rootCap)

end
end Boltzmann.Estimates.Section6ActualFirstErrorIntegralSum
