module

public import Boltzmann.HardSphere.Section5ActualErrorPaperOrbitCollapse
public import Boltzmann.HardSphere.Section5ActualFullErrorSourcePaperSum
public import Boltzmann.HardSphere.Section5ActualErrorSplit
public import Boltzmann.HardSphere.Section5ExceptionalTerminalSourceInjection

/-!
# The actual identity error endpoint and its original full sources

After the complete PAPER orbit average has been collapsed, choose its
identity-permutation native endpoint. The original error class, every
previous subset and every full original regular prefix remain in the source.
The existing whole-cut recovery first recovers the original error class;
fixed-terminal prefix faithfulness then recovers the entire source.
No forward whole isomorphism or new splice is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorIdentitySource
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section5ActualErrorPaperOrbitCollapse Section5ActualFullErrorSourcePaperSum
open Section5ActualFullSourcePaperSum Section5ActualFullErrorPaperPriorSum Section5FullSourcePaperHistory
open Section5FullErrorSourceGeometricProduct Section5FullErrorSourceGeometricIntegral
open Section15StructuralEngine Section5ExceptionalTerminalPrefixFaithfulness
open Section5ExceptionalTerminalClassPrefixFaithfulness
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}

private abbrev Anchor (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  Definition537PhysicalErrorTailPlacementAnchor cls
    (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

private abbrev SupportedClass :=
  {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
    ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}

private abbrev present (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Classical.choose cls.2
private abbrev anchor (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Classical.choice (present cls)
private theorem anchor_full (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    (anchor cls).representative.1.data.IsFull := Classical.choose_spec cls.2

private abbrev retained (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  errorAnchorFullSectorClass cls.1 le_rfl (anchor cls) (anchor_full cls) 1
    (definition537Definition511FErrorParticleCount cls.1 - s) le_rfl
private abbrev terminal (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  (fullErrorRetainedOneLayer (retained cls)).molecule

private theorem terminal_member (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    Definition57ExactIsFErrorRepresentativeAtRoot (parameters.definition57ParametersAt ell)
      ell.1 (Finset.Icc 1 s) (terminal cls) :=
  (fullErrorRetainedRepresentative_conditions (retained cls)).1.1

private def terminalExact (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    Definition57ExactFError (parameters.definition57ParametersAt ell) ell.1 s :=
  ⟨terminal cls, (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff
    (parameters.definition57ParametersAt ell) ell.1 s _).mp (terminal_member cls)⟩

private theorem terminal_class (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    definition511FErrorClass (parameters.definition57ParametersAt ell) ell.1 s (terminalExact cls) = cls.1 := by
  let original : Definition57ExactFError (parameters.definition57ParametersAt ell) ell.1 s :=
    ⟨(anchor cls).representative.1, (anchor cls).error.1⟩
  have originalClass : definition511FErrorClass (parameters.definition57ParametersAt ell)
      ell.1 s original = cls.1 := by
    simpa only [original, definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using (anchor cls).definition511_eq
  obtain ⟨physical⟩ := (errorAnchorFullSectorClass_native cls.1 le_rfl (anchor cls) (anchor_full cls) 1
    (definition537Definition511FErrorParticleCount cls.1 - s) le_rfl).1
  have equivalent : LabeledMoleculeEquivalent (terminalExact cls).1 original.1 :=
    ⟨physical.toLabeledMoleculeIso.trans
      ((anchor cls).representative.1.relabelByNonrootPermutationIso 1).symm⟩
  exact ((definition511FErrorClass_eq_iff (parameters.definition57ParametersAt ell) ell.1 s
    (terminalExact cls) original).mpr equivalent).trans originalClass

variable (two : 2 ≤ ell.1)

private def previousLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

private abbrev FullPrefix (H : Finset ℕ) :=
  {choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) H //
    ∀ piece, ((sequence (ell := previousLayer two) (normalizedSections parameters) choice).pieces piece).1.data.IsFull}

private abbrev Source :=
  Σ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
    Σ previous : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet}, FullPrefix two previous.1

private abbrev sourceSequence (source : Source (s := s) two) :=
  fullErrorSourceSequence two (retained source.1) source.2.1.1 source.2.1.2 source.2.2.1

private theorem source_full (source : Source (s := s) two) (piece : PositiveCumulantLayerIndex ell.1) :
    ((sourceSequence two source).pieces piece).1.data.IsFull :=
  fullErrorSourceSequence_isFull two (retained source.1) source.2.1.1 source.2.1.2 source.2.2.1 source.2.2.2 piece

private theorem source_top (source : Source (s := s) two) :
    ((sourceSequence two source).pieces (equation587TerminalPositiveLayer ell)).1 = terminal source.1 :=
  fullErrorSourceTerminalPiece two (retained source.1) source.2.1.1 source.2.1.2 source.2.2.1

private theorem source_roots (source : Source (s := s) two) (index : CumulantLayerIndex ell.1)
    (lower : index.1 ≤ ell.1 - 1) :
    (sourceSequence two source).roots index =
      (sequence (ell := previousLayer two) (normalizedSections parameters) source.2.2.1).roots
        ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩ := by
  change (if bounded : index.1 ≤ ell.1 - 1 then _ else Finset.Icc 1 s) = _
  rw [dif_pos lower]
  exact congrArg
    (sequence (ell := previousLayer two) (normalizedSections parameters) source.2.2.1).roots
    (Subtype.ext rfl)

variable {d : ℕ} (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
  (terminalCap : s ≤ parameters.A ell.1)

include hd compatible terminalCap in
private theorem previous_cap (source : Source (s := s) two) :
    source.2.1.1.card ≤ parameters.A (ell.1 - 1) := by
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    omega
  have bounds := Finset.mem_Icc.mp ell.2
  have ha : 1 ≤ parameters.A ell.1 := parameters.A_positive ell.1 bounds.2
  have hlambda : 1 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 bounds.2]
    exact one_le_pow₀ ha
  have haLambda : parameters.A ell.1 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 bounds.2]
    calc
      parameters.A ell.1 = parameters.A ell.1 ^ 1 := by simp
      _ ≤ parameters.A ell.1 ^ (10 * parameters.scaleDimension) := pow_le_pow_right' ha (by omega)
  have particles : (terminal source.1).data.incidence.particleLineNumber =
      definition537Definition511FErrorParticleCount source.1.1 :=
    (terminal source.1).data.incidence.particleLineNumber_eq_lineCount.trans
      (errorAnchorFullSectorClass_native source.1.1 le_rfl (anchor source.1) (anchor_full source.1) 1
        (definition537Definition511FErrorParticleCount source.1.1 - s) le_rfl).2
  have particleBound : (terminal source.1).data.incidence.particleLineNumber ≤
      s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := by
    rw [particles]
    exact definition537Definition511FErrorParticleCount_le source.1.1
  calc
    source.2.1.1.card ≤ (terminal source.1).labels.labelSet.card := Finset.card_le_card source.2.1.2
    _ = (terminal source.1).data.incidence.particleLineNumber := LineLabeling.card_labelSet _
    _ ≤ s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := particleBound
    _ ≤ parameters.A ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ terminalCap)
    _ ≤ parameters.Lambda ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ haLambda)
    _ = parameters.Lambda ell.1 ^ 3 := by ring
    _ ≤ parameters.Lambda ell.1 ^ (10 * parameters.scaleDimension) := pow_le_pow_right' hlambda (by omega)
    _ = parameters.A (ell.1 - 1) := (parameters.A_previous_eq ell.1 bounds.1 bounds.2).symm

include hd compatible terminalCap in
private theorem lower_caps (source : Source (s := s) two)
    (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    ((sourceSequence two source).roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1 := by
  have lower : (equation587CurrentRootIndex piece).1 ≤ ell.1 - 1 := by
    change piece.1 ≤ ell.1 - 1
    omega
  rw [source_roots two source _ lower]
  exact equation587Sequence_allRootCaps_of_terminalCap
    (sequence (ell := previousLayer two) (normalizedSections parameters) source.2.2.1)
    (previous_cap two hd compatible terminalCap source) _

include hd compatible terminalCap in
private theorem source_qualifies (source : Source (s := s) two) :
    MoleculeData.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)
      (sourceSequence two source).terminalAnchoredCandidate := by
  let literal := fullErrorSourceInitialForest two (retained source.1) source.2.1.1 source.2.1.2 source.2.2.1
  have realizes := fullErrorSourceInitialForest_realizes two (retained source.1)
    source.2.1.1 source.2.1.2 source.2.2.1
  have rootCap : (Finset.Icc 1 s).card ≤ parameters.A ell.1 := by simpa using terminalCap
  unfold sourceSequence fullErrorSourceSequence appendErrorTerminal
  exact actualErrorTerminalSplice_exactError_of_literalInitialForest
    _ _ _ _ _ (terminal_member source.1) _ rootCap literal
    (lower_caps two hd compatible terminalCap source) (by
      simpa only [literal, fullErrorSourceSequence, appendErrorTerminal,
        section15ExceptionalSequence] using realizes)

/-- The actual identity endpoint and original full prefix produce a member
of the original bounded exact error root fiber. -/
def actualIdentitySourceToErrorRootFiber (source : Source (s := s) two) :
    ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s) :=
  ⟨Quotient.mk _ ⟨(sourceSequence two source).terminalAnchoredCandidate,
    source_qualifies two hd compatible terminalCap source⟩,
    (sourceSequence two source).terminalAnchoredCandidate_rootLabelSet⟩

private theorem source_eq_of_wholeIso (first second : Source (s := s) two)
    (iso : LabeledMoleculeIso (sourceSequence two first).terminalAnchoredCandidate
      (sourceSequence two second).terminalAnchoredCandidate) : first = second := by
  have topEquivalent : LabeledMoleculeEquivalent (terminalExact first.1).1 (terminalExact second.1).1 := by
    have recovered := full_terminalPiece_labeledIso (sourceSequence two first) (sourceSequence two second)
      (source_full two first) (source_full two second) iso
    rw [source_top two first, source_top two second] at recovered
    exact ⟨recovered⟩
  have classes : first.1 = second.1 := Subtype.ext ((terminal_class first.1).symm.trans
    (((definition511FErrorClass_eq_iff (parameters.definition57ParametersAt ell) ell.1 s
      (terminalExact first.1) (terminalExact second.1)).mpr topEquivalent).trans (terminal_class second.1)))
  rcases first with ⟨firstClass, firstPrevious, first⟩
  rcases second with ⟨secondClass, secondPrevious, second⟩
  dsimp only at classes
  subst secondClass
  have same := fixedErrorTerminal_prefixChoice_eq (normalizedSections parameters) two
    (terminal firstClass) (terminal_member firstClass)
    ⟨firstPrevious, first.1⟩ ⟨secondPrevious, second.1⟩
    (source_full two ⟨firstClass, firstPrevious, first⟩)
    (source_full two ⟨firstClass, secondPrevious, second⟩) iso
  rcases firstPrevious with ⟨firstH, firstIncluded⟩
  rcases secondPrevious with ⟨secondH, secondIncluded⟩
  have previousEq : firstH = secondH := congrArg (fun value => value.1.1) same
  subst secondH
  have sourceEq : first.1 = second.1 := eq_of_heq (Sigma.mk.inj same).2
  have fullEq : first = second := Subtype.ext sourceEq
  cases fullEq
  rfl

/-- Whole-cut recovery and fixed-terminal faithfulness retain the original
class, every previous subset and the whole original prefix. -/
theorem actualIdentitySourceToErrorRootFiber_injective :
    Function.Injective (actualIdentitySourceToErrorRootFiber two hd compatible terminalCap) := by
  intro first second equal
  have equivalent : LabeledMoleculeEquivalent
      (sourceSequence two first).terminalAnchoredCandidate
      (sourceSequence two second).terminalAnchoredCandidate :=
    Quotient.exact (congrArg Subtype.val equal)
  exact source_eq_of_wholeIso two first second (Classical.choice equivalent)

private instance marksFintype (labels : Finset ℕ) : Fintype {H : Finset ℕ // H ⊆ labels} :=
  Fintype.subtype labels.powerset (fun _ => Finset.mem_powerset)
private instance prefixFinite (H : Finset ℕ) : Finite (FullPrefix two H) := by
  letI := sourceChoice_finite (normalizedSections parameters) (ell.1 - 1) H
  infer_instance
private instance sourceFinite : Finite (Source (s := s) two) := by
  letI : Finite (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := definition511FError_finite
  infer_instance
private instance errorFinite : Finite
    (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := definition511FError_finite
private instance errorFintype : Fintype
    (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := Fintype.ofFinite _
private instance supportedFintype : Fintype (SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Subtype.fintype (fun cls => ∃ present : Nonempty (Anchor cls),
    (Classical.choice present).representative.1.data.IsFull)
private instance prefixFintype (H : Finset ℕ) : Fintype (FullPrefix two H) := Fintype.ofFinite _
private instance sourceFintype : Fintype (Source (s := s) two) := Sigma.instFintype
private instance targetFintype : Fintype
    (ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s)) := Fintype.ofFinite _

variable {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0), leaf.Edge → InitialLinkBoundaryConvention)

private def sourceWholeValue (source : Source (s := s) two) (head : Configuration d s) : ℝ≥0∞ :=
  fullErrorSourceWholeGeometricMajorant two (retained source.1) source.2.1.1 source.2.1.2
    source.2.2.1 source.2.2.2 hd positive tau fA
    (boundaries _ (forest (ell := previousLayer two) (normalizedSections parameters) source.2.2.1))
    (remark513PaperConfigurationToMoleculeRoot (terminal source.1) s (terminal_member source.1).1.2.2.1
      ((paperConfigurationMeasurableEquiv d s).symm head))

/-- On an attained original target, use exactly its actual whole-Q source
representative; unattained targets contribute zero to this source bound. -/
def originalErrorTargetWholeGeometricMajorant
    (target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s))
    (head : Configuration d s) : ℝ≥0∞ :=
  if attained : ∃ source : Source (s := s) two,
      actualIdentitySourceToErrorRootFiber two hd compatible terminalCap source = target then
    sourceWholeValue two hd positive tau fA boundaries (Classical.choose attained) head
  else 0

private theorem target_read (source : Source (s := s) two) (head : Configuration d s) :
    originalErrorTargetWholeGeometricMajorant two hd compatible terminalCap positive tau fA boundaries
      (actualIdentitySourceToErrorRootFiber two hd compatible terminalCap source) head =
      sourceWholeValue two hd positive tau fA boundaries source head := by
  have attained : ∃ selected : Source (s := s) two,
      actualIdentitySourceToErrorRootFiber two hd compatible terminalCap selected =
        actualIdentitySourceToErrorRootFiber two hd compatible terminalCap source := ⟨source, rfl⟩
  rw [originalErrorTargetWholeGeometricMajorant, dif_pos attained]
  exact congrArg (fun selected => sourceWholeValue two hd positive tau fA boundaries selected head)
    (actualIdentitySourceToErrorRootFiber_injective two hd compatible terminalCap (Classical.choose_spec attained))

/-- Coefficient-one enlargement of the actual complete source sum into the
original exact error target; its whole integral and forest weights stay fixed. -/
theorem actualIdentitySourceWholeSum_le_originalErrorTargetSum (head : Configuration d s) :
    (∑ source : Source (s := s) two, sourceWholeValue two hd positive tau fA boundaries source head) ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        originalErrorTargetWholeGeometricMajorant two hd compatible terminalCap positive tau fA boundaries target head := by
  let embed := actualIdentitySourceToErrorRootFiber two hd compatible terminalCap
  let weight := fun target => originalErrorTargetWholeGeometricMajorant two hd compatible terminalCap
    positive tau fA boundaries target head
  calc
    _ = ∑ source : Source (s := s) two, weight (embed source) := by
      apply Finset.sum_congr rfl
      intro source _
      exact (target_read two hd compatible terminalCap positive tau fA boundaries source head).symm
    _ = ∑ target ∈ Finset.univ.image embed, weight target := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal =>
        actualIdentitySourceToErrorRootFiber_injective two hd compatible terminalCap equal)
    _ ≤ ∑ target, weight target := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro target _ _
      exact bot_le


private theorem pull_roots {M : LabeledMolecule}
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    {P : MoleculeRootConfiguration d M.data → Prop} (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume, P (remark513PaperConfigurationToMoleculeRoot M s roots
      ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  let index := (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)
  have pulled := (volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d)
    index.symm).quasiMeasurePreserving.ae good
  filter_upwards [pulled] with head law
  have read : MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm head =
      remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  exact read ▸ law

private theorem mark_positive (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s))
    (H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet}) : ∀ label ∈ H.1, 1 ≤ label := by
  intro label member
  obtain ⟨line, named⟩ := ((terminal cls).labels.mem_labelSet label).mp (H.2 member)
  rw [← named]
  exact (Finset.mem_Icc.mp (fullErrorRetained_labelBounds (retained cls) line)).1

private def supportedWholeRow
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) (head : Configuration d s) : ℝ≥0∞ :=
  ∑ H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet},
    fullErrorSourceWholeSum two (retained cls) H.1 H.2 hd positive tau fA boundaries
      (remark513PaperConfigurationToMoleculeRoot (terminal cls) s (terminal_member cls).1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head))

private theorem whole_source_sum (head : Configuration d s) :
    (∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
      supportedWholeRow two hd positive tau fA boundaries cls head) =
      ∑ source : Source (s := s) two, sourceWholeValue two hd positive tau fA boundaries source head := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro cls _
  rw [Fintype.sum_sigma]
  rfl

variable (small : epsilon ≤ 1)
  (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
  (positiveCap : 1 ≤ parameters.Lambda ell.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))
  (cumulant : Definition514RelabelingCoherentCumulant d)
  (inductionBound : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.value H root| ≤ fullSourcePaperSum parameters (previousLayer two)
        hd positive tau fA boundaries H positiveH root)

include small prefixCap positiveCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 inductionBound in
private theorem ae_supported_paper_le_whole
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualErrorClassPaperMarkedRow hd positive tau cls.1
        (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head ≤
      supportedWholeRow two hd positive tau fA boundaries cls head := by
  let marks : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset} ≃
      {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet} :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_powerset)
  let rootRead := fun head : Configuration d s =>
    remark513PaperConfigurationToMoleculeRoot (terminal cls) s (terminal_member cls).1.2.2.1
      ((paperConfigurationMeasurableEquiv d s).symm head)
  let row := fun (H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet}) (head : Configuration d s) =>
    ENNReal.ofReal (fullErrorPaperPriorIntegral (retained cls) H.1 H.2 hd positive tau
      (fun point => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|)
      (fun point => |cumulant.value H.1 point|) (rootRead head))
  have each := ae_all_iff.mpr (fun H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet} =>
    pull_roots (terminal_member cls).1.2.2.1
      (ae_fullErrorPaperPriorIntegral_le_wholeSourceSum two (retained cls) H.1 H.2
        (mark_positive cls H) hd positive tau fA boundaries small prefixCap positiveCap f0 finite
        initialL1 prefixFactorL1 terminalFactorL1 (cumulant.value H.1)
        (inductionBound H.1 (mark_positive cls H))))
  have collapsed := ae_actualErrorClassPaperMarkedRow_eq_identity cls.1 (present cls) (anchor_full cls)
    hd positive tau (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant
  filter_upwards [each, collapsed] with head bounded same
  change actualErrorClassPaperMarkedRow hd positive tau cls.1
      (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head =
        ∑ H : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset}, row (marks H) head at same
  rw [same]
  calc
    _ = ∑ H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet}, row H head :=
      marks.sum_comp (fun H => row H head)
    _ ≤ _ := Finset.sum_le_sum (fun H _ => bounded H)

private theorem unsupported_paper_zero
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (unsupported : ¬∃ present : Nonempty (Anchor cls),
      (Classical.choice present).representative.1.data.IsFull)
    (head : Configuration d s) :
    actualErrorClassPaperMarkedRow hd positive tau cls
      (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head = 0 := by
  by_cases present : Nonempty (Anchor cls)
  · have notFull : ¬(Classical.choice present).representative.1.data.IsFull :=
      fun full => unsupported ⟨present, full⟩
    rw [actualErrorClassPaperMarkedRow, dif_pos present, dif_neg notFull]
  · rw [actualErrorClassPaperMarkedRow, dif_neg present]

include small prefixCap positiveCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 inductionBound in
/-- The original complete error PAPER class sum is bounded, with coefficient
one, by the original exact error target sum. Only the previous layer's PAPER
induction estimate is supplied; the current all-H row, genuine history L1,
whole-Q comparison and source injection are all consumed here. -/
theorem ae_actualErrorClassPaperSum_le_originalErrorTargetSum :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
        actualErrorClassPaperMarkedRow hd positive tau cls
          (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head) ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        originalErrorTargetWholeGeometricMajorant two hd compatible terminalCap positive tau fA boundaries target head := by
  have each := ae_all_iff.mpr (fun cls : SupportedClass (parameters := parameters) (ell := ell) (s := s) =>
    ae_supported_paper_le_whole two hd positive tau fA boundaries small prefixCap positiveCap f0 finite
      initialL1 prefixFactorL1 terminalFactorL1 cumulant inductionBound cls)
  filter_upwards [each] with head bounded
  let value := fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    actualErrorClassPaperMarkedRow hd positive tau cls
      (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
      ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull) value
  have vanish : (∑ cls : {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
      ¬∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}, value cls.1) = 0 := by
    apply Finset.sum_eq_zero
    intro cls _
    exact unsupported_paper_zero hd positive tau fA cumulant cls.1 cls.2 head
  rw [vanish, add_zero] at split
  calc
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s), value cls.1 := split.symm
    _ ≤ ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
        supportedWholeRow two hd positive tau fA boundaries cls head := Finset.sum_le_sum (fun cls _ => bounded cls)
    _ = _ := whole_source_sum two hd positive tau fA boundaries head
    _ ≤ _ := actualIdentitySourceWholeSum_le_originalErrorTargetSum two hd compatible terminalCap
      positive tau fA boundaries head

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorIdentitySource


namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorIdentitySource
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5ActualFullSourcePaperSum Section5ActualErrorSplit
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- The unchanged first error reaches the original exact error target sum.
The previous native expansion and PAPER induction estimate are consumed
before the coefficient-one whole-source injection. The original residual
is exactly the one used by the proved error split. -/
theorem ae_actualNextErrorOne_le_originalErrorTargetSum
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {d s : ℕ} (two : 2 ≤ ell.1) (twoCap : 2 ≤ parameters.Lambda ell.1)
    (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
    (terminalRootCap : s ≤ parameters.A ell.1)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0),
      leaf.Edge → InitialLinkBoundaryConvention)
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
      ∀ᵐ root : LabelConfiguration d H ∂volume,
        |cumulant.coherent.value H root| ≤ fullSourcePaperSum parameters (previousLayer two)
          hd positive tau fA boundaries H positiveH root) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualNextErrorOne
        (parameters := parameters.definition57ParametersAt ell) (ell := ell.1)
        twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual head| ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        originalErrorTargetWholeGeometricMajorant two hd compatible terminalRootCap
          positive tau fA boundaries target head := by
  have capPositive : ∀ layer, 1 ≤ layer → layer ≤ ell.1 - 1 → 1 ≤ parameters.Lambda layer := by
    intro layer positive bounded
    exact prefixCap ⟨layer, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩
  have capNext : parameters.Lambda (ell.1 - 1 + 1) =
      (parameters.definition57ParametersAt ell).Lambda := by
    change parameters.Lambda (ell.1 - 1 + 1) = parameters.Lambda ell.1
    congr 1
    omega
  have first := ae_actualNextErrorOne_paperMarkedBound
    (parameters := parameters.definition57ParametersAt ell) (ell := ell.1) (s := s)
    twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual
    (Finset.mem_Icc.mp ell.2).1 capPositive capNext finite
    (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) terminalFactorL1
    cumulant previousL1 residualL1 previousExpansion
  have target := ae_actualErrorClassPaperSum_le_originalErrorTargetSum two hd compatible terminalRootCap
    positive tau fA boundaries small prefixCap (by omega : 1 ≤ parameters.Lambda ell.1)
    f0 finite initialL1 prefixFactorL1 terminalFactorL1 cumulant.coherent inductionBound
  filter_upwards [first, target] with head firstBound targetBound
  simp only [tsum_fintype] at firstBound
  exact firstBound.trans targetBound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorIdentitySource

/-! The actual identity endpoint reads prior estimates only below the
preceding original particle cutoff, before the unchanged target injection. -/
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorIdentitySource

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5ActualErrorPaperOrbitCollapse Section5ActualFullErrorSourcePaperSum
open Section5ActualFullSourcePaperSum Section5ActualFullErrorPaperPriorSum Section5ActualErrorSplit
open scoped NNReal ENNReal BigOperators

noncomputable section

section BoundedIdentity

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
  (two : 2 ≤ ell.1) (hd : 2 ≤ d)
  (compatible : parameters.DimensionCompatible d)
  (terminalCap : s ≤ parameters.A ell.1)

include hd compatible terminalCap in
private theorem identityPrevious_card_le
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s))
    (H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet}) :
    H.1.card ≤ parameters.A (ell.1 - 1) := by
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    omega
  have bounds := Finset.mem_Icc.mp ell.2
  have ha : 1 ≤ parameters.A ell.1 := parameters.A_positive ell.1 bounds.2
  have hlambda : 1 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 bounds.2]
    exact one_le_pow₀ ha
  have haLambda : parameters.A ell.1 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 bounds.2]
    calc
      parameters.A ell.1 = parameters.A ell.1 ^ 1 := by simp
      _ ≤ parameters.A ell.1 ^ (10 * parameters.scaleDimension) := pow_le_pow_right' ha (by omega)
  have particles : (terminal cls).data.incidence.particleLineNumber =
      definition537Definition511FErrorParticleCount cls.1 :=
    (terminal cls).data.incidence.particleLineNumber_eq_lineCount.trans
      (errorAnchorFullSectorClass_native cls.1 le_rfl (anchor cls) (anchor_full cls) 1
        (definition537Definition511FErrorParticleCount cls.1 - s) le_rfl).2
  have particleBound : (terminal cls).data.incidence.particleLineNumber ≤
      s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := by
    rw [particles]
    exact definition537Definition511FErrorParticleCount_le cls.1
  calc
    H.1.card ≤ (terminal cls).labels.labelSet.card := Finset.card_le_card H.2
    _ = (terminal cls).data.incidence.particleLineNumber := LineLabeling.card_labelSet _
    _ ≤ s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := particleBound
    _ ≤ parameters.A ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ terminalCap)
    _ ≤ parameters.Lambda ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ haLambda)
    _ = parameters.Lambda ell.1 ^ 3 := by ring
    _ ≤ parameters.Lambda ell.1 ^ (10 * parameters.scaleDimension) := pow_le_pow_right' hlambda (by omega)
    _ = parameters.A (ell.1 - 1) := (parameters.A_previous_eq ell.1 bounds.1 bounds.2).symm

variable {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0), leaf.Edge → InitialLinkBoundaryConvention)
variable (small : epsilon ≤ 1)
  (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
  (positiveCap : 1 ≤ parameters.Lambda ell.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))
  (cumulant : Definition514RelabelingCoherentCumulant d)
  (inductionBound : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
    H.card ≤ parameters.A (ell.1 - 1) →
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.value H root| ≤ fullSourcePaperSum parameters (previousLayer two)
        hd positive tau fA boundaries H positiveH root)

include compatible terminalCap small prefixCap positiveCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 inductionBound in
private theorem ae_supported_paper_le_whole_of_bounded_prior
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualErrorClassPaperMarkedRow hd positive tau cls.1
        (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head ≤
      supportedWholeRow two hd positive tau fA boundaries cls head := by
  let marks : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset} ≃
      {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet} :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_powerset)
  let rootRead := fun head : Configuration d s =>
    remark513PaperConfigurationToMoleculeRoot (terminal cls) s (terminal_member cls).1.2.2.1
      ((paperConfigurationMeasurableEquiv d s).symm head)
  let row := fun (H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet}) (head : Configuration d s) =>
    ENNReal.ofReal (fullErrorPaperPriorIntegral (retained cls) H.1 H.2 hd positive tau
      (fun point => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|)
      (fun point => |cumulant.value H.1 point|) (rootRead head))
  have each := ae_all_iff.mpr (fun H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet} =>
    pull_roots (terminal_member cls).1.2.2.1
      (ae_fullErrorPaperPriorIntegral_le_wholeSourceSum two (retained cls) H.1 H.2
        (mark_positive cls H) hd positive tau fA boundaries small prefixCap positiveCap f0 finite
        initialL1 prefixFactorL1 terminalFactorL1 (cumulant.value H.1)
        (inductionBound H.1 (mark_positive cls H)
          (identityPrevious_card_le hd compatible terminalCap cls H))))
  have collapsed := ae_actualErrorClassPaperMarkedRow_eq_identity cls.1 (present cls) (anchor_full cls)
    hd positive tau (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant
  filter_upwards [each, collapsed] with head bounded same
  change actualErrorClassPaperMarkedRow hd positive tau cls.1
      (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head =
        ∑ H : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset}, row (marks H) head at same
  rw [same]
  calc
    _ = ∑ H : {H : Finset ℕ // H ⊆ (terminal cls).labels.labelSet}, row H head :=
      marks.sum_comp (fun H => row H head)
    _ ≤ _ := Finset.sum_le_sum (fun H _ => bounded H)

include compatible terminalCap small prefixCap positiveCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 inductionBound in
private theorem ae_actualErrorClassPaperSum_le_originalErrorTargetSum_of_bounded_prior :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
        actualErrorClassPaperMarkedRow hd positive tau cls
          (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head) ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        originalErrorTargetWholeGeometricMajorant two hd compatible terminalCap positive tau fA boundaries target head := by
  have each := ae_all_iff.mpr (fun cls : SupportedClass (parameters := parameters) (ell := ell) (s := s) =>
    ae_supported_paper_le_whole_of_bounded_prior two hd compatible terminalCap positive tau fA boundaries small prefixCap positiveCap f0 finite
      initialL1 prefixFactorL1 terminalFactorL1 cumulant inductionBound cls)
  filter_upwards [each] with head bounded
  let value := fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    actualErrorClassPaperMarkedRow hd positive tau cls
      (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
      ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull) value
  have vanish : (∑ cls : {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
      ¬∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}, value cls.1) = 0 := by
    apply Finset.sum_eq_zero
    intro cls _
    exact unsupported_paper_zero hd positive tau fA cumulant cls.1 cls.2 head
  rw [vanish, add_zero] at split
  calc
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s), value cls.1 := split.symm
    _ ≤ ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
        supportedWholeRow two hd positive tau fA boundaries cls head := Finset.sum_le_sum (fun cls _ => bounded cls)
    _ = _ := whole_source_sum two hd positive tau fA boundaries head
    _ ≤ _ := actualIdentitySourceWholeSum_le_originalErrorTargetSum two hd compatible terminalCap
      positive tau fA boundaries head


end BoundedIdentity

/-- The unchanged actual first error reaches its original exact error
target sum with the preceding PAPER estimate assumed only below the actual
previous cap. Identity orbit collapse, the original whole source sum and
its coefficient-one target injection are the existing proved consumers. -/
theorem ae_actualNextErrorOne_le_originalErrorTargetSum_of_bounded_prior
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {d s : ℕ} (two : 2 ≤ ell.1) (twoCap : 2 ≤ parameters.Lambda ell.1)
    (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
    (terminalRootCap : s ≤ parameters.A ell.1)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0),
      leaf.Edge → InitialLinkBoundaryConvention)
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
        |cumulant.coherent.value H root| ≤ fullSourcePaperSum parameters (previousLayer two)
          hd positive tau fA boundaries H positiveH root) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualNextErrorOne
        (parameters := parameters.definition57ParametersAt ell) (ell := ell.1)
        twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual head| ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        originalErrorTargetWholeGeometricMajorant two hd compatible terminalRootCap
          positive tau fA boundaries target head := by
  have capPositive : ∀ layer, 1 ≤ layer → layer ≤ ell.1 - 1 → 1 ≤ parameters.Lambda layer := by
    intro layer positive bounded
    exact prefixCap ⟨layer, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩
  have capNext : parameters.Lambda (ell.1 - 1 + 1) =
      (parameters.definition57ParametersAt ell).Lambda := by
    change parameters.Lambda (ell.1 - 1 + 1) = parameters.Lambda ell.1
    congr 1
    omega
  have first := ae_actualNextErrorOne_paperMarkedBound
    (parameters := parameters.definition57ParametersAt ell) (ell := ell.1) (s := s)
    twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual
    (Finset.mem_Icc.mp ell.2).1 capPositive capNext finite
    (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) terminalFactorL1
    cumulant previousL1 residualL1 previousExpansion
  have target := ae_actualErrorClassPaperSum_le_originalErrorTargetSum_of_bounded_prior two hd compatible terminalRootCap
    positive tau fA boundaries small prefixCap (by omega : 1 ≤ parameters.Lambda ell.1)
    f0 finite initialL1 prefixFactorL1 terminalFactorL1 cumulant.coherent inductionBound
  filter_upwards [first, target] with head firstBound targetBound
  simp only [tsum_fintype] at firstBound
  exact firstBound.trans targetBound


end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorIdentitySource
