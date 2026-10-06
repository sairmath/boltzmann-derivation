module

public import Boltzmann.HardSphere.Section5ActualFirstErrorPaperInput
public import Boltzmann.HardSphere.Section5ActualErrorPaperOrbitCollapse
public import Boltzmann.HardSphere.Section5ActualErrorSplit
public import Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorWholeMajorant

/-!
# The actual first error reaches the original whole error target

The initial correlation is dominated before the PAPER operator by its
initial tensor. The existing complete PAPER orbit collapse is applied to
the auxiliary empty-mark tensor row, retaining every original permutation
and inverse factorial. Only the empty forest is attached; the original
first-error source injection supplies coefficient one on the original
error target. The actual initial cumulants are neither changed nor bounded
individually here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFirstErrorWholeBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5GeometricCSourceWeight Section5ActualErrorPaperOrbitCollapse Section5ActualErrorSplit
open Section5FirstPieceInitialForestErrorSourceInjection Section5FirstPieceInitialForestErrorWholeMajorant
open Section5FirstPieceInitialForestErrorPaperMajorant Section5ChosenFirstErrorGeometricMajorant
open Definition317ActualGeometricDynamics
open scoped NNReal ENNReal BigOperators
noncomputable section

private def tensorMarks (d : ℕ) : Definition514RelabelingCoherentCumulant d where
  value H _ := if H.card = 0 then 1 else 0
  natural := by
    intro source target names root
    have card : target.card = source.card := by
      simpa only [Fintype.card_coe] using (Fintype.card_congr names).symm
    simp only [card]

private abbrev Marks (M : LabeledMolecule) :=
  {H : Finset ℕ // H ∈ M.labels.labelSet.powerset}

private def paperIntegral {d N layer : ℕ} (M : Definition57OneLayerMolecule layer)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (index : Definition57ExactPaperOAtomIndexing M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth) (input : Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d M.molecule.data) : ℝ :=
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
      phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index initial * input initial)
        (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))

private theorem tensor_mark_input {d : ℕ} (M : LabeledMolecule)
    (f0 : OneParticleProbabilityDensity d) (H : Marks M) :
    sourceInput M H.1 (Finset.mem_powerset.mp H.2)
        (fun point => |(f0 point).toReal|) (fun previous => |(tensorMarks d).value H.1 previous|) =
      fun initial => if H.1 = ∅ then (∏ particle : Fin M.data.incidence.lineCount,
        (f0 (initial particle)).toReal) else 0 := by
  funext initial
  by_cases empty : H.1 = ∅
  · simp only [sourceInput, tensorMarks, empty, Finset.card_empty, ↓reduceIte,
      abs_one, Finset.notMem_empty, abs_of_nonneg ENNReal.toReal_nonneg, mul_one]
    exact Fintype.prod_equiv Identity.equivFin _ _ (fun _ => rfl)
  · simp only [sourceInput, tensorMarks, Finset.card_eq_zero, empty, ↓reduceIte,
      abs_zero, mul_zero]

private theorem tensor_row_read {d N layer : ℕ} (M : Definition57OneLayerMolecule layer)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (index : Definition57ExactPaperOAtomIndexing M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    (∑ H : Marks M.molecule,
      ENNReal.ofReal (paperIntegral M deleted bounds index hd positive Lambda Gamma tau
        (sourceInput M.molecule H.1 (Finset.mem_powerset.mp H.2)
          (fun point => |(f0 point).toReal|) (fun previous => |(tensorMarks d).value H.1 previous|)) root)) =
      ENNReal.ofReal (paperIntegral M deleted bounds index hd positive Lambda Gamma tau
        (fun initial => ∏ particle, (f0 (initial particle)).toReal) root) := by
  let empty : Marks M.molecule := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  rw [Finset.sum_eq_single empty]
  · rw [tensor_mark_input]
    simp only [empty, ↓reduceIte]
  · intro H _ different
    have nonempty : H.1 ≠ ∅ := fun same => different (Subtype.ext same)
    rw [tensor_mark_input]
    simp only [nonempty, ↓reduceIte, paperIntegral, mul_zero, phaseFiberSumReal,
      tsum_zero, integral_zero, ENNReal.ofReal_zero]
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

private theorem pull_paper_roots {d s : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    {P : MoleculeRootConfiguration d M.data → Prop} (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume, P (remark513PaperConfigurationToMoleculeRoot M s roots
      ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  let names := (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)
  have pulled := (volume_measurePreserving_piCongrLeft
    (fun _ : RootLine M.data.layers => PhasePoint d) names.symm).quasiMeasurePreserving.ae good
  filter_upwards [pulled] with head law
  have read : MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) names.symm head =
      remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply names.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (names line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply,
      paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  exact read ▸ law

private theorem ofReal_sum_le {I : Type*} [Fintype I] (term : I → ℝ) :
    ENNReal.ofReal (∑ i, term i) ≤ ∑ i, ENNReal.ofReal (term i) := by
  have bound (indices : Finset I) : ENNReal.ofReal (∑ i ∈ indices, term i) ≤
      ∑ i ∈ indices, ENNReal.ofReal (term i) := by
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, ENNReal.ofReal_zero, le_refl]
    | @insert i indices absent ih =>
      rw [Finset.sum_insert absent, Finset.sum_insert absent]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  exact bound Finset.univ

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {d s : ℕ}
  (first : ell.1 = 1) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d)
  (finite : ∀ point, f0 point ≠ ⊤)

private abbrev Anchor (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  Definition537PhysicalErrorTailPlacementAnchor cls
    (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

private abbrev base (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  errorAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FErrorParticleCount cls - s) le_rfl

include first finite in
private theorem ae_class_correlation_le_tensor
    (capPositive : 1 ≤ parameters.Lambda ell.1)
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal (actualErrorCorrelationClassTerm hd positive tau parameters.Lambda (ell.1 - 1) f0 cls head) ≤
        actualErrorClassPaperMarkedRow hd positive tau cls (fun point => (f0 point).toReal) (tensorMarks d) head := by
  by_cases present : Nonempty (Anchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · let endpoint := fun permutation : NonrootLinePermutation anchor.representative.1 => base cls anchor full permutation
      let row := fun permutation (input : Configuration d (fullErrorRetainedOneLayer (endpoint permutation)).molecule.data.incidence.lineCount → ℝ)
          (head : Configuration d s) =>
        paperIntegral (fullErrorRetainedOneLayer (endpoint permutation)) (fullErrorRetainedDeletion (endpoint permutation))
          (fullErrorRetained_labelBounds (endpoint permutation)) (fullErrorRetainedIndex (endpoint permutation))
          hd positive (parameters.definition57ParametersAt ell).Lambda (parameters.definition57ParametersAt ell).Gamma tau input
          (remark513PaperConfigurationToMoleculeRoot (fullErrorRetainedOneLayer (endpoint permutation)).molecule s
            (fullErrorRetainedRepresentative_conditions (endpoint permutation)).1.1.1.2.2.1
            ((paperConfigurationMeasurableEquiv d s).symm head))
      have each := ae_all_iff.mpr (fun permutation : NonrootLinePermutation anchor.representative.1 =>
        pull_paper_roots (fullErrorRetainedOneLayer (endpoint permutation)).molecule
          (fullErrorRetainedRepresentative_conditions (endpoint permutation)).1.1.1.2.2.1
          (ae_fullErrorInitialCorrelation_le_tensor (endpoint permutation) hd positive tau first capPositive f0 finite))
      filter_upwards [each] with head law
      let correlation := fun permutation => row permutation
        (fun initial => |actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive parameters.Lambda parameters.Gamma tau.1 (ell.1 - 1) f0)
          (fullErrorRetainedOneLayer (endpoint permutation)).molecule.data.incidence.lineCount initial|) head
      let tensor := fun permutation => row permutation (fun initial => ∏ particle, (f0 (initial particle)).toReal) head
      have bounded : ∀ permutation, correlation permutation ≤ tensor permutation := fun permutation => law permutation
      have read (permutation : NonrootLinePermutation anchor.representative.1) :=
        tensor_row_read (fullErrorRetainedOneLayer (endpoint permutation)) (fullErrorRetainedDeletion (endpoint permutation))
          (fullErrorRetained_labelBounds (endpoint permutation)) (fullErrorRetainedIndex (endpoint permutation))
          hd positive (parameters.definition57ParametersAt ell).Lambda (parameters.definition57ParametersAt ell).Gamma tau f0
          (remark513PaperConfigurationToMoleculeRoot (fullErrorRetainedOneLayer (endpoint permutation)).molecule s
            (fullErrorRetainedRepresentative_conditions (endpoint permutation)).1.1.1.2.2.1
            ((paperConfigurationMeasurableEquiv d s).symm head))
      rw [actualErrorCorrelationClassTerm, dite_eq_left present, dite_eq_left full,
        actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_left full]
      change ENNReal.ofReal (definition48InverseFactorialReal
          (definition537Definition511FErrorParticleCount cls - s) * ∑ permutation, correlation permutation) ≤ _
      rw [ENNReal.ofReal_mul (show 0 ≤ definition48InverseFactorialReal
        (definition537Definition511FErrorParticleCount cls - s) from ENNReal.toReal_nonneg)]
      apply (mul_le_mul_right (ofReal_sum_le correlation) _).trans
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro permutation _
      exact (ENNReal.ofReal_le_ofReal (bounded permutation)).trans_eq (read permutation).symm
    · filter_upwards [] with head
      have notFull : ¬(Classical.choice present).representative.1.data.IsFull := full
      rw [actualErrorCorrelationClassTerm, dite_eq_left present, dite_eq_right notFull,
        actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_right notFull,
        ENNReal.ofReal_zero]
  · filter_upwards [] with head
    simp only [actualErrorCorrelationClassTerm, actualErrorClassPaperMarkedRow,
      dite_eq_right present, ENNReal.ofReal_zero, le_refl]

private abbrev SupportedClass :=
  {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
    ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}

private abbrev present (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Classical.choose cls.2
private abbrev anchor (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Classical.choice (present cls)
private theorem anchor_full (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    (anchor cls).representative.1.data.IsFull := Classical.choose_spec cls.2

private abbrev chosen (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  definition511FErrorRemark513ChosenNormalizedRepresentative (parameters.definition57ParametersAt ell) ell.1 s cls
private abbrev chosenOne (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  definition57ExactFErrorToOneLayerMolecule (parameters.definition57ParametersAt ell) ell.1 s (chosen cls)

private def chosenIso (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    LabeledMoleculeIso (anchor cls).representative.1 (chosen cls.1).1 := by
  let original : Definition57ExactFError (parameters.definition57ParametersAt ell) ell.1 s :=
    ⟨(anchor cls).representative.1, (anchor cls).error.1⟩
  have sourceClass : definition511FErrorClass (parameters.definition57ParametersAt ell) ell.1 s original = cls.1 := by
    simpa only [original, definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using (anchor cls).definition511_eq
  exact Classical.choice ((definition511FErrorClass_eq_iff (parameters.definition57ParametersAt ell) ell.1 s
    original (chosen cls.1)).mp (sourceClass.trans
      (definition511FErrorClass_chosenNormalizedRepresentative (parameters.definition57ParametersAt ell) ell.1 s cls.1).symm))

private theorem chosen_full (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    (chosen cls.1).1.data.IsFull := (chosenIso cls).dataIso.isFull_iff.mpr (anchor_full cls)

private theorem chosen_noLinks (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    (chosen cls.1).1.data.incidence.linkCount = 0 := by
  have count : (anchor cls).representative.1.data.incidence.linkCount =
      (chosen cls.1).1.data.incidence.linkCount := by
    simpa only [Identity.card] using Fintype.card_congr (chosenIso cls).dataIso.incidenceIso.linkEquiv
  exact count.symm.trans (anchor cls).error.2

private def emptyForest : Equation571InitialForestSummand (∅ : Finset ℕ) := by
  refine ⟨∅, ?_, fun vertex => isEmptyElim vertex⟩
  constructor
  · intro vertex
    exact isEmptyElim vertex
  · intro target
    rcases target with edge | component
    · exact (Finset.notMem_empty _ edge.2).elim
    · induction component using Quotient.inductionOn with
      | _ vertex => exact isEmptyElim vertex

private def emptyBoundary : emptyForest.Edge → InitialLinkBoundaryConvention :=
  fun edge => (Finset.notMem_empty _ edge.2).elim

private def source (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    {source : Source (parameters.definition57ParametersAt ell) ell.1 s //
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s source.1.1).1.data.IsFull} :=
  ⟨⟨⟨cls.1, chosen_noLinks cls⟩, ⟨⟨∅, Finset.empty_subset _⟩, emptyForest⟩⟩, chosen_full cls⟩

private theorem source_injective : Function.Injective
    (source (parameters := parameters) (ell := ell) (s := s)) := by
  intro left right equal
  exact Subtype.ext (congrArg (fun value => value.1.1.1) equal)

private def chosenDeletion (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    AllODeletedCMolecule (chosen cls.1).1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _ (chosen cls.1).1.wellFormed (chosen_full cls))

private theorem chosenBounds (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (line : (chosen cls).1.data.incidence.Line) :
    (chosen cls).1.labels line ∈ Finset.Icc 1 (chosen cls).1.data.incidence.particleLineNumber := by
  have member := ((chosen cls).1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  rw [definition511FErrorChosenNormalizedRepresentative_normalized
    (parameters.definition57ParametersAt ell) ell.1 s cls] at member
  exact member

private theorem chosenIndex (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :
    Definition57ExactPaperOAtomIndexing (chosenOne cls) :=
  definition57ExactPaperOAtomIndexing_of_forest (chosenOne cls) (chosen cls).2.1.2.2.2.2.2

variable (fA : ApproximateOneParticleDensity d)

private def sourceWhole (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s))
    (head : Configuration d s) : ℝ≥0∞ :=
  chosenFirstErrorWholeMajorant first (source cls).1 (source cls).2 hd positive tau fA
    (chosenForestBoundary first (source cls).1 emptyBoundary)
    ((paperConfigurationMeasurableEquiv d s).symm head)

private theorem empty_forest_input (boundary : emptyForest.Edge → InitialLinkBoundaryConvention)
    (root : LabelConfiguration d (∅ : Finset ℕ)) :
    initialForestInput emptyForest epsilon fA boundary root = 1 := by
  letI : IsEmpty emptyForest.Edge := ⟨fun edge => (Finset.notMem_empty _ edge.2).elim⟩
  simp only [initialForestInput, Fintype.prod_empty, mul_one]

private theorem ae_supported_tensor_whole
    (initialFA : fA 0 = fun point => (f0 point).toReal)
    (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualErrorClassPaperMarkedRow hd positive tau cls.1 (fun point => (f0 point).toReal) (tensorMarks d) head ≤
        sourceWhole first hd positive tau fA cls head := by
  have collapse := ae_actualErrorClassPaperMarkedRow_eq_chosen cls.1 hd positive tau
    (fun point => (f0 point).toReal) (tensorMarks d)
  rcases ell with ⟨level, levelGood⟩
  change level = 1 at first
  subst level
  have original := ae_firstErrorForestPaper_whole_majorant rfl (source cls).1 (chosen_full cls)
    (chosenDeletion cls) (chosenBounds cls.1) hd positive tau (chosenIndex cls.1)
  have pulled := ((measurePreserving_paperConfigurationToConfiguration d s).symm
    (paperConfigurationMeasurableEquiv d s)).quasiMeasurePreserving.ae original
  filter_upwards [collapse, pulled] with head row majorant
  rw [row, actualErrorClassChosenPaperMarkedRow, dite_eq_left (present cls), dite_eq_left (anchor_full cls)]
  change (∑ H : Marks (chosen cls.1).1,
    ENNReal.ofReal (paperIntegral (chosenOne cls.1) (chosenDeletion cls) (chosenBounds cls.1)
      (chosenIndex cls.1) hd positive _ _ tau
      (sourceInput (chosen cls.1).1 H.1 (Finset.mem_powerset.mp H.2)
        (fun point => |(f0 point).toReal|) (fun previous => |(tensorMarks d).value H.1 previous|))
      (remark513PaperConfigurationToMoleculeRoot (chosen cls.1).1 s (chosen cls.1).2.1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head)))) ≤ _
  refine (tensor_row_read (chosenOne cls.1) (chosenDeletion cls) (chosenBounds cls.1)
    (chosenIndex cls.1) hd positive _ _ tau f0
    (remark513PaperConfigurationToMoleculeRoot (chosen cls.1).1 s (chosen cls.1).2.1.2.2.1
      ((paperConfigurationMeasurableEquiv d s).symm head))).trans_le ?_
  have input : sourceInput (chosen cls.1).1 ∅ (Finset.empty_subset _)
      (fun point => |fA 0 point|) (initialForestInput emptyForest epsilon fA emptyBoundary) =
      fun initial => ∏ particle : Fin (chosen cls.1).1.data.incidence.lineCount, (f0 (initial particle)).toReal := by
    funext initial
    simp only [sourceInput, Finset.notMem_empty, ↓reduceIte, empty_forest_input,
      initialFA, abs_of_nonneg ENNReal.toReal_nonneg, mul_one]
    exact Fintype.prod_equiv Identity.equivFin _ _ (fun _ => rfl)
  have whole := majorant fA emptyBoundary
  change ENNReal.ofReal |paperIntegral (chosenOne cls.1) (chosenDeletion cls) (chosenBounds cls.1)
      (chosenIndex cls.1) hd positive _ _ tau
      (sourceInput (chosen cls.1).1 ∅ (Finset.empty_subset _)
        (fun point => |fA 0 point|) (initialForestInput emptyForest epsilon fA emptyBoundary))
      (remark513PaperConfigurationToMoleculeRoot (chosen cls.1).1 s (chosen cls.1).2.1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head))| ≤ _ at whole
  rw [input] at whole
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans whole

private instance classFinite : Finite
    (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := definition511FError_finite
private instance classFintype : Fintype
    (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := Fintype.ofFinite _
private instance supportedFintype : Fintype
    (SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Subtype.fintype (fun cls => ∃ present : Nonempty (Anchor cls),
    (Classical.choice present).representative.1.data.IsFull)
private instance targetFintype : Fintype
    (ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s)) := Fintype.ofFinite _

variable (rootCap : s ≤ parameters.A ell.1)

private def sourceTarget (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s) :=
  attachedSourceToErrorRootFiber first rootCap (source cls)

private theorem sourceTarget_injective : Function.Injective
    (sourceTarget (s := s) first rootCap) := by
  intro left right equal
  exact source_injective (attachedSourceToErrorRootFiber_injective first rootCap equal)

/-- The original exact first-error target, with its attained empty-forest
whole-Q representative and zero outside that actual source image. -/
def firstErrorTargetWholeMajorant
    (target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s))
    (head : Configuration d s) : ℝ≥0∞ :=
  if attained : ∃ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
      sourceTarget first rootCap cls = target then
    sourceWhole first hd positive tau fA (Classical.choose attained) head
  else 0

private theorem target_read (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s))
    (head : Configuration d s) :
    firstErrorTargetWholeMajorant first hd positive tau fA rootCap (sourceTarget first rootCap cls) head =
      sourceWhole first hd positive tau fA cls head := by
  have attained : ∃ selected : SupportedClass (parameters := parameters) (ell := ell) (s := s),
      sourceTarget first rootCap selected = sourceTarget first rootCap cls := ⟨cls, rfl⟩
  rw [firstErrorTargetWholeMajorant, dite_eq_left attained]
  exact congrArg (fun selected => sourceWhole first hd positive tau fA selected head)
    (sourceTarget_injective first rootCap (Classical.choose_spec attained))

private theorem source_sum_le_target (head : Configuration d s) :
    (∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
      sourceWhole first hd positive tau fA cls head) ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        firstErrorTargetWholeMajorant first hd positive tau fA rootCap target head := by
  let embed := sourceTarget (s := s) first rootCap
  let weight := fun target => firstErrorTargetWholeMajorant first hd positive tau fA rootCap target head
  calc
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s), weight (embed cls) := by
      apply Finset.sum_congr rfl
      intro cls _
      exact (target_read first hd positive tau fA rootCap cls head).symm
    _ = ∑ target ∈ Finset.univ.image embed, weight target := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal => sourceTarget_injective first rootCap equal)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro target _ _
      exact bot_le

private theorem unsupported_zero
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (unsupported : ¬∃ present : Nonempty (Anchor cls),
      (Classical.choice present).representative.1.data.IsFull) (head : Configuration d s) :
    actualErrorClassPaperMarkedRow hd positive tau cls (fun point => (f0 point).toReal) (tensorMarks d) head = 0 := by
  by_cases present : Nonempty (Anchor cls)
  · rw [actualErrorClassPaperMarkedRow, dite_eq_left present,
      dite_eq_right (fun full => unsupported ⟨present, full⟩)]
  · rw [actualErrorClassPaperMarkedRow, dite_eq_right present]

private theorem ae_tensor_class_sum_le_target
    (initialFA : fA 0 = fun point => (f0 point).toReal) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
        actualErrorClassPaperMarkedRow hd positive tau cls (fun point => (f0 point).toReal) (tensorMarks d) head) ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        firstErrorTargetWholeMajorant first hd positive tau fA rootCap target head := by
  have each := ae_all_iff.mpr (fun cls : SupportedClass (parameters := parameters) (ell := ell) (s := s) =>
    ae_supported_tensor_whole first hd positive tau f0 fA initialFA cls)
  filter_upwards [each] with head bounded
  let value := fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    actualErrorClassPaperMarkedRow hd positive tau cls (fun point => (f0 point).toReal) (tensorMarks d) head
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
      ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull) value
  have vanish : (∑ cls : {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
      ¬∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}, value cls.1) = 0 := by
    apply Finset.sum_eq_zero
    intro cls _
    exact unsupported_zero hd positive tau f0 cls.1 cls.2 head
  rw [vanish, add_zero] at split
  calc
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s), value cls.1 := split.symm
    _ ≤ ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
        sourceWhole first hd positive tau fA cls head := Finset.sum_le_sum (fun cls _ => bounded cls)
    _ ≤ _ := source_sum_le_target first hd positive tau fA rootCap head

include finite in
/-- The unchanged first actual error is bounded by the same original
whole error target using only its genuine initial law. No previous PAPER
induction estimate, individual initial cumulant bound, or singleton-forest
claim is assumed. The original residual in the error split is retained. -/
theorem ae_actualNextErrorOne_first_le_originalErrorTargetSum
    (twoCap : 2 ≤ parameters.Lambda ell.1)
    (initialFA : fA 0 = fun point => (f0 point).toReal)
    (residual : ∀ N, Configuration d N → ℝ) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualNextErrorOne
        (parameters := parameters.definition57ParametersAt ell) (ell := ell.1)
        twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual head| ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        firstErrorTargetWholeMajorant first hd positive tau fA rootCap target head := by
  have capPositive : ∀ layer, 1 ≤ layer → layer ≤ ell.1 - 1 → 1 ≤ parameters.Lambda layer := by
    intro layer positiveLayer bounded
    omega
  have capNext : parameters.Lambda (ell.1 - 1 + 1) = (parameters.definition57ParametersAt ell).Lambda := by
    change parameters.Lambda (ell.1 - 1 + 1) = parameters.Lambda ell.1
    congr 1
    omega
  have original := ae_actualCorrelation_expansion (parameters := parameters.definition57ParametersAt ell)
    (ell := ell.1) (s := s) twoCap hd positive tau (Finset.mem_Icc.mp ell.2).1
    parameters.Lambda (ell.1 - 1) capPositive capNext f0 finite
  have rows := ae_all_iff.mpr (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    ae_class_correlation_le_tensor first hd positive tau f0 finite (by omega) cls)
  have target := ae_tensor_class_sum_le_target first hd positive tau f0 fA rootCap initialFA
  filter_upwards [original, rows, target] with head expansion bounded targetBound
  have budgetNonnegative : 0 ≤ actualErrorResidualBudget (parameters := parameters.definition57ParametersAt ell)
      (ell := ell.1) hd positive tau residual head :=
    tsum_nonneg (fun _ => ENNReal.toReal_nonneg)
  have firstNonnegative : 0 ≤ actualNextErrorOne (parameters := parameters.definition57ParametersAt ell)
      (ell := ell.1) twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual head := le_max_right _ _
  have errorBound : |actualNextErrorOne (parameters := parameters.definition57ParametersAt ell)
      (ell := ell.1) twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual head| ≤
      |actualOneLayerCorrelationError (parameters := parameters.definition57ParametersAt ell)
        (ell := ell.1) twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 head| := by
    rw [abs_of_nonneg firstNonnegative]
    exact max_le (sub_le_self _ budgetNonnegative) (abs_nonneg _)
  have correlationBound := expansion.2
  simp only [tsum_fintype] at correlationBound
  exact ((ENNReal.ofReal_le_ofReal (errorBound.trans correlationBound)).trans
    ((ofReal_sum_le _).trans (Finset.sum_le_sum (fun cls _ => bounded cls)))).trans targetBound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFirstErrorWholeBound

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFirstErrorWholeBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5ActualErrorPaperOrbitCollapse Section5ActualErrorSplit
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- The original first-layer class is bounded before geometric comparison
by its complete PAPER tensor row, with all permutations retained. -/
theorem ae_actualFirstErrorCorrelationClass_le_tensorPaperRow
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {d s : ℕ}
    (first : ell.1 = 1) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤) (capPositive : 1 ≤ parameters.Lambda ell.1)
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal (actualErrorCorrelationClassTerm hd positive tau parameters.Lambda (ell.1 - 1) f0 cls head) ≤
        actualErrorClassPaperMarkedRow hd positive tau cls (fun point => (f0 point).toReal) (tensorMarks d) head :=
  ae_class_correlation_le_tensor first hd positive tau f0 finite capPositive cls

/-- Compare each PAPER class integral with its own original whole Q, and
only then use the existing source injection on the integral values. The
geometric root functions need not be measurable. -/
theorem firstErrorTensorPaperIntegralSum_le_originalTargetIntegralSum
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {d s : ℕ}
    (first : ell.1 = 1) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d)
    (fA : ApproximateOneParticleDensity d) (rootCap : s ≤ parameters.A ell.1)
    (initialFA : fA 0 = fun point => (f0 point).toReal) :
    (∑ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
      ∫⁻ head : Configuration d s,
        actualErrorClassPaperMarkedRow hd positive tau cls (fun point => (f0 point).toReal) (tensorMarks d) head) ≤
      ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
        ∫⁻ head : Configuration d s,
          firstErrorTargetWholeMajorant first hd positive tau fA rootCap target head := by
  let value := fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    ∫⁻ head : Configuration d s,
      actualErrorClassPaperMarkedRow hd positive tau cls (fun point => (f0 point).toReal) (tensorMarks d) head
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
      ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull) value
  have vanish : (∑ cls : {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
      ¬∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}, value cls.1) = 0 := by
    apply Finset.sum_eq_zero
    intro cls _
    calc
      value cls.1 = ∫⁻ _head : Configuration d s, (0 : ℝ≥0∞) :=
        lintegral_congr (fun head => unsupported_zero hd positive tau f0 cls.1 cls.2 head)
      _ = 0 := lintegral_zero
  rw [vanish, add_zero] at split
  let embed := sourceTarget (s := s) first rootCap
  let weight := fun target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s) =>
    ∫⁻ head : Configuration d s, firstErrorTargetWholeMajorant first hd positive tau fA rootCap target head
  calc
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s), value cls.1 := split.symm
    _ ≤ ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
        ∫⁻ head : Configuration d s, sourceWhole first hd positive tau fA cls head := by
      apply Finset.sum_le_sum
      intro cls _
      exact lintegral_mono_ae (ae_supported_tensor_whole first hd positive tau f0 fA initialFA cls)
    _ = ∑ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s), weight (embed cls) := by
      apply Finset.sum_congr rfl
      intro cls _
      exact lintegral_congr (fun head => (target_read first hd positive tau fA rootCap cls head).symm)
    _ = ∑ target ∈ Finset.univ.image embed, weight target := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal => sourceTarget_injective first rootCap equal)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro target _ _
      exact bot_le

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFirstErrorWholeBound

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFirstErrorWholeBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FirstPieceInitialForestErrorSourceInjection
open Section5ChosenFirstErrorGeometricMajorant
open Section15StructuralEngine Section15StructuralEngine.Section5FirstExceptionalSourceInjection
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)

/-- Exactly the attained image of the original supported first-error
sources. The surrounding original root fiber is not assumed full. -/
def firstErrorAttainedTargetImage :
    Finset (ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s)) :=
  Finset.univ.image (sourceTarget first rootCap)

private def attainedClass (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    SupportedClass (parameters := parameters) (ell := ell) (s := s) :=
  Classical.choose (Finset.mem_image.mp target.2)

private theorem attainedClass_target (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    sourceTarget first rootCap (attainedClass first rootCap target) = target.1 :=
  (Classical.choose_spec (Finset.mem_image.mp target.2)).2

/-- The same actual full empty-forest source selected by its attained target,
using the original faithful source map rather than a quotient representative. -/
def firstErrorAttainedSource (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    {original : Section5FirstPieceInitialForestErrorSourceInjection.Source
        (parameters.definition57ParametersAt ell) ell.1 s //
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s original.1.1).1.data.IsFull} :=
  source (attainedClass first rootCap target)

private abbrev attainedChosen (target : ↥(firstErrorAttainedTargetImage first rootCap)) :=
  chosenSource first (firstErrorAttainedSource first rootCap target).1

private abbrev attainedSequence (target : ↥(firstErrorAttainedTargetImage first rootCap)) :=
  firstErrorSequence first (attainedChosen first rootCap target)

private abbrev attainedTerminal (target : ↥(firstErrorAttainedTargetImage first rootCap)) :=
  definition511FErrorRemark513ChosenNormalizedRepresentative
    (parameters.definition57ParametersAt ell) ell.1 s (attainedChosen first rootCap target).1

private theorem attained_piece_read (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (piece : PositiveCumulantLayerIndex ell.1) :
    ((attainedSequence first rootCap target).pieces piece).1 =
      (attainedTerminal first rootCap target).1 := by
  have terminal : piece = equation587TerminalPositiveLayer ell := by
    apply Subtype.ext
    have bounds := Finset.mem_Icc.mp piece.2
    change piece.1 = ell.1
    omega
  subst piece
  unfold attainedSequence firstErrorSequence
  exact section15ExceptionalSequence_piece_terminal _ _ _ _ _ _ _ _ _ _

private theorem attained_member (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    Definition57ExactIsFErrorRepresentativeAtRoot (parameters.definition57ParametersAt ell)
      ell.1 (Finset.Icc 1 s) (attainedTerminal first rootCap target).1 :=
  (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff
    (parameters.definition57ParametersAt ell) ell.1 s _).mpr
      (attainedTerminal first rootCap target).2

private theorem attained_qualified (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    MoleculeData.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)
      (attainedSequence first rootCap target).terminalAnchoredCandidate := by
  let selected := attainedChosen first rootCap target
  let forest : Equation571InitialForestSummand
      ((attainedSequence first rootCap target).roots (equation588ZeroRootIndex ell)) :=
    selected.2.2.1
  unfold attainedSequence firstErrorSequence
  apply actualErrorTerminalSplice_exactError_of_literalInitialForest
    _ _ _ _ _ (attained_member first rootCap target) _ (by simpa using rootCap) forest
  · intro piece before
    have bounds := Finset.mem_Icc.mp piece.2
    omega
  · change forest.Realizes
      ((attainedSequence first rootCap target).pieces (equation588FirstPositiveLayer ell)).1
    rw [attained_piece_read]
    exact selected.2.2.2

/-- The actual structural whole of the selected source, with its original
bounded error qualification. No arbitrary quotient representative is chosen. -/
def firstErrorAttainedRepresentative (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    {M : LabeledMolecule //
      MoleculeData.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell) M} :=
  ⟨(attainedSequence first rootCap target).terminalAnchoredCandidate,
    attained_qualified first rootCap target⟩

/-- The actual whole represents precisely this attained original class,
is full, and has the original literal root set. -/
theorem firstErrorAttainedRepresentative_spec
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    Quotient.mk _ (firstErrorAttainedRepresentative first rootCap target) = target.1.1 ∧
      (firstErrorAttainedRepresentative first rootCap target).1.data.IsFull ∧
      (firstErrorAttainedRepresentative first rootCap target).1.labels.rootLabelSet
        (firstErrorAttainedRepresentative first rootCap target).1.data.layers = Finset.Icc 1 s := by
  refine ⟨?_, ?_, (attainedSequence first rootCap target).terminalAnchoredCandidate_rootLabelSet⟩
  · exact congrArg
      (fun value : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s) => value.1)
      (attainedClass_target first rootCap target)
  · apply equation588CandidateMoleculeData_isFull (attainedSequence first rootCap target)
    intro piece
    rw [attained_piece_read]
    exact (chosenSource_full_iff first (firstErrorAttainedSource first rootCap target).1).mpr
      (firstErrorAttainedSource first rootCap target).2

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- On an attained target, the old weight reads its same selected source's
original whole Q, with the original empty-forest boundary and paper roots. -/
theorem firstErrorAttainedTargetWholeMajorant_read
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) (head : Configuration d s) :
    firstErrorTargetWholeMajorant first hd positive tau fA rootCap target.1 head =
      chosenFirstErrorWholeMajorant first
        (firstErrorAttainedSource first rootCap target).1
        (firstErrorAttainedSource first rootCap target).2 hd positive tau fA
        (Section5FirstPieceInitialForestErrorPaperMajorant.chosenForestBoundary first
          (firstErrorAttainedSource first rootCap target).1 emptyBoundary)
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
  change firstErrorTargetWholeMajorant first hd positive tau fA rootCap target.1 head =
    sourceWhole first hd positive tau fA (attainedClass first rootCap target) head
  rw [← attainedClass_target first rootCap target]
  exact target_read first hd positive tau fA rootCap (attainedClass first rootCap target) head

/-- The full original target sum reduces exactly to its attained image.
Only its already defined zero branch is removed; no integral is changed. -/
theorem firstErrorTargetWholeIntegral_sum_eq_attained_sum :
    (∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
      ∫⁻ head : Configuration d s,
        firstErrorTargetWholeMajorant first hd positive tau fA rootCap target head) =
      ∑ target : ↥(firstErrorAttainedTargetImage first rootCap),
        ∫⁻ head : Configuration d s,
          firstErrorTargetWholeMajorant first hd positive tau fA rootCap target.1 head := by
  let weight : ExactDefinition320FErrorRootFiber
      (parameters.fParameters ell) (Finset.Icc 1 s) → ℝ≥0∞ := fun target =>
    ∫⁻ head : Configuration d s,
      firstErrorTargetWholeMajorant first hd positive tau fA rootCap target head
  change (∑ target, weight target) =
    ∑ target : ↥(firstErrorAttainedTargetImage first rootCap), weight target.1
  refine Eq.trans ?_ (Finset.sum_subtype
    (firstErrorAttainedTargetImage first rootCap) (fun _ => Iff.rfl) weight)
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro target _ outside
  have absent : ¬∃ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
      sourceTarget first rootCap cls = target := by
    rintro ⟨cls, same⟩
    exact outside (Finset.mem_image.mpr ⟨cls, Finset.mem_univ _, same⟩)
  calc
    _ = ∫⁻ _head : Configuration d s, (0 : ℝ≥0∞) := by
      apply lintegral_congr
      intro head
      rw [firstErrorTargetWholeMajorant, dite_eq_right absent]
    _ = 0 := lintegral_zero

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFirstErrorWholeBound
