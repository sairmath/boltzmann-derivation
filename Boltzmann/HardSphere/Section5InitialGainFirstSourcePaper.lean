module

public import Boltzmann.HardSphere.Section5InitialGainFirstPaperExpansion
public import Boltzmann.HardSphere.Section5InitialGainFirstSourceInjection
public import Boltzmann.HardSphere.Section5InitialGainMarkedPaperNaturality
public import Boltzmann.HardSphere.Section5InitialGainAttachmentPaper
public import Boltzmann.HardSphere.Section5InitialGainFullSourcePaperSum
public import Boltzmann.HardSphere.Section5ActualNextCoherentCumulant

/-!
# The actual first corrected PAPER source sum

Attach the initial forest to each original full, unlinked first row. The
proved physical PAPER identity and marked native covariance identify that
row with its actual normalized recursive source. The faithful source map
then enlarges the sum with coefficient one. The final startup estimate
uses the genuine initial cumulant bound, with no forest-bound premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFirstSourcePaper
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Estimates
open Equation587OriginalClassSections
open Equation587OriginalRecursiveChoices (layerCaps)
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource
open Section5InitialGainFirstSourceInjection
open Section5FirstPieceInitialForestAttachment Section5FirstPieceInitialForestDynamics
open Section5InitialGainForestWeight Section5InitialGainAttachmentPaper
open Section5InitialGainFullSourcePaperHistory Section5InitialGainFullSourcePaperSum
open Section5InitialGainFirstPaperExpansion
open Definition317ActualGeometricDynamics
open scoped NNReal ENNReal BigOperators
noncomputable section

private def firstLayer (parameters : Proposition325Parameters) :
    PositiveCumulantLayerIndex parameters.L :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, parameters.L_positive⟩⟩

private abbrev StepChoice (parameters : Proposition325Parameters) (Q : Finset ℕ) :=
  Choice (normalizedSections parameters 1 Q)

private instance stepFinite (parameters : Proposition325Parameters) (Q : Finset ℕ) :
    Finite (StepChoice parameters Q) := choice_finite _
private instance stepFintype (parameters : Proposition325Parameters) (Q : Finset ℕ) :
    Fintype (StepChoice parameters Q) := Fintype.ofFinite _
private instance forestFintype (H : Finset ℕ) : Fintype (Equation571InitialGainForest H) :=
  Fintype.ofFinite _
private instance sourceFinite (parameters : Proposition325Parameters) (Q : Finset ℕ) :
    Finite (SourceChoice (normalizedSections parameters) 1 Q) := sourceChoice_finite _ _ _
private instance fullFintype (parameters : Proposition325Parameters) (Q : Finset ℕ) :
    Fintype (FullSource parameters (firstLayer parameters) Q) := Fintype.ofFinite _

private def marked (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (choice : StepChoice parameters Q) : Definition514MarkedExactFAtRoot (layerCaps parameters 1) 1 Q where
  molecule := (normalizedSections parameters 1 Q).choose choice.1
  previousLabels := (choiceLiteralEquiv (normalizedSections parameters 1 Q) choice).2.1
  previousLabels_subset := (choiceLiteralEquiv (normalizedSections parameters 1 Q) choice).2.2.1

private def deleted {parameters : Proposition325Parameters} {Q : Finset ℕ}
    (M : Definition514MarkedExactFAtRoot (layerCaps parameters 1) 1 Q)
    (full : M.molecule.1.data.IsFull) : AllODeletedCMolecule M.molecule.1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _ M.molecule.1.wellFormed full)

private theorem bounds (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) (choice : StepChoice parameters Q)
    (line : (marked parameters Q choice).molecule.1.data.incidence.Line) :
    (marked parameters Q choice).molecule.1.labels line ∈
      Finset.Icc 1 ((marked parameters Q choice).molecule.1.labels.labelSet.sup id) := by
  let M := (marked parameters Q choice).molecule.1
  have member : M.labels line ∈ M.labels.labelSet := (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  refine Finset.mem_Icc.mpr ⟨?_, Finset.le_sup (f := id) member⟩
  change M.labels line ∈ (definition514QNormalizedLabeledMolecule
    (⟨Quotient.out choice.1, ∅, Finset.empty_subset _⟩ :
      Definition514MarkedExactFAtRoot (layerCaps parameters 1) 1 Q)).labels.labelSet at member
  rw [definition514QNormalizedLabeledMolecule_labelSet] at member
  rcases Finset.mem_union.mp member with root | nonroot
  · exact positiveQ _ root
  · have lower : Q.sup id + 1 ≤ M.labels line := (Finset.mem_Icc.mp nonroot).1
    exact (by omega : 1 ≤ Q.sup id + 1).trans lower

private abbrev Supported (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (choice : StepChoice parameters Q) : Prop :=
  (marked parameters Q choice).molecule.1.data.IsFull ∧
    (marked parameters Q choice).molecule.1.data.incidence.linkCount = 0

private abbrev Row (parameters : Proposition325Parameters) (Q : Finset ℕ) :=
  Σ choice : {choice : StepChoice parameters Q // Supported parameters Q choice},
    Equation571InitialGainForest (marked parameters Q choice.1).previousLabels

private def rowSource {parameters : Proposition325Parameters} {Q : Finset ℕ}
    (row : Row parameters Q) : Source (normalizedSections parameters 1 Q) :=
  ⟨⟨row.1.1.1, row.1.2.2⟩,
    (choiceLiteralEquiv (normalizedSections parameters 1 Q) row.1.1).2, row.2⟩

private theorem rowSource_injective (parameters : Proposition325Parameters) (Q : Finset ℕ) :
    Function.Injective (rowSource (parameters := parameters) (Q := Q)) := by
  intro first second equal
  have choices := congrArg (fun source : Source (normalizedSections parameters 1 Q) =>
    (⟨source.1.1, source.2.1⟩ : LiteralChoice (normalizedSections parameters 1 Q))) equal
  have same : first.1.1 = second.1.1 :=
    (choiceLiteralEquiv (normalizedSections parameters 1 Q)).injective choices
  rcases first with ⟨⟨first, firstGood⟩, firstForest⟩
  rcases second with ⟨⟨second, secondGood⟩, secondForest⟩
  dsimp only at same
  cases same
  have forests : firstForest = secondForest := by
    have tails := (Sigma.mk.inj_iff.mp equal).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq tails)).2
  cases forests
  rfl

private def target {parameters : Proposition325Parameters} {Q : Finset ℕ}
    (row : Row parameters Q) : FullSource parameters (firstLayer parameters) Q :=
  ⟨firstSource (normalizedSections parameters) Q (rowSource row), by
    intro piece
    change (pieceAt (normalizedSections parameters)
      (firstSource (normalizedSections parameters) Q (rowSource row)).1 piece).data.IsFull
    have notLower : ¬piece.1 ≤ 0 := by have positive := (Finset.mem_Icc.mp piece.2).1; omega
    rw [pieceAt, dite_eq_right notLower]
    exact (firstSource_full_iff (normalizedSections parameters) Q (rowSource row)).mpr row.1.2.1⟩

private theorem target_injective (parameters : Proposition325Parameters) (Q : Finset ℕ) :
    Function.Injective (target (parameters := parameters) (Q := Q)) := by
  intro first second equal
  exact rowSource_injective parameters Q
    (firstSource_injective (normalizedSections parameters) Q (congrArg Subtype.val equal))

variable {parameters : Proposition325Parameters} {Q : Finset ℕ}
  (row : Row parameters Q)

private abbrev original := marked parameters Q row.1.1
private abbrev originalOneLayer := definition514MarkedOneLayerMolecule (original row)
private theorem included : row.2.linkSupport ⊆ (original row).molecule.1.labels.labelSet :=
  fun _ member => (original row).previousLabels_subset (Finset.mem_sdiff.mp member).1

private def attachedMarked : Definition514MarkedExactFAtRoot (layerCaps parameters 1) 1 Q where
  molecule := ⟨(attached (originalOneLayer row) row.2.linkForest (included row) row.1.2.2).molecule,
    ((attached_qualifications (originalOneLayer row) row.2.linkForest (included row)
      row.1.2.2 (layerCaps parameters 1) Q).1).mpr (original row).molecule.2⟩
  previousLabels := (original row).previousLabels
  previousLabels_subset := (original row).previousLabels_subset

private abbrev targetMarked := marked parameters Q (target row).1.1.1

private def markedIso : Definition514MarkedExactFAtRootIso (attachedMarked row) (targetMarked row) where
  moleculeIso := firstSource_iso (normalizedSections parameters) Q (rowSource row)
  previous_mem_map line := (firstSource_selected_iff (normalizedSections parameters) Q (rowSource row) line).symm

private theorem targetRealizes :
    (target row).1.1.2.linkForest.Realizes (targetMarked row).molecule.1 :=
  (target row).1.2

private theorem targetFull : (targetMarked row).molecule.1.data.IsFull :=
  (firstSource_full_iff (normalizedSections parameters) Q (rowSource row)).mpr row.1.2.1

variable (positiveQ : ∀ label ∈ Q, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)

private def rowValue (root : LabelConfiguration d Q) : ℝ :=
  ∫ nonroot, markedPaperStepKernel (original row) (deleted (original row) row.1.2.1)
    (bounds parameters Q positiveQ row.1.1) hd positive tau (fun point => |fA 0 point|)
    (initialGainForestInput row.2 epsilon fA (fun _ => convention)) root nonroot

private theorem row_attached (root : LabelConfiguration d Q) :
    rowValue row positiveQ hd positive tau fA convention root =
      ∫ nonroot, markedPaperStepKernel (attachedMarked row)
        (attachedDeleted (originalOneLayer row) row.2.linkForest (included row) row.1.2.2
          (deleted (original row) row.1.2.1))
        (bounds parameters Q positiveQ row.1.1) hd positive tau (fun point => |fA 0 point|)
        (initialGainForestInput row.2 epsilon fA (fun _ => convention)) root nonroot := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro nonroot
  unfold markedPaperStepKernel
  apply congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d (original row).molecule.1.data epsilon * value)
  exact nativePaperOperator_attached (originalOneLayer row) row.2.linkForest (included row) row.1.2.2
    (deleted (original row) row.1.2.1) (bounds parameters Q positiveQ row.1.1)
    hd positive (layerCaps parameters 1).Lambda (layerCaps parameters 1).Gamma tau
    (definition57ExactPaperOAtomIndexing_of_forest (originalOneLayer row)
      (original row).molecule.2.1.2.2.2.2.2)
    (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule (attachedMarked row))
      (attachedMarked row).molecule.2.1.2.2.2.2.2)
    (definition514MarkedEquation542Input d (original row) (fun point => |fA 0 point|)
      (initialGainForestInput row.2 epsilon fA (fun _ => convention)))
    (assembleMoleculeConfiguration Identity.equivFin
      (definition514RootConfigurationOfLabels d (original row) root, nonroot))

private theorem targetValue_read (root : LabelConfiguration d Q) :
    fullSourcePaperValue (target row) positiveQ hd positive tau fA (fun _ => convention) root =
      ∫ nonroot, markedPaperStepKernel (targetMarked row) (deleted (targetMarked row) (targetFull row))
        (bounds parameters Q positiveQ (target row).1.1.1) hd positive tau (fun point => |fA 0 point|)
        (initialGainForestInput (target row).1.1.2 epsilon fA (fun _ => convention)) root nonroot := by
  unfold fullSourcePaperValue
  dsimp only [firstLayer]
  rw [paperNestedWeight]
  simp only [Nat.cast_zero, zero_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro nonroot
  rfl

private theorem ae_row_eq_target :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      rowValue row positiveQ hd positive tau fA convention root =
        fullSourcePaperValue (target row) positiveQ hd positive tau fA (fun _ => convention) root := by
  have law := ae_markedInitialGainPaperStep_natural (markedIso row) row.2 (target row).1.1.2
    (attached_realizes (originalOneLayer row) row.2.linkForest (included row) row.1.2.2)
    (targetRealizes row)
    (attachedDeleted (originalOneLayer row) row.2.linkForest (included row) row.1.2.2
      (deleted (original row) row.1.2.1))
    (deleted (targetMarked row) (targetFull row))
    (bounds parameters Q positiveQ row.1.1) (bounds parameters Q positiveQ (target row).1.1.1)
    hd positive tau fA (fun point => |fA 0 point|) convention
  filter_upwards [law] with root equal
  exact (row_attached row positiveQ hd positive tau fA convention root).trans
    (equal.trans (targetValue_read row positiveQ hd positive tau fA convention root).symm)

private theorem sum_supported {A : Type*} [Fintype A]
    (qualifies : A → Prop) [DecidablePred qualifies] (value : ∀ a, qualifies a → ℝ) :
    (∑ a, if h : qualifies a then value a h else 0) =
      ∑ a : {a // qualifies a}, value a.1 a.2 := by
  have law := Fintype.sum_subtype_add_sum_subtype qualifies
    (fun a => if h : qualifies a then value a h else 0)
  calc
    _ = (∑ a : {a // qualifies a}, if h : qualifies a.1 then value a.1 h else 0) +
        ∑ a : {a // ¬qualifies a}, if h : qualifies a.1 then value a.1 h else 0 := law.symm
    _ = _ := by
      have present : (∑ a : {a // qualifies a}, if h : qualifies a.1 then value a.1 h else 0) =
          ∑ a : {a // qualifies a}, value a.1 a.2 :=
        Finset.sum_congr rfl (fun a _ => dite_eq_left a.2)
      have absent : (∑ a : {a // ¬qualifies a}, if h : qualifies a.1 then value a.1 h else 0) = 0 :=
        Finset.sum_eq_zero (fun a _ => dite_eq_right a.2)
      rw [present, absent, add_zero]

private theorem finite_sum_comp_le {A B : Type*} [Fintype A] [Fintype B]
    (embedding : A → B) (injective : Function.Injective embedding)
    (value : B → ℝ) (nonnegative : ∀ b, 0 ≤ value b) :
    ∑ a, value (embedding a) ≤ ∑ b, value b := by
  calc
    _ = ∑ b ∈ Finset.univ.image embedding, value b := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal => injective equal)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _ => nonnegative b)

private theorem forestSum_read (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (fA : ApproximateOneParticleDensity d)
    (initial : fA 0 = fun point => (f0 point).toReal)
    (convention : InitialLinkBoundaryConvention) (root : LabelConfiguration d Q) :
    firstGainForestPaperSum parameters Q positiveQ hd tau f0 (fun _ _ _ => convention) root =
      ∑ row : Row parameters Q,
        rowValue row positiveQ hd parameters.epsilon_positive tau fA convention root := by
  let value (choice : StepChoice parameters Q) (supported : Supported parameters Q choice) : ℝ :=
    ∑ forest : Equation571InitialGainForest (marked parameters Q choice).previousLabels,
      rowValue ⟨⟨choice, supported⟩, forest⟩ positiveQ hd parameters.epsilon_positive tau fA convention root
  have read : firstGainForestPaperSum parameters Q positiveQ hd tau f0 (fun _ _ _ => convention) root =
      ∑ choice : StepChoice parameters Q, if supported : Supported parameters Q choice then
        value choice supported else 0 := by
    unfold firstGainForestPaperSum
    apply Finset.sum_congr rfl
    intro choice _
    by_cases supported : Supported parameters Q choice
    · change (if h : Supported parameters Q choice then _ else 0) = _
      rw [dite_eq_left supported, dite_eq_left supported]
      apply Finset.sum_congr rfl
      intro forest _
      unfold rowValue
      let initialDensity : ApproximateOneParticleDensity d :=
        ⟨fun _ point => (f0 point).toReal,
          fun _ => f0.measurable_toFun.ennreal_toReal⟩
      have prior : initialGainForestInput forest parameters.epsilon initialDensity
          (fun _ => convention) =
          initialGainForestInput forest parameters.epsilon fA (fun _ => convention) := by
        funext previous
        unfold initialGainForestInput
        rw [initial]
      simp only [initial]
      exact congrArg (fun previous : LabelConfiguration d (marked parameters Q choice).previousLabels → ℝ =>
        ∫ nonroot, markedPaperStepKernel (marked parameters Q choice) (deleted (marked parameters Q choice) supported.1)
          (bounds parameters Q positiveQ choice) hd parameters.epsilon_positive tau
          (fun point => |(f0 point).toReal|) previous root nonroot) prior
    · change (if h : Supported parameters Q choice then _ else 0) = _
      rw [dite_eq_right supported, dite_eq_right supported]
  exact read.trans ((sum_supported (Supported parameters Q) value).trans
    (Fintype.sum_sigma (fun row : Row parameters Q =>
      rowValue row positiveQ hd parameters.epsilon_positive tau fA convention root)).symm)

/-- The complete actual corrected first forest expansion embeds into the
actual full recursive PAPER source sum with coefficient one. The only fA
identification is its genuine zero-time value; no output or startup bound
is assumed. -/
theorem ae_firstGainForestPaperSum_le_fullSourcePaperSum
    (parameters : Proposition325Parameters) (Q : Finset ℕ)
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (fA : ApproximateOneParticleDensity d)
    (initial : fA 0 = fun point => (f0 point).toReal)
    (convention : InitialLinkBoundaryConvention) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      firstGainForestPaperSum parameters Q positiveQ hd tau f0 (fun _ _ _ => convention) root ≤
        fullSourcePaperSum parameters (firstLayer parameters) hd parameters.epsilon_positive tau fA
          (fun _ _ _ => convention) Q positiveQ root := by
  have each := ae_all_iff.mpr (fun row : Row parameters Q =>
    ae_row_eq_target row positiveQ hd parameters.epsilon_positive tau fA convention)
  filter_upwards [each] with root equal
  rw [forestSum_read parameters Q positiveQ hd tau f0 fA initial convention root]
  calc
    _ = ∑ row : Row parameters Q,
        fullSourcePaperValue (target row) positiveQ hd parameters.epsilon_positive tau fA
          (fun _ => convention) root := Finset.sum_congr rfl (fun row _ => equal row)
    _ ≤ _ := finite_sum_comp_le target (target_injective parameters Q)
      (fun source : FullSource parameters (firstLayer parameters) Q =>
        fullSourcePaperValue source positiveQ hd parameters.epsilon_positive tau fA (fun _ => convention) root)
      (fun source => fullSourcePaperValue_nonnegative source positiveQ hd parameters.epsilon_positive
        tau fA (fun _ => convention) root)

/-- The first actual normalized coherent cumulant satisfies the corrected
full-source PAPER startup bound on the original Q roots below A1. Both the
initial cumulant estimate and its PAPER propagation are proved inputs, not
new hypotheses. -/
theorem exists_pos_ae_actualFirstCoherent_le_fullSourcePaperSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (Q : Finset ℕ) (positiveQ : ∀ label ∈ Q, 1 ≤ label), Q.card ≤ parameters.A 1 →
        ∀ (two : 2 ≤ parameters.Lambda 1) (tau : PositiveLayerWidth)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (fA : ApproximateOneParticleDensity d), (fA 0 = fun point => (f0 point).toReal) →
          ∀ convention : InitialLinkBoundaryConvention,
          ∀ᵐ root : LabelConfiguration d Q ∂volume,
            |(actualNextLayerCoherentCumulant (parameters := layerCaps parameters 1) (ell := 1)
              two hd parameters.epsilon_positive tau (fun point => (f0 point).toReal)
              (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite)).coherent.value Q root| ≤
              fullSourcePaperSum parameters (firstLayer parameters) hd parameters.epsilon_positive tau fA
                (fun _ _ _ => convention) Q positiveQ root := by
  obtain ⟨epsilon0, positive0, firstBound⟩ :=
    exists_pos_ae_actualFirstRawCumulant_le_forestPaperSum_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters dimension sameL small Q positiveQ rootCap two tau f0 finite spatial fA initial convention
  have spec := actualInitialCoherentCumulant_spec hd parameters.epsilon_positive f0 finite
  have representative := actualNextLayerCoherentCumulant_ae_eq_raw (parameters := layerCaps parameters 1)
    (ell := 1) two hd parameters.epsilon_positive tau (fun point => (f0 point).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite)
    (by omega : 1 ≤ 1) f0 finite spec.1 spec.2.1 Q
  have initialBound := firstBound parameters dimension sameL small Q positiveQ rootCap two tau f0 finite spatial
    (fun _ _ _ => convention)
  have sourceBound := ae_firstGainForestPaperSum_le_fullSourcePaperSum parameters Q positiveQ hd tau f0 fA initial convention
  filter_upwards [representative, initialBound, sourceBound] with root read bounded included
  rw [read]
  exact bounded.trans included

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFirstSourcePaper
