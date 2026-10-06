module

public import Boltzmann.HardSphere.Section5ActualFullSourcePaperSum
public import Boltzmann.HardSphere.Section5FullSourcePaperRecursion
public import Boltzmann.HardSphere.Section5ActualNextCoherentCumulant

/-!
# Flatten the actual next PAPER row on the original source carrier

This is the head/tail decomposition of the existing recursive SourceChoice,
restricted to its original full pieces. The previously proved last-step
reader identifies each actual PAPER integral. The unrelated gluing-to-target
bijection and all analytic integral arguments are reused elsewhere.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperRecurrence
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Section5FullSourcePaperHistory
open Section5ActualFullSourcePaperSum Section5FullSourcePaperRecursion
open scoped NNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  (layer : PositiveCumulantLayerIndex parameters.L)
  (nextBound : layer.1 + 1 ≤ parameters.L) (Q : Finset ℕ)

private def nextLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨layer.1 + 1, Finset.mem_Icc.mpr ⟨by omega, nextBound⟩⟩

private abbrev Upper := Choice (normalizedSections parameters (layer.1 + 1) Q)
private abbrev Full (atLayer : PositiveCumulantLayerIndex parameters.L) (roots : Finset ℕ) :=
  {source : SourceChoice (normalizedSections parameters) atLayer.1 roots //
    ∀ piece, ((sequence (normalizedSections parameters) source).pieces piece).1.data.IsFull}
private abbrev FullUpper := {upper : Upper layer Q //
  (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data.IsFull}
private abbrev Rows := Σ upper : FullUpper layer Q,
  Full layer (normalizedSourceChoiceMarked (layer := layer) upper.1).previousLabels

private instance upperFinite : Finite (Upper layer Q) := choice_finite _
private instance upperFintype : Fintype (Upper layer Q) := Fintype.ofFinite _
private instance fullFinite (atLayer : PositiveCumulantLayerIndex parameters.L) (roots : Finset ℕ) :
    Finite (Full atLayer roots) := by
  letI := sourceChoice_finite (normalizedSections parameters) atLayer.1 roots
  infer_instance
private instance fullFintype (atLayer : PositiveCumulantLayerIndex parameters.L) (roots : Finset ℕ) :
    Fintype (Full atLayer roots) := Fintype.ofFinite _

private def head (source : Full (nextLayer layer nextBound) Q) : Upper layer Q := source.1.1.1

private theorem realizes_tail {n : ℕ} (positive : 1 ≤ n)
    (tree : Tree (normalizedSections parameters) (n + 1) Q)
    (realizes : RealizesFirst (normalizedSections parameters) tree) :
    RealizesFirst (normalizedSections parameters) tree.2 := by
  cases n with
  | zero => omega
  | succ n => exact realizes

private def tail (source : Full (nextLayer layer nextBound) Q) :
    SourceChoice (normalizedSections parameters) layer.1
      (normalizedSourceChoiceMarked (layer := layer) (head layer nextBound Q source)).previousLabels :=
  ⟨source.1.1.2, realizes_tail Q (Finset.mem_Icc.mp layer.2).1 source.1.1 source.1.2⟩

private theorem head_full (source : Full (nextLayer layer nextBound) Q) :
    (normalizedSourceChoiceMarked (layer := layer) (head layer nextBound Q source)).molecule.1.data.IsFull := by
  rcases source with ⟨⟨⟨upper, lower⟩, realizes⟩, full⟩
  have selected := full ⟨layer.1 + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  change (pieceAt (normalizedSections parameters)
    (show Tree (normalizedSections parameters) (layer.1 + 1) Q from ⟨upper, lower⟩)
    ⟨layer.1 + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩).data.IsFull at selected
  change ((normalizedSections parameters (layer.1 + 1) Q).choose upper.1).1.data.IsFull
  simpa only [pieceAt, dif_neg (by omega : ¬layer.1 + 1 ≤ layer.1)] using selected

private theorem tail_full (source : Full (nextLayer layer nextBound) Q) :
    ∀ piece, ((sequence (normalizedSections parameters) (tail layer nextBound Q source)).pieces piece).1.data.IsFull := by
  rcases source with ⟨⟨⟨upper, lower⟩, realizes⟩, full⟩
  intro piece
  have bounded := (Finset.mem_Icc.mp piece.2).2
  have selected := full ⟨piece.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp piece.2).1, bounded.trans (Nat.le_succ _)⟩⟩
  change (pieceAt (normalizedSections parameters)
    (show Tree (normalizedSections parameters) (layer.1 + 1) Q from ⟨upper, lower⟩)
    ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, bounded.trans (Nat.le_succ _)⟩⟩).data.IsFull at selected
  change (pieceAt (normalizedSections parameters) lower piece).data.IsFull
  simpa only [pieceAt, dif_pos bounded] using selected

private def joinEquiv : Rows layer Q ≃ Full (nextLayer layer nextBound) Q where
  toFun row := ⟨joinNormalizedSourceChoice (layer := layer) row.1.1 row.2.1,
    joinNormalizedSourceChoice_full (layer := layer) row.1.1 row.2.1 nextBound row.1.2 row.2.2⟩
  invFun source := ⟨⟨head layer nextBound Q source, head_full layer nextBound Q source⟩,
    ⟨tail layer nextBound Q source, tail_full layer nextBound Q source⟩⟩
  left_inv row := by cases row; rfl
  right_inv source := by apply Subtype.ext; apply Subtype.ext; rfl

private theorem sum_full_rows {A : Type*} [Fintype A]
    (qualifies : A → Prop) [DecidablePred qualifies] (value : ∀ a, qualifies a → ℝ) :
    (∑ a, if h : qualifies a then value a h else 0) = ∑ a : {a // qualifies a}, value a.1 a.2 := by
  have law := Fintype.sum_subtype_add_sum_subtype qualifies
    (fun a => if h : qualifies a then value a h else 0)
  calc
    _ = (∑ a : {a // qualifies a}, if h : qualifies a.1 then value a.1 h else 0) +
        ∑ a : {a // ¬qualifies a}, if h : qualifies a.1 then value a.1 h else 0 := law.symm
    _ = _ := by
      have present : (∑ a : {a // qualifies a}, if h : qualifies a.1 then value a.1 h else 0) =
          ∑ a : {a // qualifies a}, value a.1 a.2 :=
        Finset.sum_congr rfl (fun a _ => dif_pos a.2)
      have absent : (∑ a : {a // ¬qualifies a}, if h : qualifies a.1 then value a.1 h else 0) = 0 :=
        Finset.sum_eq_zero (fun a _ => dif_neg a.2)
      rw [present, absent, add_zero]

variable (positiveQ : ∀ label ∈ Q, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialForestSummand H0),
    forest.Edge → InitialLinkBoundaryConvention)

include positiveQ in
private theorem upperBounds (upper : Upper layer Q)
    (line : (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data.incidence.Line) :
    (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.labels line ∈
      Finset.Icc 1 ((normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.labels.labelSet.sup id) := by
  let M := (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1
  have member : M.labels line ∈ M.labels.labelSet := (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  refine Finset.mem_Icc.mpr ⟨?_, Finset.le_sup (f := id) member⟩
  change M.labels line ∈ (definition514QNormalizedLabeledMolecule
    (⟨Quotient.out upper.1, ∅, Finset.empty_subset _⟩ :
      Definition514MarkedExactFAtRoot (layerCaps parameters (layer.1 + 1)) (layer.1 + 1) Q)).labels.labelSet at member
  rw [definition514QNormalizedLabeledMolecule_labelSet] at member
  rcases Finset.mem_union.mp member with root | nonroot
  · exact positiveQ _ root
  · have lower : Q.sup id + 1 ≤ M.labels line := (Finset.mem_Icc.mp nonroot).1
    exact (Nat.succ_le_succ (Nat.zero_le (Q.sup id))).trans lower

include positiveQ in
private theorem previous_positive (upper : Upper layer Q) :
    ∀ label ∈ (normalizedSourceChoiceMarked (layer := layer) upper).previousLabels, 1 ≤ label := by
  intro label member
  let marked := normalizedSourceChoiceMarked (layer := layer) upper
  obtain ⟨line, named⟩ := (marked.molecule.1.labels.mem_labelSet label).mp (marked.previousLabels_subset member)
  rw [← named]
  exact (Finset.mem_Icc.mp (upperBounds layer Q positiveQ upper line)).1

private def rowValue (upper : FullUpper layer Q)
    (lower : Full layer (normalizedSourceChoiceMarked (layer := layer) upper.1).previousLabels)
    (root : LabelConfiguration d Q) : ℝ :=
  ∫ nonroot : MoleculeNonrootConfiguration d (normalizedSourceChoiceMarked (layer := layer) upper.1).molecule.1.data,
    markedPaperStepKernel (normalizedSourceChoiceMarked (layer := layer) upper.1)
      (Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
        (normalizedSourceChoiceMarked (layer := layer) upper.1).molecule.1.wellFormed upper.2))
      (upperBounds layer Q positiveQ upper.1) hd positive tau
      (fun point => |fA ((layer.1 : ℝ≥0) * tau.1) point|)
      (fullSourcePaperValue lower (previous_positive layer Q positiveQ upper.1) hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) lower.1))) root nonroot

private theorem row_read (row : Rows layer Q) (root : LabelConfiguration d Q) :
    rowValue layer Q positiveQ hd positive tau fA boundaries row.1 row.2 root =
      fullSourcePaperValue (joinEquiv layer nextBound Q row) positiveQ hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) (joinEquiv layer nextBound Q row).1)) root := by
  exact (joinedSource_paperNestedWeight_succ (layer := layer) row.1.1 row.2.1 nextBound row.1.2 row.2.2
    positiveQ (previous_positive layer Q positiveQ row.1.1) hd positive tau fA boundaries
    (upperBounds layer Q positiveQ row.1.1) root).symm

/-- The complete next Choice/lower-source PAPER sum is exactly the
original full SourceChoice PAPER sum at the next layer. Each original
source has coefficient one; nonfull upper choices contribute zero. -/
theorem nextFullSourcePaperChoiceSum_eq_fullSourcePaperSum (root : LabelConfiguration d Q) :
    nextFullSourcePaperChoiceSum parameters layer hd positive tau fA boundaries Q positiveQ root =
      fullSourcePaperSum parameters (nextLayer layer nextBound) hd positive tau fA boundaries Q positiveQ root := by
  calc
    _ = ∑ upper : FullUpper layer Q, ∑ lower : Full layer
          (normalizedSourceChoiceMarked (layer := layer) upper.1).previousLabels,
        rowValue layer Q positiveQ hd positive tau fA boundaries upper lower root := by
      change (∑ upper : Upper layer Q,
        if h : (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data.IsFull then
          ∑ lower : Full layer (normalizedSourceChoiceMarked (layer := layer) upper).previousLabels,
            rowValue layer Q positiveQ hd positive tau fA boundaries ⟨upper, h⟩ lower root
        else 0) = _
      exact sum_full_rows _ _
    _ = ∑ row : Rows layer Q,
        rowValue layer Q positiveQ hd positive tau fA boundaries row.1 row.2 root := by
      rw [Fintype.sum_sigma]
    _ = ∑ source : Full (nextLayer layer nextBound) Q,
        fullSourcePaperValue source positiveQ hd positive tau fA
          (boundaries _ (forest (normalizedSections parameters) source.1)) root :=
      Fintype.sum_equiv (joinEquiv layer nextBound Q) _ _ (fun row =>
        row_read layer nextBound Q positiveQ hd positive tau fA boundaries row root)
    _ = _ := rfl

variable (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
  (small : epsilon ≤ 1)
  (capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1, 1 ≤ parameters.Lambda piece.1)
  (two : 2 ≤ parameters.Lambda (layer.1 + 1))
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (factorL1 : ∀ n : ℕ, n + 1 ≤ layer.1 + 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (previousL1 : ∀ H : Finset ℕ, Integrable (cumulant.coherent.value H))
  (lowerBound : ∀ (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label),
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.coherent.value H root| ≤
        fullSourcePaperSum parameters layer hd positive tau fA boundaries H positiveH root)

include small capPositive two f0 finite initialL1 factorL1 previousL1 lowerBound in
/-- The actual normalized next cumulant obeys the complete original PAPER
source estimate. Only the previous layer's PAPER estimate is assumed;
the next raw bound, its coherent representative, and the source recursion
are the existing proved actual consumers. -/
theorem ae_abs_actualNextLayerCoherentCumulant_le_fullSourcePaperSum :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      |(actualNextLayerCoherentCumulant (parameters := layerCaps parameters (layer.1 + 1))
        (ell := layer.1 + 1) two hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant).coherent.value Q root| ≤
        fullSourcePaperSum parameters (nextLayer layer nextBound) hd positive tau fA boundaries Q positiveQ root := by
  have raw := ae_abs_actualNextLayerRawCumulant_le_fullSourcePaperChoiceSum parameters layer
    hd positive tau fA boundaries Q positiveQ cumulant small capPositive two f0 finite initialL1
    factorL1 previousL1 lowerBound
  have representative := actualNextLayerCoherentCumulant_ae_eq_raw
    (parameters := layerCaps parameters (layer.1 + 1)) (ell := layer.1 + 1)
    two hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant
    (by omega) f0 finite (factorL1 layer.1 le_rfl) previousL1 Q
  filter_upwards [raw, representative] with root bounded equal
  rw [equal]
  exact bounded.trans_eq
    (nextFullSourcePaperChoiceSum_eq_fullSourcePaperSum layer nextBound Q positiveQ hd positive tau fA boundaries root)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperRecurrence

/-! Bounded-prior readback for the unchanged actual coherent cumulant. -/
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperRecurrence

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices
open Section5ActualFullSourcePaperSum
open scoped NNReal BigOperators

noncomputable section

variable {parameters : Proposition325Parameters}
  (layer : PositiveCumulantLayerIndex parameters.L)
  (nextBound : layer.1 + 1 ≤ parameters.L)
  (Q : Finset ℕ) (positiveQ : ∀ label ∈ Q, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialForestSummand H0),
    forest.Edge → InitialLinkBoundaryConvention)
  (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
  (small : epsilon ≤ 1)
  (capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1, 1 ≤ parameters.Lambda piece.1)
  (two : 2 ≤ parameters.Lambda (layer.1 + 1))
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (factorL1 : ∀ n : ℕ, n + 1 ≤ layer.1 + 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (previousL1 : ∀ H : Finset ℕ, Integrable (cumulant.coherent.value H))
  (dimension : parameters.DimensionCompatible d)
  (rootCap : Q.card ≤ parameters.A (layer.1 + 1))
  (lowerBound : ∀ (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label),
    H.card ≤ parameters.A layer.1 →
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.coherent.value H root| ≤
        fullSourcePaperSum parameters layer hd positive tau fA boundaries H positiveH root)

include small capPositive two f0 finite initialL1 factorL1 previousL1 dimension rootCap lowerBound in
/-- The original next coherent cumulant obeys the original full source sum
using only the previous estimate below its actual cutoff. The existing raw
AE readback and coefficient-one head/tail reindexing are unchanged. -/
theorem ae_abs_actualNextLayerCoherentCumulant_le_fullSourcePaperSum_of_bounded_prior :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      |(actualNextLayerCoherentCumulant (parameters := layerCaps parameters (layer.1 + 1))
        (ell := layer.1 + 1) two hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant).coherent.value Q root| ≤
        fullSourcePaperSum parameters (nextLayer layer nextBound) hd positive tau fA boundaries Q positiveQ root := by
  have raw := ae_abs_actualNextLayerRawCumulant_le_fullSourcePaperChoiceSum_of_bounded_prior parameters layer
    hd positive tau fA boundaries Q positiveQ cumulant small capPositive two f0 finite initialL1
    factorL1 previousL1 dimension nextBound rootCap lowerBound
  have representative := actualNextLayerCoherentCumulant_ae_eq_raw
    (parameters := layerCaps parameters (layer.1 + 1)) (ell := layer.1 + 1)
    two hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant
    (by omega) f0 finite (factorL1 layer.1 le_rfl) previousL1 Q
  filter_upwards [raw, representative] with root bounded equal
  rw [equal]
  exact bounded.trans_eq
    (nextFullSourcePaperChoiceSum_eq_fullSourcePaperSum layer nextBound Q positiveQ hd positive tau fA boundaries root)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperRecurrence
