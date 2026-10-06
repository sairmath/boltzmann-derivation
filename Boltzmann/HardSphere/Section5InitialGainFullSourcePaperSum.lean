module

public import Boltzmann.HardSphere.Section5InitialGainFullSourcePaperHistory
public import Boltzmann.HardSphere.Section5ActualFullSourcePaperSum
public import Boltzmann.HardSphere.Equation588CandidateTerminalRootCap

/-!
# The corrected actual full-source PAPER sum

Every summand is the corrected finite source's genuine native PAPER history.
Its positivity and L1 follow from the unchanged marked step and the actual
initial gain input. The finite-family AE comparison is the existing public
PAPER backend. Only the initial leaf/source carrier changes.

The successor estimate needs the preceding estimate only below the actual
previous-layer cap, derived from the original source particle bound. The
next raw cumulant and the normalized upper quotient choices are unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourcePaperSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections
open Equation587OriginalRecursiveChoices (layerCaps)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperHistory
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainForestWeight Section5ActualRawCumulantPaperSum
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

abbrev FullSource (parameters : Proposition325Parameters)
    (layer : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  {choice : SourceChoice (normalizedSections parameters) layer.1 H //
    ∀ piece, ((sequence (normalizedSections parameters) choice).pieces piece).1.data.IsFull}

private instance fullSourceFinite (parameters : Proposition325Parameters)
    (layer : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :
    Finite (FullSource parameters layer H) := by
  letI := sourceChoice_finite (normalizedSections parameters) layer.1 H
  infer_instance

private instance fullSourceFintype (parameters : Proposition325Parameters)
    (layer : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :
    Fintype (FullSource parameters layer H) := Fintype.ofFinite _

section LowerSources

variable {parameters : Proposition325Parameters}
  {layer : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : FullSource parameters layer H) (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice.1).Edge → InitialLinkBoundaryConvention)

def fullSourcePaperValue (root : LabelConfiguration d H) : ℝ :=
  paperNestedWeight choice.1 choice.2 positiveH hd positive tau fA boundary layer.1 le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
      (sequence (normalizedSections parameters) choice.1) root)

private theorem nested_nonnegative (n : ℕ) (bounded : n ≤ layer.1) :
    ∀ root, 0 ≤ paperNestedWeight choice.1 choice.2 positiveH hd positive tau fA boundary n bounded root := by
  induction n with
  | zero =>
      intro root
      change 0 ≤ (∏ label, |fA 0 (root label)|) *
        initialGainForestWeight (forest (normalizedSections parameters) choice.1) epsilon boundary root
      apply mul_nonneg
      · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      · unfold initialGainForestWeight
        exact mul_nonneg (pow_nonneg (initialLinkFarFactor_pos positive).le _)
          (Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le))
  | succ n ih =>
      intro root
      unfold paperNestedWeight
      apply integral_nonneg
      intro nonroot
      unfold markedPaperStepKernel
      apply mul_nonneg (associatedIntegralEpsilonFactor_pos positive).le
      apply tsum_nonneg
      intro initial
      apply mul_nonneg
      · change 0 ≤ _ * _
        apply mul_nonneg
        · unfold clusterSupportIndicator
          apply Finset.prod_nonneg
          intro cluster _
          split_ifs <;> norm_num
        · unfold definition57PropositionIndicator
          split_ifs <;> norm_num
      · apply mul_nonneg
        · apply Finset.prod_nonneg
          intro line _
          split_ifs
          · exact zero_le_one
          · exact abs_nonneg _
        · exact ih ((Nat.le_succ n).trans bounded) _

theorem fullSourcePaperValue_nonnegative (root : LabelConfiguration d H) :
    0 ≤ fullSourcePaperValue choice positiveH hd positive tau fA boundary root :=
  nested_nonnegative choice positiveH hd positive tau fA boundary layer.1 le_rfl _

theorem integrable_fullSourcePaperValue
    (small : epsilon ≤ 1)
    (capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1, 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (factorL1 : ∀ n : ℕ, n + 1 ≤ layer.1 → Integrable (fA ((n : ℝ≥0) * tau.1))) :
    Integrable (fullSourcePaperValue choice positiveH hd positive tau fA boundary) := by
  have law := fullSourcePaperHistory_L1_and_ae_nestedIntegral choice.1 choice.2 positiveH
    hd positive tau fA boundary small capPositive f0 finite initialL1 factorL1
  exact law.1.integral_prod_left.congr (law.2.mono (fun _ equal => equal.symm))

end LowerSources

section ActualChoices

variable (parameters : Proposition325Parameters)
  (layer : PositiveCumulantLayerIndex parameters.L)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialGainForest H0),
    forest.Edge → InitialLinkBoundaryConvention)

/-- Coefficient-one sum of the SAME full normalized source histories,
on their original literal terminal labels. -/
def fullSourcePaperSum (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label)
    (root : LabelConfiguration d H) : ℝ :=
  ∑ source : FullSource parameters layer H,
    fullSourcePaperValue source positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1)) root

/-- Each corrected full source is nonnegative, so is their finite sum. -/
theorem fullSourcePaperSum_nonnegative (H : Finset ℕ)
    (positiveH : ∀ label ∈ H, 1 ≤ label) (root : LabelConfiguration d H) :
    0 ≤ fullSourcePaperSum parameters layer hd positive tau fA boundaries H positiveH root :=
  Finset.sum_nonneg (fun source _ => fullSourcePaperValue_nonnegative source positiveH
    hd positive tau fA (boundaries _ (forest (normalizedSections parameters) source.1)) root)

/-- Input L1 supplies L1 of the complete finite corrected source sum. -/
theorem integrable_fullSourcePaperSum (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label)
    (small : epsilon ≤ 1)
    (capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1, 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (factorL1 : ∀ n : ℕ, n + 1 ≤ layer.1 → Integrable (fA ((n : ℝ≥0) * tau.1))) :
    Integrable (fullSourcePaperSum parameters layer hd positive tau fA boundaries H positiveH) := by
  apply integrable_finsetSum
  intro source _
  exact integrable_fullSourcePaperValue source positiveH hd positive tau fA
    (boundaries _ (forest (normalizedSections parameters) source.1))
    small capPositive f0 finite initialL1 factorL1

variable (Q : Finset ℕ) (positiveQ : ∀ label ∈ Q, 1 ≤ label)

private abbrev NextChoice := Choice (normalizedSections parameters (layer.1 + 1) Q)

private instance nextChoiceFinite : Finite (NextChoice parameters layer Q) := choice_finite _
private instance nextChoiceFintype : Fintype (NextChoice parameters layer Q) := Fintype.ofFinite _

private def nextMarked (choice : NextChoice parameters layer Q) :
    Definition514MarkedExactFAtRoot (layerCaps parameters (layer.1 + 1)) (layer.1 + 1) Q where
  molecule := (normalizedSections parameters (layer.1 + 1) Q).choose choice.1
  previousLabels := (choiceLiteralEquiv (normalizedSections parameters (layer.1 + 1) Q) choice).2.1
  previousLabels_subset := (choiceLiteralEquiv (normalizedSections parameters (layer.1 + 1) Q) choice).2.2.1

private def nextDeletion (choice : NextChoice parameters layer Q)
    (full : (nextMarked parameters layer Q choice).molecule.1.data.IsFull) :
    AllODeletedCMolecule (nextMarked parameters layer Q choice).molecule.1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
    (nextMarked parameters layer Q choice).molecule.1.wellFormed full)

include positiveQ in
private theorem nextBounds (choice : NextChoice parameters layer Q)
    (line : (nextMarked parameters layer Q choice).molecule.1.data.incidence.Line) :
    (nextMarked parameters layer Q choice).molecule.1.labels line ∈
      Finset.Icc 1 ((nextMarked parameters layer Q choice).molecule.1.labels.labelSet.sup id) := by
  let M := (nextMarked parameters layer Q choice).molecule.1
  have member : M.labels line ∈ M.labels.labelSet := (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  refine Finset.mem_Icc.mpr ⟨?_, Finset.le_sup (f := id) member⟩
  change M.labels line ∈ (definition514QNormalizedLabeledMolecule
    (⟨Quotient.out choice.1, ∅, Finset.empty_subset _⟩ :
      Definition514MarkedExactFAtRoot (layerCaps parameters (layer.1 + 1)) (layer.1 + 1) Q)).labels.labelSet at member
  rw [definition514QNormalizedLabeledMolecule_labelSet] at member
  rcases Finset.mem_union.mp member with root | nonroot
  · exact positiveQ _ root
  · have lower : Q.sup id + 1 ≤ M.labels line := (Finset.mem_Icc.mp nonroot).1
    exact (Nat.succ_le_succ (Nat.zero_le (Q.sup id))).trans lower

include positiveQ in
private theorem nextPrevious_positive (choice : NextChoice parameters layer Q) :
    ∀ label ∈ (nextMarked parameters layer Q choice).previousLabels, 1 ≤ label := by
  intro label member
  obtain ⟨line, named⟩ := ((nextMarked parameters layer Q choice).molecule.1.labels.mem_labelSet label).mp
    ((nextMarked parameters layer Q choice).previousLabels_subset member)
  rw [← named]
  exact (Finset.mem_Icc.mp (nextBounds parameters layer Q positiveQ choice line)).1

private def expandedChoicePaperRow (choice : NextChoice parameters layer Q)
    (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  if full : (nextMarked parameters layer Q choice).molecule.1.data.IsFull then
    ∑ source : FullSource parameters layer (nextMarked parameters layer Q choice).previousLabels,
      ∫ nonroot : MoleculeNonrootConfiguration d (nextMarked parameters layer Q choice).molecule.1.data,
        markedPaperStepKernel (nextMarked parameters layer Q choice) (nextDeletion parameters layer Q choice full)
          (nextBounds parameters layer Q positiveQ choice) hd positive tau
          (fun point => |fA ((layer.1 : ℝ≥0) * tau.1) point|)
          (fullSourcePaperValue source (nextPrevious_positive parameters layer Q positiveQ choice) hd positive tau fA
            (boundaries _ (forest (normalizedSections parameters) source.1))) root nonroot
  else 0

/-- All next original choices and every full lower original source remain
present. This is the unflattened genuine PAPER source recursion; only a
nonfull next molecule contributes zero. -/
def nextFullSourcePaperChoiceSum (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  ∑ choice : NextChoice parameters layer Q,
    expandedChoicePaperRow parameters layer hd positive tau fA boundaries Q positiveQ choice root

variable (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)

private def previousChoicePaperRow (choice : NextChoice parameters layer Q)
    (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  if full : (nextMarked parameters layer Q choice).molecule.1.data.IsFull then
    ∫ nonroot : MoleculeNonrootConfiguration d (nextMarked parameters layer Q choice).molecule.1.data,
      markedPaperStepKernel (nextMarked parameters layer Q choice) (nextDeletion parameters layer Q choice full)
        (nextBounds parameters layer Q positiveQ choice) hd positive tau
        (fun point => |fA ((layer.1 : ℝ≥0) * tau.1) point|)
        (fun previous => |cumulant.coherent.value (nextMarked parameters layer Q choice).previousLabels previous|)
        root nonroot
  else 0

end ActualChoices

private theorem boundedNextPrevious_card_le
    (parameters : Proposition325Parameters)
    (layer : PositiveCumulantLayerIndex parameters.L) (Q : Finset ℕ)
    (choice : NextChoice parameters layer Q)
    (nextBound : layer.1 + 1 ≤ parameters.L)
    (rootCap : Q.card ≤ parameters.A (layer.1 + 1)) :
    (nextMarked parameters layer Q choice).previousLabels.card ≤ parameters.A layer.1 := by
  let M := nextMarked parameters layer Q choice
  have previous := equation587Parameter_strictParticleCap_le_previous parameters
    (⟨layer.1 + 1, Finset.mem_Icc.mpr ⟨by omega, nextBound⟩⟩ :
      PositiveCumulantLayerIndex parameters.L)
  simp only [Nat.add_sub_cancel] at previous
  calc
    M.previousLabels.card ≤ M.molecule.1.labels.labelSet.card :=
      Finset.card_le_card M.previousLabels_subset
    _ = M.molecule.1.data.incidence.particleLineNumber := M.molecule.1.labels.card_labelSet
    _ ≤ Q.card * (parameters.Lambda (layer.1 + 1) - 1) * parameters.Lambda (layer.1 + 1) :=
      definition57ExactFAtRoot_particleLineNumber_le M.molecule
    _ ≤ parameters.A (layer.1 + 1) * (parameters.Lambda (layer.1 + 1) - 1) *
        parameters.Lambda (layer.1 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rootCap)
    _ ≤ parameters.A layer.1 := previous

variable (parameters : Proposition325Parameters)
  (layer : PositiveCumulantLayerIndex parameters.L)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialGainForest H0),
    forest.Edge → InitialLinkBoundaryConvention)
  (Q : Finset ℕ) (positiveQ : ∀ label ∈ Q, 1 ≤ label)
  (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
  (small : epsilon ≤ 1)
  (capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1, 1 ≤ parameters.Lambda piece.1)
  (two : 2 ≤ parameters.Lambda (layer.1 + 1))
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (factorL1 : ∀ n : ℕ, n + 1 ≤ layer.1 + 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (previousL1 : ∀ H : Finset ℕ, Integrable (cumulant.coherent.value H))
  (nextBound : layer.1 + 1 ≤ parameters.L)
  (rootCap : Q.card ≤ parameters.A (layer.1 + 1))
  (lowerBound : ∀ (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label),
    H.card ≤ parameters.A layer.1 →
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.coherent.value H root| ≤
        fullSourcePaperSum parameters layer hd positive tau fA boundaries H positiveH root)

include small capPositive two f0 finite initialL1 factorL1 nextBound rootCap lowerBound in
private theorem ae_choice_expand_of_bounded_prior (choice : NextChoice parameters layer Q) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      previousChoicePaperRow parameters layer hd positive tau fA Q positiveQ cumulant choice root ≤
        expandedChoicePaperRow parameters layer hd positive tau fA boundaries Q positiveQ choice root := by
  by_cases full : (nextMarked parameters layer Q choice).molecule.1.data.IsFull
  · let M := nextMarked parameters layer Q choice
    let family := fun source : FullSource parameters layer M.previousLabels =>
      fullSourcePaperValue source (nextPrevious_positive parameters layer Q positiveQ choice) hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) source.1))
    have eachL1 (source : FullSource parameters layer M.previousLabels) : Integrable (family source) :=
      integrable_fullSourcePaperValue source (nextPrevious_positive parameters layer Q positiveQ choice)
        hd positive tau fA (boundaries _ (forest (normalizedSections parameters) source.1))
        small capPositive f0 finite initialL1
        (fun n bounded => factorL1 n (bounded.trans (Nat.le_succ layer.1)))
    have law := Section5ActualFullSourcePaperSum.ae_markedPaperStep_le_finite_sum M (nextDeletion parameters layer Q choice full)
      (nextBounds parameters layer Q positiveQ choice) hd positive tau
      (fun point => |fA ((layer.1 : ℝ≥0) * tau.1) point|) (fun _ => abs_nonneg _)
      (by exact (by omega : 1 ≤ parameters.Lambda (layer.1 + 1))) f0 finite
      (factorL1 layer.1 le_rfl).abs
      (fun previous => |cumulant.coherent.value M.previousLabels previous|) (fun _ => abs_nonneg _)
      family eachL1
      (fun source root => fullSourcePaperValue_nonnegative source
        (nextPrevious_positive parameters layer Q positiveQ choice) hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) source.1)) root)
      (lowerBound M.previousLabels (nextPrevious_positive parameters layer Q positiveQ choice)
        (boundedNextPrevious_card_le parameters layer Q choice nextBound rootCap))
    simpa only [previousChoicePaperRow, expandedChoicePaperRow, dite_eq_left full] using law
  · exact Filter.Eventually.of_forall (fun _ => by
      simp only [previousChoicePaperRow, expandedChoicePaperRow, dite_eq_right full, le_refl])

include small capPositive two f0 finite initialL1 factorL1 previousL1 nextBound rootCap lowerBound in
/-- The same actual next raw cumulant and full PAPER choice sum, requiring
the previous estimate only on label sets inside the previous original cap.
The marked-label cap follows from the actual source particle bound and the
same Proposition-3.25 parameters. -/
theorem ae_abs_actualNextLayerRawCumulant_le_fullSourcePaperChoiceSum_of_bounded_prior :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      |actualNextLayerRawCumulant (layerCaps parameters (layer.1 + 1)) (layer.1 + 1) two
        hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant Q root| ≤
        nextFullSourcePaperChoiceSum parameters layer hd positive tau fA boundaries Q positiveQ root := by
  have original := ae_abs_actualNextLayerRawCumulant_le_normalizedChoicePaperSum parameters (layer.1 + 1)
    Q positiveQ two hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant f0 finite
    (factorL1 layer.1 le_rfl) previousL1
  have expanded := ae_all_iff.mpr (fun choice : NextChoice parameters layer Q =>
    ae_choice_expand_of_bounded_prior parameters layer hd positive tau fA boundaries Q positiveQ cumulant
      small capPositive two f0 finite initialL1 factorL1 nextBound rootCap lowerBound choice)
  filter_upwards [original, expanded] with root bounded each
  apply bounded.trans
  change (∑ choice : NextChoice parameters layer Q,
    previousChoicePaperRow parameters layer hd positive tau fA Q positiveQ cumulant choice root) ≤ _
  exact Finset.sum_le_sum (fun choice _ => each choice)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourcePaperSum
