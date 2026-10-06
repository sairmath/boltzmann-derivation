module

public import Boltzmann.HardSphere.Section5ActualRawCumulantPaperSum
public import Boltzmann.HardSphere.Section5ActualRegularFiberCollapse

/-!
# The complete lower PAPER source sum enters the next actual class row

The lower summands are the original full normalized SourceChoices, with
their genuine ordered PAPER histories. Their L1 is derived from the initial
and birth inputs. The lower induction estimate is transported with the
existing marked-prior AE theorem, and finite actual fibers distribute the
whole source sum through the next original PAPER operator. Nonfull next
choices retain weight zero. No geometric integral is used as a real prior.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Section5FullSourcePaperHistory
open Section5ActualRawCumulantPaperSum Section5GeometricCSourceWeight
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators

noncomputable section

private abbrev FullSource (parameters : Proposition325Parameters)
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

private def sourcePaperValue (root : LabelConfiguration d H) : ℝ :=
  paperNestedWeight choice.1 choice.2 positiveH hd positive tau fA boundary layer.1 le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
      (sequence (normalizedSections parameters) choice.1) root)

private theorem nested_nonnegative (n : ℕ) (bounded : n ≤ layer.1) :
    ∀ root, 0 ≤ paperNestedWeight choice.1 choice.2 positiveH hd positive tau fA boundary n bounded root := by
  induction n with
  | zero =>
      intro root
      apply mul_nonneg
      · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      · exact Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le)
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

private theorem sourcePaperValue_nonnegative (root : LabelConfiguration d H) :
    0 ≤ sourcePaperValue choice positiveH hd positive tau fA boundary root :=
  nested_nonnegative choice positiveH hd positive tau fA boundary layer.1 le_rfl _

private theorem sourcePaperValue_integrable
    (small : epsilon ≤ 1)
    (capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1, 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (factorL1 : ∀ n : ℕ, n + 1 ≤ layer.1 → Integrable (fA ((n : ℝ≥0) * tau.1))) :
    Integrable (sourcePaperValue choice positiveH hd positive tau fA boundary) := by
  have law := fullSourcePaperHistory_L1_and_ae_nestedIntegral choice.1 choice.2 positiveH
    hd positive tau fA boundary small capPositive f0 finite initialL1 factorL1
  exact law.1.integral_prod_left.congr (law.2.mono (fun _ equal => equal.symm))

end LowerSources

section FiniteStep

variable {d N ell : ℕ} {caps : Definition57Parameters} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot caps ell Q)
  (deleted : AllODeletedCMolecule marked.molecule.1.data)
  (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (factor : PhasePoint d → ℝ) (factorNonnegative : ∀ point, 0 ≤ factor point)

include factorNonnegative in
private theorem step_nonnegative
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    (priorNonnegative : ∀ root, 0 ≤ prior root)
    (root : Definition514RootLabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) :
    0 ≤ markedPaperStepKernel marked deleted bounds hd positive tau factor prior root nonroot := by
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
      · exact factorNonnegative _
    · exact priorNonnegative _

include factorNonnegative in
private theorem step_mono
    (first second : Definition514MarkedLabelConfiguration d marked → ℝ)
    (bounded : ∀ root, first root ≤ second root)
    (root : Definition514RootLabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) :
    markedPaperStepKernel marked deleted bounds hd positive tau factor first root nonroot ≤
      markedPaperStepKernel marked deleted bounds hd positive tau factor second root nonroot := by
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let output := assembleMoleculeConfiguration Identity.equivFin
    (definition514RootConfigurationOfLabels d marked root, nonroot)
  letI : Fintype {initial // flow initial = output} :=
    (finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 output).fintype
  unfold markedPaperStepKernel
  apply mul_le_mul_of_nonneg_left _ (associatedIntegralEpsilonFactor_pos positive).le
  change (∑' initial : {initial // flow initial = output}, _) ≤ ∑' initial : {initial // flow initial = output}, _
  simp only [tsum_fintype]
  apply Finset.sum_le_sum
  intro initial _
  apply mul_le_mul_of_nonneg_left
  · apply mul_le_mul_of_nonneg_left (bounded _)
    apply Finset.prod_nonneg
    intro line _
    split_ifs
    · exact zero_le_one
    · exact factorNonnegative _
  · change 0 ≤ _ * _
    apply mul_nonneg
    · unfold clusterSupportIndicator
      apply Finset.prod_nonneg
      intro cluster _
      split_ifs <;> norm_num
    · unfold definition57PropositionIndicator
      split_ifs <;> norm_num

private theorem step_sum {I : Type*} [Fintype I]
    (family : I → Definition514MarkedLabelConfiguration d marked → ℝ)
    (root : Definition514RootLabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) :
    markedPaperStepKernel marked deleted bounds hd positive tau factor (fun previous => ∑ i, family i previous) root nonroot =
      ∑ i, markedPaperStepKernel marked deleted bounds hd positive tau factor (family i) root nonroot := by
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let weight := canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds
    hd positive caps.Lambda caps.Gamma tau
    (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
      marked.molecule.2.1.2.2.2.2.2)
  have law := phaseFiberSumReal_finite_weighted_sum flow
    (finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1)
    weight (fun i => definition514MarkedEquation542Input d marked factor (family i))
    (assembleMoleculeConfiguration Identity.equivFin
      (definition514RootConfigurationOfLabels d marked root, nonroot))
  simp only [tsum_fintype, definition514MarkedEquation542Input, ← Finset.mul_sum] at law
  simpa only [markedPaperStepKernel, definition514MarkedEquation542Input, Finset.mul_sum] using
    congrArg (fun value => associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon * value) law.symm

include factorNonnegative in
private theorem ae_step_le_sum {I : Type*} [Fintype I]
    (capPositive : 1 ≤ caps.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable factor)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    (priorNonnegative : ∀ previous, 0 ≤ prior previous)
    (family : I → Definition514MarkedLabelConfiguration d marked → ℝ)
    (eachL1 : ∀ i, Integrable (family i))
    (eachNonnegative : ∀ i previous, 0 ≤ family i previous)
    (bounded : ∀ᵐ previous ∂volume, prior previous ≤ ∑ i, family i previous) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      (∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor prior root nonroot) ≤
        ∑ i, ∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor (family i) root nonroot := by
  haveI : SigmaFinite (volume : Measure (Definition514RootLabelConfiguration d Q)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  let total := fun previous => ∑ i, family i previous
  let clipped := fun previous => min (prior previous) (total previous)
  have same : prior =ᵐ[volume] clipped := bounded.mono (fun _ bound => (min_eq_left bound).symm)
  have congruent := ae_markedPaperStep_prior_congr marked deleted bounds hd positive tau prior clipped same
  have sections := ae_all_iff.mpr (fun i =>
    (integrable_markedPaperStepKernel marked deleted bounds hd positive tau capPositive f0 finite
      factor factorL1 (family i) (eachL1 i)).prod_right_ae)
  filter_upwards [congruent, sections] with root equal integrable
  rw [equal factor]
  have sumL1 := integrable_finsetSum Finset.univ (fun i _ => integrable i)
  have compare : (∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor clipped root nonroot) ≤
      ∫ nonroot, ∑ i, markedPaperStepKernel marked deleted bounds hd positive tau factor (family i) root nonroot := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun nonroot => step_nonnegative marked deleted bounds hd positive tau
        factor factorNonnegative clipped (fun previous => le_min (priorNonnegative previous)
          (Finset.sum_nonneg (fun i _ => eachNonnegative i previous))) root nonroot)
    · exact sumL1
    · exact Filter.Eventually.of_forall (fun nonroot =>
        (step_mono marked deleted bounds hd positive tau factor factorNonnegative clipped total
          (fun previous => min_le_right _ _) root nonroot).trans_eq
          (step_sum marked deleted bounds hd positive tau factor family root nonroot))
  exact compare.trans_eq (integral_finsetSum Finset.univ (fun i _ => integrable i))

end FiniteStep

section ActualChoices

variable (parameters : Proposition325Parameters)
  (layer : PositiveCumulantLayerIndex parameters.L)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialForestSummand H0),
    forest.Edge → InitialLinkBoundaryConvention)

/-- Coefficient-one sum of the SAME full normalized source histories,
on their original literal terminal labels. -/
def fullSourcePaperSum (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label)
    (root : LabelConfiguration d H) : ℝ :=
  ∑ source : FullSource parameters layer H,
    sourcePaperValue source positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1)) root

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
          (sourcePaperValue source (nextPrevious_positive parameters layer Q positiveQ choice) hd positive tau fA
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

variable (small : epsilon ≤ 1)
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

include small capPositive two f0 finite initialL1 factorL1 lowerBound in
private theorem ae_choice_expand (choice : NextChoice parameters layer Q) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      previousChoicePaperRow parameters layer hd positive tau fA Q positiveQ cumulant choice root ≤
        expandedChoicePaperRow parameters layer hd positive tau fA boundaries Q positiveQ choice root := by
  by_cases full : (nextMarked parameters layer Q choice).molecule.1.data.IsFull
  · let M := nextMarked parameters layer Q choice
    let family := fun source : FullSource parameters layer M.previousLabels =>
      sourcePaperValue source (nextPrevious_positive parameters layer Q positiveQ choice) hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) source.1))
    have eachL1 (source : FullSource parameters layer M.previousLabels) : Integrable (family source) :=
      sourcePaperValue_integrable source (nextPrevious_positive parameters layer Q positiveQ choice)
        hd positive tau fA (boundaries _ (forest (normalizedSections parameters) source.1))
        small capPositive f0 finite initialL1
        (fun n bounded => factorL1 n (bounded.trans (Nat.le_succ layer.1)))
    have law := ae_step_le_sum M (nextDeletion parameters layer Q choice full)
      (nextBounds parameters layer Q positiveQ choice) hd positive tau
      (fun point => |fA ((layer.1 : ℝ≥0) * tau.1) point|) (fun _ => abs_nonneg _)
      (by exact (by omega : 1 ≤ parameters.Lambda (layer.1 + 1))) f0 finite
      (factorL1 layer.1 le_rfl).abs
      (fun previous => |cumulant.coherent.value M.previousLabels previous|) (fun _ => abs_nonneg _)
      family eachL1
      (fun source root => sourcePaperValue_nonnegative source
        (nextPrevious_positive parameters layer Q positiveQ choice) hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) source.1)) root)
      (lowerBound M.previousLabels (nextPrevious_positive parameters layer Q positiveQ choice))
    simpa only [previousChoicePaperRow, expandedChoicePaperRow, dite_eq_left full] using law
  · exact Filter.Eventually.of_forall (fun _ => by
      simp only [previousChoicePaperRow, expandedChoicePaperRow, dite_eq_right full, le_refl])

include small capPositive two f0 finite initialL1 factorL1 previousL1 lowerBound in
/-- The actual next raw cumulant enters the COMPLETE lower PAPER source
sum with coefficient one. The only induction premise concerns the previous
layer. Every source's required L1 is produced from its initial/birth inputs,
and the original native weighted operator transports the AE prior estimate. -/
theorem ae_abs_actualNextLayerRawCumulant_le_fullSourcePaperChoiceSum :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      |actualNextLayerRawCumulant (layerCaps parameters (layer.1 + 1)) (layer.1 + 1) two
        hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant Q root| ≤
        nextFullSourcePaperChoiceSum parameters layer hd positive tau fA boundaries Q positiveQ root := by
  have original := ae_abs_actualNextLayerRawCumulant_le_normalizedChoicePaperSum parameters (layer.1 + 1)
    Q positiveQ two hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant f0 finite
    (factorL1 layer.1 le_rfl) previousL1
  have expanded := ae_all_iff.mpr (fun choice : NextChoice parameters layer Q =>
    ae_choice_expand parameters layer hd positive tau fA boundaries Q positiveQ cumulant
      small capPositive two f0 finite initialL1 factorL1 lowerBound choice)
  filter_upwards [original, expanded] with root bounded each
  apply bounded.trans
  change (∑ choice : NextChoice parameters layer Q,
    previousChoicePaperRow parameters layer hd positive tau fA Q positiveQ cumulant choice root) ≤ _
  exact Finset.sum_le_sum (fun choice _ => each choice)

end ActualChoices

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperSum

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperSum
open MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section5FullSourcePaperHistory
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {layer : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : {choice : SourceChoice (normalizedSections parameters) layer.1 H //
    ∀ piece, ((sequence (normalizedSections parameters) choice).pieces piece).1.data.IsFull})
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice.1).Edge → InitialLinkBoundaryConvention)

/-- The original full-source PAPER prior on its literal terminal carrier,
shared with the actual exceptional endpoint's complete lower-source sum. -/
def fullSourcePaperValue : LabelConfiguration d H → ℝ :=
  sourcePaperValue choice positiveH hd positive tau fA boundary

theorem fullSourcePaperValue_nonnegative (root : LabelConfiguration d H) :
    0 ≤ fullSourcePaperValue choice positiveH hd positive tau fA boundary root :=
  sourcePaperValue_nonnegative choice positiveH hd positive tau fA boundary root

/-- Original initial and birth L1 supply this PAPER prior's L1 through
the existing genuine joint-history theorem. -/
theorem integrable_fullSourcePaperValue
    (small : epsilon ≤ 1)
    (capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1, 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (factorL1 : ∀ n : ℕ, n + 1 ≤ layer.1 → Integrable (fA ((n : ℝ≥0) * tau.1))) :
    Integrable (fullSourcePaperValue choice positiveH hd positive tau fA boundary) :=
  sourcePaperValue_integrable choice positiveH hd positive tau fA boundary
    small capPositive f0 finite initialL1 factorL1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperSum

/-! The actual next choice only reads previous label sets inside the
preceding Proposition-3.25 cutoff. -/
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Section5FullSourcePaperHistory
open Section5ActualRawCumulantPaperSum
open scoped NNReal BigOperators

noncomputable section

private theorem boundedNextPrevious_card_le
    (parameters : Proposition325Parameters)
    (layer : PositiveCumulantLayerIndex parameters.L) (Q : Finset ℕ)
    (choice : NextChoice parameters layer Q)
    {d : ℕ} (dimension : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (nextBound : layer.1 + 1 ≤ parameters.L)
    (rootCap : Q.card ≤ parameters.A (layer.1 + 1)) :
    (nextMarked parameters layer Q choice).previousLabels.card ≤ parameters.A layer.1 := by
  let M := nextMarked parameters layer Q choice
  have powerBound : 3 ≤ 10 * parameters.scaleDimension := by
    change parameters.scaleDimension = d at dimension
    omega
  have capPositive : 1 ≤ parameters.A (layer.1 + 1) :=
    parameters.A_positive _ nextBound
  have capToLambda : parameters.A (layer.1 + 1) ≤ parameters.Lambda (layer.1 + 1) := by
    rw [parameters.Lambda_eq _ nextBound]
    calc
      parameters.A (layer.1 + 1) = parameters.A (layer.1 + 1) ^ 1 := by simp
      _ ≤ parameters.A (layer.1 + 1) ^ (10 * parameters.scaleDimension) :=
        pow_le_pow_right' capPositive (by omega)
  have lambdaPositive : 1 ≤ parameters.Lambda (layer.1 + 1) := capPositive.trans capToLambda
  have previousCap : parameters.Lambda (layer.1 + 1) ^ 2 * parameters.A (layer.1 + 1) ≤
      parameters.A layer.1 := by
    have previous := parameters.A_previous_eq (layer.1 + 1) (by omega) nextBound
    rw [Nat.add_sub_cancel] at previous
    rw [previous]
    calc
      parameters.Lambda (layer.1 + 1) ^ 2 * parameters.A (layer.1 + 1) ≤
          parameters.Lambda (layer.1 + 1) ^ 2 * parameters.Lambda (layer.1 + 1) :=
        Nat.mul_le_mul_left _ capToLambda
      _ = parameters.Lambda (layer.1 + 1) ^ 3 := by ring
      _ ≤ parameters.Lambda (layer.1 + 1) ^ (10 * parameters.scaleDimension) :=
        pow_le_pow_right' lambdaPositive powerBound
  have particleBound : M.molecule.1.data.incidence.particleLineNumber ≤
      Q.card * (parameters.Lambda (layer.1 + 1) - 1) * parameters.Lambda (layer.1 + 1) := by
    exact definition57ExactFAtRoot_particleLineNumber_le M.molecule
  calc
    M.previousLabels.card ≤ M.molecule.1.labels.labelSet.card :=
      Finset.card_le_card M.previousLabels_subset
    _ = M.molecule.1.data.incidence.particleLineNumber := M.molecule.1.labels.card_labelSet
    _ ≤ Q.card * (parameters.Lambda (layer.1 + 1) - 1) * parameters.Lambda (layer.1 + 1) :=
      particleBound
    _ ≤ parameters.A (layer.1 + 1) * parameters.Lambda (layer.1 + 1) *
        parameters.Lambda (layer.1 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul rootCap (Nat.sub_le _ _))
    _ = parameters.Lambda (layer.1 + 1) ^ 2 * parameters.A (layer.1 + 1) := by ring
    _ ≤ parameters.A layer.1 := previousCap

variable (parameters : Proposition325Parameters)
  (layer : PositiveCumulantLayerIndex parameters.L)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialForestSummand H0),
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
  (dimension : parameters.DimensionCompatible d)
  (nextBound : layer.1 + 1 ≤ parameters.L)
  (rootCap : Q.card ≤ parameters.A (layer.1 + 1))
  (lowerBound : ∀ (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label),
    H.card ≤ parameters.A layer.1 →
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.coherent.value H root| ≤
        fullSourcePaperSum parameters layer hd positive tau fA boundaries H positiveH root)

include small capPositive two f0 finite initialL1 factorL1 dimension nextBound rootCap lowerBound in
private theorem ae_choice_expand_of_bounded_prior (choice : NextChoice parameters layer Q) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      previousChoicePaperRow parameters layer hd positive tau fA Q positiveQ cumulant choice root ≤
        expandedChoicePaperRow parameters layer hd positive tau fA boundaries Q positiveQ choice root := by
  by_cases full : (nextMarked parameters layer Q choice).molecule.1.data.IsFull
  · let M := nextMarked parameters layer Q choice
    let family := fun source : FullSource parameters layer M.previousLabels =>
      sourcePaperValue source (nextPrevious_positive parameters layer Q positiveQ choice) hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) source.1))
    have eachL1 (source : FullSource parameters layer M.previousLabels) : Integrable (family source) :=
      sourcePaperValue_integrable source (nextPrevious_positive parameters layer Q positiveQ choice)
        hd positive tau fA (boundaries _ (forest (normalizedSections parameters) source.1))
        small capPositive f0 finite initialL1
        (fun n bounded => factorL1 n (bounded.trans (Nat.le_succ layer.1)))
    have law := ae_step_le_sum M (nextDeletion parameters layer Q choice full)
      (nextBounds parameters layer Q positiveQ choice) hd positive tau
      (fun point => |fA ((layer.1 : ℝ≥0) * tau.1) point|) (fun _ => abs_nonneg _)
      (by exact (by omega : 1 ≤ parameters.Lambda (layer.1 + 1))) f0 finite
      (factorL1 layer.1 le_rfl).abs
      (fun previous => |cumulant.coherent.value M.previousLabels previous|) (fun _ => abs_nonneg _)
      family eachL1
      (fun source root => sourcePaperValue_nonnegative source
        (nextPrevious_positive parameters layer Q positiveQ choice) hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) source.1)) root)
      (lowerBound M.previousLabels (nextPrevious_positive parameters layer Q positiveQ choice)
        (boundedNextPrevious_card_le parameters layer Q choice dimension hd nextBound rootCap))
    simpa only [previousChoicePaperRow, expandedChoicePaperRow, dite_eq_left full] using law
  · exact Filter.Eventually.of_forall (fun _ => by
      simp only [previousChoicePaperRow, expandedChoicePaperRow, dite_eq_right full, le_refl])

include small capPositive two f0 finite initialL1 factorL1 previousL1 dimension nextBound rootCap lowerBound in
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
      small capPositive two f0 finite initialL1 factorL1 dimension nextBound rootCap lowerBound choice)
  filter_upwards [original, expanded] with root bounded each
  apply bounded.trans
  change (∑ choice : NextChoice parameters layer Q,
    previousChoicePaperRow parameters layer hd positive tau fA Q positiveQ cumulant choice root) ≤ _
  exact Finset.sum_le_sum (fun choice _ => each choice)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperSum

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperSum

open MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped BigOperators
noncomputable section

/-- The existing genuine finite-prior PAPER comparison, shared by the
corrected first source and its later recursive full-source sums. -/
theorem ae_markedPaperStep_le_finite_sum
    {d N ell : ℕ} {caps : Definition57Parameters} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (deleted : AllODeletedCMolecule marked.molecule.1.data)
    (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (factor : PhasePoint d → ℝ) (factorNonnegative : ∀ point, 0 ≤ factor point)
    {I : Type*} [Fintype I] (capPositive : 1 ≤ caps.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable factor)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    (priorNonnegative : ∀ previous, 0 ≤ prior previous)
    (family : I → Definition514MarkedLabelConfiguration d marked → ℝ)
    (eachL1 : ∀ i, Integrable (family i))
    (eachNonnegative : ∀ i previous, 0 ≤ family i previous)
    (bounded : ∀ᵐ previous ∂volume, prior previous ≤ ∑ i, family i previous) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      (∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor prior root nonroot) ≤
        ∑ i, ∫ nonroot,
          markedPaperStepKernel marked deleted bounds hd positive tau factor (family i) root nonroot :=
  ae_step_le_sum marked deleted bounds hd positive tau factor factorNonnegative
    capPositive f0 finite factorL1 prior priorNonnegative family eachL1 eachNonnegative bounded

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourcePaperSum
