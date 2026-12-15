module

public import Boltzmann.HardSphere.Section5FullErrorMarkedHistoryIntegral
public import Boltzmann.HardSphere.Section5FullSourcePaperHistoryGeometricReadback

/-!
# The actual exceptional terminal consumes its original regular PAPER history

The prefix is an original normalized SourceChoice at ell - 1. Its original
joint PAPER history supplies input L1 and its joint comparison is transported
through the actual exceptional terminal's selected flow times that history.
Only then is the terminal root disintegrated. The geometric upper integral
retains every original nonroot coordinate and may be infinite.

This is the necessary joint terminal step. Identification with the appended
structural whole-Q product is a separate coordinate readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullErrorSourceJointGeometric

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section5FullSourcePaperHistory Section5FullSourcePaperHistoryGeometricReadback
open Section5GeometricCSourceWeight Definition317ActualGeometricDynamics
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal

noncomputable section

section ActualPrefix

variable {parameters : Proposition325Parameters}
  {layer : PositiveCumulantLayerIndex parameters.L} {previous : Finset ℕ}
  (choice : SourceChoice (normalizedSections parameters) layer.1 previous)

private abbrev regularSource := sequence (normalizedSections parameters) choice

variable (full : ∀ piece, ((regularSource choice).pieces piece).1.data.IsFull)
  (positivePrevious : ∀ label ∈ previous, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

private theorem paperHistory_nonnegative (n : ℕ) (bounded : n ≤ layer.1) :
    ∀ input, 0 ≤ paperHistoryKernel choice full positivePrevious hd positive tau fA boundary n bounded input := by
  induction n with
  | zero =>
      intro input
      apply mul_nonneg
      · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      · exact Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le)
  | succ n ih =>
      intro input
      unfold paperHistoryKernel markedPaperStepKernel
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

private theorem prefixTerminal_preserving :
    MeasurePreserving
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (regularSource choice) (d := d))
      (volume : Measure (LabelConfiguration d previous))
      (volume : Measure (LabelConfiguration d ((regularSource choice).roots (equation587TerminalRootIndex layer)))) := by
  let names : {label : ℕ // label ∈ (regularSource choice).roots (equation587TerminalRootIndex layer)} ≃
      {label : ℕ // label ∈ previous} :=
    Equiv.subtypeEquivRight (fun _ => by rw [(regularSource choice).terminalRoot_eq])
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : {label : ℕ // label ∈ (regularSource choice).roots (equation587TerminalRootIndex layer)} => PhasePoint d) names.symm
  have read : (fun root => chart root) =
      Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (regularSource choice) (d := d) := by
    funext root label
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply names.symm
      (β := fun _ : {label : ℕ // label ∈ (regularSource choice).roots (equation587TerminalRootIndex layer)} => PhasePoint d)
      root (names label)
    rw [Equiv.symm_apply_apply] at coordinate
    exact coordinate
  rw [← read]
  exact volume_measurePreserving_piCongrLeft
    (fun _ : {label : ℕ // label ∈ (regularSource choice).roots (equation587TerminalRootIndex layer)} => PhasePoint d)
    names.symm

end ActualPrefix

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (previous : Finset ℕ)
  (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)

private def previousLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩
private abbrev source := sequence (ell := previousLayer two) (normalizedSections parameters) choice
private abbrev M := (fullErrorRetainedOneLayer retained).molecule

include retained included in
private theorem previous_positive : ∀ label ∈ previous, 1 ≤ label := by
  intro label member
  obtain ⟨line, named⟩ := ((M retained).labels.mem_labelSet label).mp (included member)
  rw [← named]
  exact (Finset.mem_Icc.mp (fullErrorRetained_labelBounds retained line)).1

variable (full : ∀ piece, ((source two previous choice).pieces piece).1.data.IsFull)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (ell := previousLayer two) (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

private abbrev historyCarrier {X R : Type*} (_kernel : X × R → ℝ) := R
private abbrev History := historyCarrier
  (paperHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included)
    hd positive tau fA boundary (ell.1 - 1) le_rfl)

private def paperPrior (input : LabelConfiguration d previous ×
    History two retained previous included choice full hd positive tau fA boundary) : ℝ :=
  paperHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included) hd positive tau fA boundary
    (ell.1 - 1) le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source two previous choice) input.1, input.2)

private def geometricPrior (input : LabelConfiguration d previous ×
    History two retained previous included choice full hd positive tau fA boundary) : ℝ :=
  geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included) hd positive tau fA boundary
    (ell.1 - 1) le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source two previous choice) input.1, input.2)

private def previousRead (input : Configuration d (M retained).data.incidence.lineCount) :
    LabelConfiguration d previous :=
  fun label => input ((((M retained).labels.linesLabeledByEquiv previous included).symm label).1.val)

private theorem previousRead_quasiMeasurePreserving :
    MeasureTheory.QuasiMeasurePreserving (previousRead (d := d) retained previous included) volume volume := by
  let selected := fun k : Fin (M retained).data.incidence.lineCount => (M retained).labels ⟨k⟩ ∈ previous
  let names : {label : ℕ // label ∈ previous} ≃ {k : Fin (M retained).data.incidence.lineCount // selected k} :=
    { toFun := fun label => ⟨(((M retained).labels.linesLabeledByEquiv previous included).symm label).1.val,
        ((M retained).labels.mem_linesLabeledBy previous _).mp
          (((M retained).labels.linesLabeledByEquiv previous included).symm label).2⟩
      invFun := fun k => ⟨(M retained).labels ⟨k.1⟩, k.2⟩
      left_inv := fun label => ((M retained).labels.linesLabeledByEquiv previous included).apply_symm_apply label
      right_inv := fun k => by
        apply Subtype.ext
        exact congrArg (fun line => line.1.val)
          (((M retained).labels.linesLabeledByEquiv previous included).symm_apply_apply
            ⟨⟨k.1⟩, ((M retained).labels.mem_linesLabeledBy previous _).mpr k.2⟩) }
  let Selected := {k // selected k} → PhasePoint d
  let Rest := {k // ¬selected k} → PhasePoint d
  let split : Configuration d (M retained).data.incidence.lineCount ≃ᵐ Selected × Rest :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => PhasePoint d) selected
  have splitMP : MeasurePreserving split
      (volume : Measure (Configuration d (M retained).data.incidence.lineCount))
      ((volume : Measure Selected).prod (volume : Measure Rest)) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (α := fun _ : Fin (M retained).data.incidence.lineCount => PhasePoint d)
      (fun _ => (volume : Measure (PhasePoint d))) selected using 1 <;> rfl
  let chart : Selected ≃ᵐ LabelConfiguration d previous :=
    MeasurableEquiv.piCongrLeft (fun _ : {label : ℕ // label ∈ previous} => PhasePoint d) names.symm
  have chartMP : MeasurePreserving chart := volume_measurePreserving_piCongrLeft _ names.symm
  have result := chartMP.quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_fst.comp splitMP.quasiMeasurePreserving)
  have read : (fun input => chart (split input).1) = previousRead (d := d) retained previous included := by
    funext input label
    have equal := MeasurableEquiv.piCongrLeft_apply_apply names.symm
      (β := fun _ : {label : ℕ // label ∈ previous} => PhasePoint d) (split input).1 (names label)
    rw [Equiv.symm_apply_apply] at equal
    exact equal
  exact read ▸ result

private abbrev factor := fun point : PhasePoint d => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|
private abbrev flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
  Identity.equivFin hd positive tau initial tau.1
private abbrev weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
  (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
  hd positive (parameters.definition57ParametersAt ell).Lambda (parameters.definition57ParametersAt ell).Gamma
  tau (fullErrorRetainedIndex retained)

private def paperJoint (root : MoleculeRootConfiguration d (M retained).data)
    (paired : MoleculeNonrootConfiguration d (M retained).data ×
      History two retained previous included choice full hd positive tau fA boundary) : ℝ :=
  associatedIntegralEpsilonFactor d (M retained).data epsilon *
    phaseFiberSumReal (flow retained hd positive tau)
      (fun initial => weight retained hd positive tau initial * sourceInput (M retained) previous included
        (factor (ell := ell) tau fA)
        (fun root => paperPrior two retained previous included choice full hd positive tau fA boundary (root, paired.2)) initial)
      (assembleMoleculeConfiguration Identity.equivFin (root, paired.1))

/-- The actual exceptional terminal geometric kernel with the complete
original regular-prefix geometric history, on the SAME joint carrier. -/
def fullErrorSourceGeometricHistoryKernel (root : MoleculeRootConfiguration d (M retained).data)
    (paired : MoleculeNonrootConfiguration d (M retained).data ×
      History two retained previous included choice full hd positive tau fA boundary) : ℝ :=
  associatedIntegralEpsilonFactor d (M retained).data epsilon *
    geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
      (sourceInput (M retained) previous included (factor (ell := ell) tau fA)
        (fun root => geometricPrior two retained previous included choice full hd positive tau fA boundary (root, paired.2)))
      (assembleMoleculeConfiguration Identity.equivFin (root, paired.1))

private theorem prior_comparison :
    ∀ᵐ input : LabelConfiguration d previous ×
        History two retained previous included choice full hd positive tau fA boundary ∂volume,
      0 ≤ paperPrior two retained previous included choice full hd positive tau fA boundary input ∧
        paperPrior two retained previous included choice full hd positive tau fA boundary input ≤
          geometricPrior two retained previous included choice full hd positive tau fA boundary input := by
  have original := ae_paperHistoryKernel_geometric_comparison
    (ell := previousLayer two) choice full (previous_positive retained previous included)
    hd positive tau fA boundary (ell.1 - 1) le_rfl
  have transport := (prefixTerminal_preserving (layer := previousLayer two) (d := d) choice).prod
    (MeasurePreserving.id (volume : Measure (History two retained previous included choice full hd positive tau fA boundary)))
  exact transport.quasiMeasurePreserving.ae original

private theorem terminal_native_comparison :
    ∀ᵐ output : Configuration d (M retained).data.incidence.lineCount ×
        History two retained previous included choice full hd positive tau fA boundary ∂volume,
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        (sourceInput (M retained) previous included (factor (ell := ell) tau fA)
          (fun root => paperPrior two retained previous included choice full hd positive tau fA boundary (root, output.2))) output.1 ≤
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        (sourceInput (M retained) previous included (factor (ell := ell) tau fA)
          (fun root => geometricPrior two retained previous included choice full hd positive tau fA boundary (root, output.2))) output.1 := by
  let R := History two retained previous included choice full hd positive tau fA boundary
  let paper := paperPrior two retained previous included choice full hd positive tau fA boundary
  let geometric := geometricPrior two retained previous included choice full hd positive tau fA boundary
  let localFlow := flow retained hd positive tau
  let support := geometricReductionSupport (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
  let good := fun input : Configuration d (M retained).data.incidence.lineCount × R =>
    paper (previousRead retained previous included input.1, input.2) ≤
      geometric (previousRead retained previous included input.1, input.2)
  have inputRead := MeasureTheory.QuasiMeasurePreserving.prodMap
    (previousRead_quasiMeasurePreserving (d := d) retained previous included)
    (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure R))
  have inputGood := inputRead.ae
    ((prior_comparison two retained previous included choice full hd positive tau fA boundary).mono (fun _ read => read.2))
  have null : volume ((fun input : Configuration d (M retained).data.incidence.lineCount × R =>
      (localFlow input.1, input.2)) '' {input | ¬good input}) = 0 :=
    Section15StructuralEngine.Section5GeometricSourceNullImages.volume_selected_prod_image_of_null
      Identity.equivFin hd positive tau.1
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau)
      {input | ¬good input} (ae_iff.mp inputGood)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with output outside
  let Fiber := {initial : Configuration d (M retained).data.incidence.lineCount // localFlow initial = output.1}
  have valid (initial : Fiber) : good (initial.1, output.2) := by
    by_contra bad
    exact outside ⟨(initial.1, output.2), bad, Prod.ext initial.2 rfl⟩
  letI : Fintype Fiber := (finite_fiber_alexanderModifiedFlow hd positive
    (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1 output.1).fintype
  have flowEq : (fun initial => geometricAllOTrajectory (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau initial (associatedTransportTime (M retained).data tau.1)) = localFlow := by
    funext initial
    have timeEq : associatedTransportTime (M retained).data tau.1 = tau.1 :=
      definition57ExactAssociatedTransportTime_eq (fullErrorRetainedOneLayer retained) tau.1
    rw [geometricAllOTrajectory_eq, timeEq]
  change phaseFiberSumReal
      (fun initial => geometricAllOTrajectory (fullErrorRetainedDeletion retained)
        Identity.equivFin hd positive tau initial (associatedTransportTime (M retained).data tau.1))
      (support.indicator (sourceInput (M retained) previous included (factor (ell := ell) tau fA)
        (fun root => paper (root, output.2)))) output.1 ≤
    phaseFiberSumReal
      (fun initial => geometricAllOTrajectory (fullErrorRetainedDeletion retained)
        Identity.equivFin hd positive tau initial (associatedTransportTime (M retained).data tau.1))
      (support.indicator (sourceInput (M retained) previous included (factor (ell := ell) tau fA)
        (fun root => geometric (root, output.2)))) output.1
  rw [flowEq]
  change (∑' initial : Fiber, support.indicator
      (sourceInput (M retained) previous included (factor (ell := ell) tau fA)
        (fun root => paper (root, output.2))) initial.1) ≤
    ∑' initial : Fiber, support.indicator
      (sourceInput (M retained) previous included (factor (ell := ell) tau fA)
        (fun root => geometric (root, output.2))) initial.1
  simp_rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro initial _
  by_cases supported : initial.1 ∈ support
  · rw [Set.indicator_of_mem supported, Set.indicator_of_mem supported]
    apply mul_le_mul_of_nonneg_left (valid initial)
    apply Finset.prod_nonneg
    intro line _
    split_ifs
    · exact zero_le_one
    · exact abs_nonneg _
  · rw [Set.indicator_of_notMem supported, Set.indicator_of_notMem supported]

/-- The original exceptional PAPER terminal, fed by its original normalized
regular-prefix PAPER history, has a genuine joint L1/Fubini identity and is
bounded by the same terminal geometric operator fed by the full geometric
history. All comparisons precede the positive joint integral. This theorem
does not yet identify the appended structural whole-Q product. -/
theorem ae_fullErrorSource_joint_geometric_majorant
    (small : epsilon ≤ 1)
    (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
    (terminalCap : 1 ≤ parameters.Lambda ell.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
    (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1))) :
    ∀ᵐ root : MoleculeRootConfiguration d (M retained).data ∂volume,
      Integrable (paperJoint two retained previous included choice full hd positive tau fA boundary root) ∧
      associatedIntegralEpsilonFactor d (M retained).data epsilon *
        (∫ nonroot : MoleculeNonrootConfiguration d (M retained).data,
          phaseFiberSumReal (flow retained hd positive tau)
            (fun initial => weight retained hd positive tau initial *
              sourceInput (M retained) previous included (factor (ell := ell) tau fA)
                (fun previousConfig => ∫ history : History two retained previous included choice full hd positive tau fA boundary,
                  paperPrior two retained previous included choice full hd positive tau fA boundary (previousConfig, history)) initial)
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) =
        (∫ paired, paperJoint two retained previous included choice full hd positive tau fA boundary root paired) ∧
      ENNReal.ofReal (∫ paired, paperJoint two retained previous included choice full hd positive tau fA boundary root paired) ≤
        ∫⁻ paired, ENNReal.ofReal
          (fullErrorSourceGeometricHistoryKernel two retained previous included choice full hd positive tau fA boundary root paired) := by
  let R := History two retained previous included choice full hd positive tau fA boundary
  have prefixL1 := (fullSourcePaperHistory_L1_and_ae_nestedIntegral (ell := previousLayer two)
    choice full (previous_positive retained previous included) hd positive tau fA boundary
    small prefixCap f0 finite initialL1 prefixFactorL1).1
  have nonnegative : ∀ input : LabelConfiguration d previous × R,
      0 ≤ paperPrior two retained previous included choice full hd positive tau fA boundary input := by
    intro input
    exact paperHistory_nonnegative (layer := previousLayer two) choice full
      (previous_positive retained previous included) hd positive tau fA boundary (ell.1 - 1) le_rfl _
  have original := ae_fullErrorMarkedHistory_integral_majorant (R := R) retained previous included hd positive tau
    terminalCap f0 finite (factor (ell := ell) tau fA) terminalFactorL1.abs (fun _ => abs_nonneg _)
    (paperPrior two retained previous included choice full hd positive tau fA boundary) prefixL1 nonnegative
  let split := moleculeConfigurationSplitMeasurableEquiv d (M retained).data Identity.equivFin
  let chart : Configuration d (M retained).data.incidence.lineCount × R ≃ᵐ
      MoleculeRootConfiguration d (M retained).data × (MoleculeNonrootConfiguration d (M retained).data × R) :=
    (split.prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc
  have chartMP : MeasurePreserving chart
      ((volume : Measure (Configuration d (M retained).data.incidence.lineCount)).prod (volume : Measure R))
      ((volume : Measure (MoleculeRootConfiguration d (M retained).data)).prod
        ((volume : Measure (MoleculeNonrootConfiguration d (M retained).data)).prod (volume : Measure R))) :=
    volume_preserving_prodAssoc.comp
      ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d (M retained).data Identity.equivFin).prod
        (MeasurePreserving.id (volume : Measure R)))
  have comparison := terminal_native_comparison two retained previous included choice full hd positive tau fA boundary
  have sections := Measure.ae_ae_of_ae_prod ((chartMP.symm chart).quasiMeasurePreserving.ae comparison)
  filter_upwards [original, sections] with root paperLaw compared
  refine ⟨paperLaw.1, paperLaw.2.1, paperLaw.2.2.trans ?_⟩
  apply lintegral_mono_ae
  filter_upwards [compared] with paired order
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left order (associatedIntegralEpsilonFactor_pos positive).le)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullErrorSourceJointGeometric

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullErrorSourceJointGeometric
open MeasureTheory Boltzmann.Molecule
noncomputable section

/-- The actual exceptional terminal's literal previous-label reader sends
the existing native volume to the original previous-H volume up to null sets. -/
theorem fullErrorSourcePreviousRead_quasiMeasurePreserving
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {N s d : ℕ}
    (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
      (parameters := parameters.definition57ParametersAt ell))
    (H : Finset ℕ)
    (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet) :
    MeasureTheory.QuasiMeasurePreserving
      (fun input : Configuration d (fullErrorRetainedOneLayer retained).molecule.data.incidence.lineCount =>
        fun label : {label : ℕ // label ∈ H} =>
          input ((((fullErrorRetainedOneLayer retained).molecule.labels.linesLabeledByEquiv H included).symm label).1.val))
      volume volume :=
  previousRead_quasiMeasurePreserving (d := d) retained H included

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullErrorSourceJointGeometric
