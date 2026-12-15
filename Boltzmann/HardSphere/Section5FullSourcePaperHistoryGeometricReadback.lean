module

public import Boltzmann.HardSphere.Section5FullSourcePaperHistory
public import Boltzmann.HardSphere.Section5ExceptionalTerminalPositiveIntegral

/-!
# Joint geometric comparison for the original full PAPER history

All lower nonroot coordinates remain in the original real history kernel.
The actual selected flow times the identity on that history sends every
outer-null set to an outer-null set. Thus the preceding joint AE comparison
can be transported through all finite raw fibers before replacing the next
PAPER weight by its original geometric support indicator.

The final positive integral is obtained from the original joint PAPER L1
and its proved Fubini identity. No interchange of geometric lower integrals,
geometric measurability or geometric integrability is assumed. The separate
structural-coordinate identification with the full operator product is not
asserted by the joint comparison alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourcePaperHistoryGeometricReadback

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Section5GeometricCSourceWeight
open Section15StructuralEngine Section5FullSourcePaperHistory
open scoped NNReal BigOperators ENNReal

noncomputable section

section ActualStep

variable {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
  {d N layer : ℕ} {caps : Definition57Parameters} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot caps layer Q)
  (deleted : AllODeletedCMolecule marked.molecule.1.data)
  (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def previousRead : Configuration d marked.molecule.1.data.incidence.lineCount →
    Definition514MarkedLabelConfiguration d marked :=
  definition514MarkedLabelConfigurationOfFull d marked

private theorem previousRead_quasiMeasurePreserving :
    MeasureTheory.QuasiMeasurePreserving (previousRead (d := d) marked) volume volume := by
  let names := definition514MarkedLabelIndexEquiv marked
  let rename := MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d) names.symm
  have renameMP : MeasurePreserving rename volume volume := volume_measurePreserving_piCongrLeft _ names.symm
  have projected := Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_definition514MarkedSplit (d := d) marked).quasiMeasurePreserving
  have result := renameMP.quasiMeasurePreserving.comp projected
  have read : (fun initial => rename (definition514MarkedSplit marked initial).1) =
      previousRead (d := d) marked := by
    funext initial label
    have atLabel := MeasurableEquiv.piCongrLeft_apply_apply names.symm
      (β := fun _ => PhasePoint d) (definition514MarkedSplit marked initial).1 (names label)
    rw [Equiv.symm_apply_apply] at atLabel
    exact atLabel
  exact read ▸ result

private def rootChart : Definition514RootLabelConfiguration d Q ≃ᵐ
    MoleculeRootConfiguration d marked.molecule.1.data :=
  MeasurableEquiv.piCongrLeft (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d)
    ((LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).trans
      (Equiv.subtypeEquivRight (fun label => by
        rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]))).symm

private theorem rootChart_read (root : Definition514RootLabelConfiguration d Q) :
    rootChart marked root = definition514RootConfigurationOfLabels d marked root := by
  let names := (LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).trans
    (Equiv.subtypeEquivRight (fun label => by
      rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]))
  funext line
  have read := MeasurableEquiv.piCongrLeft_apply_apply names.symm
    (β := fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) root (names line)
  rw [Equiv.symm_apply_apply] at read
  exact read

private def rootSplit : Configuration d marked.molecule.1.data.incidence.lineCount ≃ᵐ
    Definition514RootLabelConfiguration d Q × MoleculeNonrootConfiguration d marked.molecule.1.data :=
  (moleculeConfigurationSplitMeasurableEquiv d marked.molecule.1.data Identity.equivFin).trans
    ((rootChart marked).symm.prodCongr (MeasurableEquiv.refl _))

private theorem rootSplit_preserving : MeasurePreserving (rootSplit (d := d) marked)
    (volume : Measure (Configuration d marked.molecule.1.data.incidence.lineCount))
    ((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
      (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data))) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  have rootsMP : MeasurePreserving (rootChart (d := d) marked)
      (volume : Measure (Definition514RootLabelConfiguration d Q))
      (volume : Measure (MoleculeRootConfiguration d marked.molecule.1.data)) :=
    volume_measurePreserving_piCongrLeft
      (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) _
  exact (((rootsMP.symm (rootChart marked)).prod (MeasurePreserving.id _))).comp
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d marked.molecule.1.data Identity.equivFin)

private theorem rootSplit_symm (root : Definition514RootLabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) :
    (rootSplit marked).symm (root, nonroot) = assembleMoleculeConfiguration Identity.equivFin
      (definition514RootConfigurationOfLabels d marked root, nonroot) := by
  change assembleMoleculeConfiguration Identity.equivFin (rootChart marked root, nonroot) = _
  rw [rootChart_read]

private theorem native_history_comparison
    (factor : PhasePoint d → ℝ) (factorNonnegative : ∀ point, 0 ≤ factor point)
    (paper geometric : Definition514MarkedLabelConfiguration d marked × R → ℝ)
    (previous : ∀ᵐ input ∂volume, 0 ≤ paper input ∧ paper input ≤ geometric input) :
    ∀ᵐ output : Configuration d marked.molecule.1.data.incidence.lineCount × R ∂volume,
      let paperValue := phaseFiberSumReal
        (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds
          hd positive caps.Lambda caps.Gamma tau
          (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
            marked.molecule.2.1.2.2.2.2.2) initial *
          definition514MarkedEquation542Input d marked factor (fun root => paper (root, output.2)) initial) output.1
      0 ≤ paperValue ∧ paperValue ≤
        geometricUnsignedOperator deleted Identity.equivFin hd positive tau
          (definition514MarkedEquation542Input d marked factor (fun root => geometric (root, output.2))) output.1 := by
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let weight := canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds
    hd positive caps.Lambda caps.Gamma tau
    (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
      marked.molecule.2.1.2.2.2.2.2)
  let support := geometricReductionSupport deleted Identity.equivFin hd positive tau
  have previousProduct := MeasureTheory.QuasiMeasurePreserving.prodMap
    (previousRead_quasiMeasurePreserving (d := d) marked)
    (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure R))
  have previousJoint := previousProduct.ae previous
  have weights := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Configuration d marked.molecule.1.data.incidence.lineCount)))
    (ν := (volume : Measure R))).ae
      (ae_canonicalNativePaperWeight_geometric_support
        (definition514MarkedOneLayerMolecule marked) deleted bounds marked.molecule.2.1.2.2.2.2.1
        hd positive tau
        (definition57ExactPaperOAtomIndexing_of_forest (definition514MarkedOneLayerMolecule marked)
          marked.molecule.2.1.2.2.2.2.2))
  let good := fun input : Configuration d marked.molecule.1.data.incidence.lineCount × R =>
    weight input.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (weight input.1 ≠ 0 → input.1 ∈ support) ∧
      0 ≤ paper (previousRead marked input.1, input.2) ∧
      paper (previousRead marked input.1, input.2) ≤ geometric (previousRead marked input.1, input.2)
  have goodAE : ∀ᵐ input ∂volume, good input := by
    filter_upwards [weights, previousJoint] with input bound prior
    exact ⟨bound.1, bound.2, prior⟩
  have null : volume ((fun input : Configuration d marked.molecule.1.data.incidence.lineCount × R =>
      (flow input.1, input.2)) '' {input | ¬good input}) = 0 :=
    Section15StructuralEngine.Section5GeometricSourceNullImages.volume_selected_prod_image_of_null
      Identity.equivFin hd positive tau.1 (allOGeometricGoverning deleted Identity.equivFin tau)
      {input | ¬good input} (ae_iff.mp goodAE)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with output outside
  let Fiber := {initial : Configuration d marked.molecule.1.data.incidence.lineCount // flow initial = output.1}
  have valid (initial : Fiber) : good (initial.1, output.2) := by
    by_contra bad
    exact outside ⟨(initial.1, output.2), bad, Prod.ext initial.2 rfl⟩
  have tensorNonnegative (initial : Configuration d marked.molecule.1.data.incidence.lineCount) :
      0 ≤ ∏ line : marked.molecule.1.data.incidence.Line,
        if marked.molecule.1.labels line ∈ marked.previousLabels then 1 else factor (initial line.val) := by
    apply Finset.prod_nonneg
    intro line _
    split_ifs
    · exact zero_le_one
    · exact factorNonnegative _
  have inputBounds (initial : Fiber) :
      0 ≤ definition514MarkedEquation542Input d marked factor (fun root => paper (root, output.2)) initial.1 ∧
      definition514MarkedEquation542Input d marked factor (fun root => paper (root, output.2)) initial.1 ≤
        definition514MarkedEquation542Input d marked factor (fun root => geometric (root, output.2)) initial.1 := by
    exact ⟨mul_nonneg (tensorNonnegative initial.1) (valid initial).2.2.1,
      mul_le_mul_of_nonneg_left (valid initial).2.2.2 (tensorNonnegative initial.1)⟩
  constructor
  · apply tsum_nonneg
    intro initial
    exact mul_nonneg (valid initial).1.1 (inputBounds initial).1
  · letI : Fintype Fiber := (finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 output.1).fintype
    have flowEq : (fun initial => geometricAllOTrajectory deleted Identity.equivFin hd positive tau initial
        (associatedTransportTime marked.molecule.1.data tau.1)) = flow := by
      funext initial
      have timeEq : associatedTransportTime marked.molecule.1.data tau.1 = tau.1 :=
        definition57ExactAssociatedTransportTime_eq (definition514MarkedOneLayerMolecule marked) tau.1
      rw [geometricAllOTrajectory_eq, timeEq]
    change phaseFiberSumReal flow (fun initial => weight initial *
      definition514MarkedEquation542Input d marked factor (fun root => paper (root, output.2)) initial) output.1 ≤
      phaseFiberSumReal _ (support.indicator
        (definition514MarkedEquation542Input d marked factor (fun root => geometric (root, output.2)))) output.1
    rw [flowEq]
    change (∑' initial : Fiber, weight initial.1 *
      definition514MarkedEquation542Input d marked factor (fun root => paper (root, output.2)) initial.1) ≤
      ∑' initial : Fiber, support.indicator
        (definition514MarkedEquation542Input d marked factor (fun root => geometric (root, output.2))) initial.1
    simp_rw [tsum_fintype]
    apply Finset.sum_le_sum
    intro initial _
    by_cases active : weight initial.1 ≠ 0
    · rw [Set.indicator_of_mem ((valid initial).2.1 active)]
      exact ((mul_le_mul_of_nonneg_right (valid initial).1.2 (inputBounds initial).1).trans_eq
        (one_mul _)).trans (inputBounds initial).2
    · rw [not_not.mp active, zero_mul]
      by_cases member : initial.1 ∈ support
      · rw [Set.indicator_of_mem member]
        exact (inputBounds initial).1.trans (inputBounds initial).2
      · rw [Set.indicator_of_notMem member]

private theorem marked_history_comparison
    (factor : PhasePoint d → ℝ) (factorNonnegative : ∀ point, 0 ≤ factor point)
    (paper geometric : Definition514MarkedLabelConfiguration d marked × R → ℝ)
    (previous : ∀ᵐ input ∂volume, 0 ≤ paper input ∧ paper input ≤ geometric input) :
    ∀ᵐ output : Definition514RootLabelConfiguration d Q ×
        (MoleculeNonrootConfiguration d marked.molecule.1.data × R)
      ∂((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
        ((volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)).prod
          (volume : Measure R))),
      let value := markedPaperStepKernel marked deleted bounds hd positive tau factor
        (fun root => paper (root, output.2.2)) output.1 output.2.1
      0 ≤ value ∧ value ≤ associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
        geometricUnsignedOperator deleted Identity.equivFin hd positive tau
          (definition514MarkedEquation542Input d marked factor (fun root => geometric (root, output.2.2)))
          (assembleMoleculeConfiguration Identity.equivFin
            (definition514RootConfigurationOfLabels d marked output.1, output.2.1)) := by
  haveI : SigmaFinite (volume : Measure (Definition514RootLabelConfiguration d Q)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)) := Measure.pi.sigmaFinite _
  let chart := ((rootSplit (d := d) marked).prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc
  have preserving : MeasurePreserving chart
      ((volume : Measure (Configuration d marked.molecule.1.data.incidence.lineCount)).prod
        (volume : Measure R))
      ((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
        ((volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)).prod
          (volume : Measure R))) :=
    volume_preserving_prodAssoc.comp ((rootSplit_preserving marked).prod (MeasurePreserving.id _))
  have native := native_history_comparison marked deleted bounds hd positive tau factor factorNonnegative paper geometric previous
  filter_upwards [((preserving.symm chart).quasiMeasurePreserving.ae native)] with output compared
  have inverseRead : chart.symm output = ((rootSplit marked).symm (output.1, output.2.1), output.2.2) := rfl
  rw [inverseRead] at compared
  dsimp only at compared
  rw [rootSplit_symm] at compared
  have prefactor := (associatedIntegralEpsilonFactor_pos (data := marked.molecule.1.data) (d := d) positive).le
  exact ⟨mul_nonneg prefactor compared.1, mul_le_mul_of_nonneg_left compared.2 prefactor⟩

end ActualStep

section ActualSource

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice (normalizedSections parameters) ell.1 H)

private abbrev source := sequence (normalizedSections parameters) choice
private abbrev structural := Section15StructuralSequence.ofRegular (source choice)
private def rootIndex (n : ℕ) (bounded : n ≤ ell.1) : CumulantLayerIndex ell.1 :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩
private def nextPiece (n : ℕ) (bounded : n + 1 ≤ ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), bounded⟩⟩
private abbrev marked (piece : PositiveCumulantLayerIndex ell.1) := equation587PieceMarked (source choice) piece

variable (full : ∀ piece, ((source choice).pieces piece).1.data.IsFull)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

-- Name the existing kernel's history carrier; no second history type is built.
private abbrev historyCarrier {X R : Type*} (_kernel : X × R → ℝ) := R
private abbrev History (n : ℕ) (bounded : n ≤ ell.1) :=
  historyCarrier (paperHistoryKernel choice full positiveH hd positive tau fA boundary n bounded)

/-- The original history coordinates and birth factors, with each complete
PAPER raw operator replaced by its SAME geometric unsigned operator. No
history variable has yet been integrated or reordered. -/
def geometricHistoryKernel : (n : ℕ) → (bounded : n ≤ ell.1) →
    LabelConfiguration d ((source choice).roots (rootIndex n bounded)) ×
      History choice full positiveH hd positive tau fA boundary n bounded → ℝ
  | 0, _ => fun input => initialForestInput (forest (normalizedSections parameters) choice) epsilon fA boundary input.1
  | n + 1, bounded => fun input =>
      associatedIntegralEpsilonFactor d ((source choice).pieces (nextPiece n bounded)).1.data epsilon *
        geometricUnsignedOperator
          (section5FullSourcePieceDeletion (structural choice) full (nextPiece n bounded))
          Identity.equivFin hd positive tau
          (definition514MarkedEquation542Input d (marked choice (nextPiece n bounded))
            (fun point => |fA ((n : ℝ≥0) * tau.1) point|)
            (fun previous => geometricHistoryKernel n ((Nat.le_succ n).trans bounded) (previous, input.2.2)))
          (assembleMoleculeConfiguration Identity.equivFin
            (definition514RootConfigurationOfLabels d (marked choice (nextPiece n bounded)) input.1, input.2.1))

/-- Every original joint PAPER history is nonnegative and bounded by its
joint geometric history. The actual product null-image theorem transports
the lower-history AE set, so no geometric measurability premise or illegal
passage from separate sections to a joint AE set is used. -/
theorem ae_paperHistoryKernel_geometric_comparison (n : ℕ) (bounded : n ≤ ell.1) :
    ∀ᵐ input ∂volume,
      0 ≤ paperHistoryKernel choice full positiveH hd positive tau fA boundary n bounded input ∧
      paperHistoryKernel choice full positiveH hd positive tau fA boundary n bounded input ≤
        geometricHistoryKernel choice full positiveH hd positive tau fA boundary n bounded input := by
  induction n with
  | zero =>
      filter_upwards [] with input
      constructor
      · apply mul_nonneg
        · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
        · exact Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le)
      · exact le_rfl
  | succ n ih =>
      unfold paperHistoryKernel geometricHistoryKernel
      change ∀ᵐ input : Definition514RootLabelConfiguration d
          ((source choice).roots (rootIndex (n + 1) bounded)) ×
          (MoleculeNonrootConfiguration d ((source choice).pieces (nextPiece n bounded)).1.data ×
            History choice full positiveH hd positive tau fA boundary n ((Nat.le_succ n).trans bounded))
        ∂((volume : Measure (Definition514RootLabelConfiguration d
            ((source choice).roots (rootIndex (n + 1) bounded)))).prod
          ((volume : Measure (MoleculeNonrootConfiguration d
            ((source choice).pieces (nextPiece n bounded)).1.data)).prod
            (volume : Measure (History choice full positiveH hd positive tau fA boundary n
              ((Nat.le_succ n).trans bounded))))), _
      exact marked_history_comparison
        (R := History choice full positiveH hd positive tau fA boundary n ((Nat.le_succ n).trans bounded))
        (marked choice (nextPiece n bounded))
        (section5FullSourcePieceDeletion (structural choice) full (nextPiece n bounded))
        _ hd positive tau (fun point => |fA ((n : ℝ≥0) * tau.1) point|) (fun point => abs_nonneg _)
        (paperHistoryKernel choice full positiveH hd positive tau fA boundary n ((Nat.le_succ n).trans bounded))
        (geometricHistoryKernel choice full positiveH hd positive tau fA boundary n ((Nat.le_succ n).trans bounded))
        (ih ((Nat.le_succ n).trans bounded))

private theorem terminal_preserving :
    MeasurePreserving (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) (d := d)) := by
  let names : {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} ≃
      {label : ℕ // label ∈ H} := Equiv.subtypeEquivRight (fun _ => by rw [(source choice).terminalRoot_eq])
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} => PhasePoint d) names.symm
  have read : (fun root => chart root) =
      Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) (d := d) := by
    funext root label
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply names.symm
      (β := fun _ : {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} => PhasePoint d)
      root (names label)
    rw [Equiv.symm_apply_apply] at coordinate
    exact coordinate
  rw [← read]
  exact volume_measurePreserving_piCongrLeft
    (fun _ : {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} => PhasePoint d)
    names.symm

/-- The original nested PAPER source is bounded by the positive integral
of its full joint geometric history at the SAME literal terminal H. The
real history L1 and Fubini identity come from the original fA inputs and
literal initial forest. The geometric upper integral may be infinite. -/
theorem ae_fullSourcePaperHistory_geometric_integral_majorant
    (small : epsilon ≤ 1)
    (capPositive : ∀ piece : PositiveCumulantLayerIndex ell.1, 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (factorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 → Integrable (fA ((n : ℝ≥0) * tau.1))) :
    let read := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) (d := d)
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      Integrable (fun history : History choice full positiveH hd positive tau fA boundary ell.1 le_rfl =>
        paperHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl (read root, history)) ∧
      ENNReal.ofReal (paperNestedWeight choice full positiveH hd positive tau fA boundary ell.1 le_rfl (read root)) ≤
        ∫⁻ history : History choice full positiveH hd positive tau fA boundary ell.1 le_rfl,
          ENNReal.ofReal (geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl
            (read root, history)) := by
  dsimp only
  have original := fullSourcePaperHistory_L1_and_ae_nestedIntegral choice full positiveH hd positive tau fA boundary
    small capPositive f0 finite initialL1 factorL1
  have comparison := ae_paperHistoryKernel_geometric_comparison choice full positiveH hd positive tau fA boundary ell.1 le_rfl
  have preserving := (terminal_preserving choice (d := d)).prod
    (MeasurePreserving.id (volume : Measure (History choice full positiveH hd positive tau fA boundary ell.1 le_rfl)))
  have sections := Measure.ae_ae_of_ae_prod (preserving.quasiMeasurePreserving.ae comparison)
  filter_upwards [original.1.prod_right_ae, original.2, sections] with root sectionL1 read compared
  refine ⟨sectionL1, ?_⟩
  rw [read, ofReal_integral_eq_lintegral_ofReal sectionL1 (compared.mono (fun _ law => law.1))]
  exact lintegral_mono_ae (compared.mono (fun _ law => ENNReal.ofReal_le_ofReal law.2))

end ActualSource

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourcePaperHistoryGeometricReadback

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourcePaperHistoryGeometricReadback
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section
variable {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
  {d N layer : ℕ} {caps : Definition57Parameters} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot caps layer Q)
  (deleted : AllODeletedCMolecule marked.molecule.1.data)
  (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Reuse the original joint-history comparison on the corrected actual
initial gain input. The same native null-image and root chart proof applies. -/
theorem ae_markedPaperHistory_geometric_comparison
    (factor : PhasePoint d → ℝ) (factorNonnegative : ∀ point, 0 ≤ factor point)
    (paper geometric : Definition514MarkedLabelConfiguration d marked × R → ℝ)
    (previous : ∀ᵐ input ∂volume, 0 ≤ paper input ∧ paper input ≤ geometric input) :
    ∀ᵐ output : Definition514RootLabelConfiguration d Q ×
        (MoleculeNonrootConfiguration d marked.molecule.1.data × R)
      ∂((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
        ((volume : Measure (MoleculeNonrootConfiguration d marked.molecule.1.data)).prod
          (volume : Measure R))),
      let value := markedPaperStepKernel marked deleted bounds hd positive tau factor
        (fun root => paper (root, output.2.2)) output.1 output.2.1
      0 ≤ value ∧ value ≤ associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
        geometricUnsignedOperator deleted Identity.equivFin hd positive tau
          (definition514MarkedEquation542Input d marked factor (fun root => geometric (root, output.2.2)))
          (assembleMoleculeConfiguration Identity.equivFin
            (definition514RootConfigurationOfLabels d marked output.1, output.2.1)) :=
  marked_history_comparison marked deleted bounds hd positive tau
    factor factorNonnegative paper geometric previous
end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourcePaperHistoryGeometricReadback
