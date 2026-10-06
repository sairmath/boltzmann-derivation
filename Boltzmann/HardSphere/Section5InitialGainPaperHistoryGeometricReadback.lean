module

public import Boltzmann.HardSphere.Section5InitialGainFullSourcePaperHistory
public import Boltzmann.HardSphere.Section5FullSourcePaperHistoryGeometricReadback

/-!
# The corrected PAPER history and its same-coordinate geometric bound

The only changed base input is the actual initial gain forest. The existing
joint native comparison handles every later step on the original full
history carrier; its null-image and weighted-fiber proofs are reused.
The initial gain is introduced once at index zero. Genuine PAPER L1 supplies
the final positive-integral comparison without geometric L1 assumptions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainPaperHistoryGeometricReadback
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open Section15StructuralEngine
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperHistory
open Section5InitialGainForestWeight
open Section5FullSourcePaperHistoryGeometricReadback (ae_markedPaperHistory_geometric_comparison)
open scoped NNReal BigOperators ENNReal
noncomputable section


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

/-- The corrected source's original history coordinates and birth factors, with each complete
PAPER raw operator replaced by its SAME geometric unsigned operator. No
history variable has yet been integrated or reordered. -/
def geometricHistoryKernel : (n : ℕ) → (bounded : n ≤ ell.1) →
    LabelConfiguration d ((source choice).roots (rootIndex n bounded)) ×
      History choice full positiveH hd positive tau fA boundary n bounded → ℝ
  | 0, _ => fun input => initialGainForestInput (forest (normalizedSections parameters) choice) epsilon fA boundary input.1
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
        · change 0 ≤ initialLinkFarFactor d epsilon ^
            (forest (normalizedSections parameters) choice).gainSet.card * _
          exact mul_nonneg (pow_nonneg (initialLinkFarFactor_pos positive).le _)
            (Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le))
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
      exact ae_markedPaperHistory_geometric_comparison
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
corrected initial forest. The geometric upper integral may be infinite. -/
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


end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainPaperHistoryGeometricReadback
