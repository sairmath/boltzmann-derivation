module

public import Boltzmann.HardSphere.Section5InitialGainErrorHistoryRaw
public import Boltzmann.HardSphere.Section5InitialGainPaperHistoryGeometricReadback
public import Boltzmann.HardSphere.Section5NativeGeometricPrefixStep

/-!
# The corrected actual prefix inside its appended exceptional whole

All coordinates are the original prefix's coordinates read from the
actual appended whole. The sole new finite induction keeps the unchanged
terminal birth factor as a complementary factor, and reuses the proven
native insert-step algebra. Its zero input is the complete corrected leaf.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryPrefix
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainForestWeight
open Section5InitialGainErrorSource Section5InitialGainErrorHistoryRaw
open Section5InitialGainPaperHistoryGeometricReadback
open Section15StructuralEngine Section5GeometricOperatorReadback
open Section5NativeGeometricPrefixStep Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (previous : Finset ℕ)
  (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)

private def previousLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega,
    (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩
private abbrev prior := sequence (ell := previousLayer two) (normalizedSections parameters) choice
private abbrev terminal := (fullErrorRetainedOneLayer retained).molecule
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData
  (errorSourceSequence two retained previous included choice)

abbrev lowerMarked (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :=
  equation587PieceMarked (prior two previous choice) piece
def rootIndex (n : ℕ) (bounded : n ≤ (ell.1 - 1)) : CumulantLayerIndex (ell.1 - 1) :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩
def pieceIndex (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1)) : PositiveCumulantLayerIndex (ell.1 - 1) :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), bounded⟩⟩

def project {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount :=
  fun particle => z ((lowerRaw two retained previous included choice piece ⟨particle⟩).val)

def insert {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    Configuration d (whole two retained previous included choice).incidence.lineCount :=
  insertConfiguration (lowerEmbedding two retained previous included choice piece) localInput z

theorem insert_on {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount)
    (line : ((prior two previous choice).pieces piece).1.data.incidence.Line) :
    insert two retained previous included choice piece localInput z (lowerRaw two retained previous included choice piece line).val = localInput line.val := by
  change insertConfiguration (lowerEmbedding two retained previous included choice piece) localInput z
    (lowerEmbedding two retained previous included choice piece line.val) = localInput line.val
  rw [insertConfiguration, dite_eq_left ⟨line.val, rfl⟩]
  exact congrArg localInput
    ((Equiv.ofInjective (lowerEmbedding two retained previous included choice piece) (lowerEmbedding two retained previous included choice piece).injective).symm_apply_apply line.val)

theorem project_insert {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    project two retained previous included choice piece (insert two retained previous included choice piece localInput z) = localInput := by
  funext particle
  exact insert_on two retained previous included choice piece localInput z ⟨particle⟩

def rootNames (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    RootLine ((prior two previous choice).pieces piece).1.data.layers ≃
      {label : ℕ // label ∈ (prior two previous choice).roots (equation587CurrentRootIndex piece)} :=
  (LineLabeling.rootLineEquivRootLabelSet ((prior two previous choice).pieces piece).1).trans
    (Equiv.subtypeEquivRight (fun label => by rw [(prior two previous choice).piece_rootLabelSet_eq piece]))

def currentRead {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    LabelConfiguration d ((prior two previous choice).roots (equation587CurrentRootIndex piece)) :=
  fun label => z (lowerRaw two retained previous included choice piece ((rootNames two previous choice piece).symm label).1).val

def nonrootRead {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data :=
  fun line => z (lowerRaw two retained previous included choice piece line.1).val

theorem project_assemble {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    assembleMoleculeConfiguration Identity.equivFin
      (definition514RootConfigurationOfLabels d (lowerMarked two previous choice piece) (currentRead two retained previous included choice piece z),
        nonrootRead two retained previous included choice piece z) = project two retained previous included choice piece z := by
  funext particle
  let line : ((prior two previous choice).pieces piece).1.data.incidence.Line := ⟨particle⟩
  by_cases rooted : ((prior two previous choice).pieces piece).1.data.layers.IsRootLine line
  · have read := assembleMoleculeConfiguration_root_apply Identity.equivFin
      (definition514RootConfigurationOfLabels d (lowerMarked two previous choice piece) (currentRead two retained previous included choice piece z))
      (nonrootRead two retained previous included choice piece z) ⟨line, rooted⟩
    refine read.trans ?_
    change z (lowerRaw two retained previous included choice piece ((rootNames two previous choice piece).symm
      (rootNames two previous choice piece ⟨line, rooted⟩)).1).val = z (lowerRaw two retained previous included choice piece line).val
    rw [Equiv.symm_apply_apply]
  · exact assembleMoleculeConfiguration_nonroot_apply Identity.equivFin
      (definition514RootConfigurationOfLabels d (lowerMarked two previous choice piece) (currentRead two retained previous included choice piece z))
      (nonrootRead two retained previous included choice piece z) ⟨line, rooted⟩

theorem currentRead_insert {d : ℕ}
    (current next : PositiveCumulantLayerIndex (ell.1 - 1)) (adjacent : current.1 + 1 = next.1)
    (localInput : Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount)
    (label : {label : ℕ // label ∈ (prior two previous choice).roots (equation587CurrentRootIndex current)}) :
    currentRead two retained previous included choice current (insert two retained previous included choice next localInput z) label =
      definition514MarkedLabelConfigurationOfFull d (lowerMarked two previous choice next) localInput
        ⟨label.1, by
          exact (congrArg (fun index : CumulantLayerIndex (ell.1 - 1) =>
            label.1 ∈ (prior two previous choice).roots index)
            (equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent)).mp label.2⟩ := by
  let line := (rootNames two previous choice current).symm label
  let matched := (prior two previous choice).interfaceLineEquiv current next adjacent line
  let previousLabel : {label : ℕ // label ∈ (lowerMarked two previous choice next).previousLabels} :=
    ⟨label.1, by
      exact (congrArg (fun index : CumulantLayerIndex (ell.1 - 1) =>
        label.1 ∈ (prior two previous choice).roots index)
        (equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent)).mp label.2⟩
  have lineLabel : ((prior two previous choice).pieces current).1.labels line.1 = label.1 :=
    congrArg Subtype.val ((rootNames two previous choice current).apply_symm_apply label)
  have matchedLabel : ((prior two previous choice).pieces next).1.labels matched.1 = label.1 :=
    ((prior two previous choice).interfaceLineEquiv_label current next adjacent line).trans lineLabel
  have sameLine : matched.1 = definition514MarkedLineOfPreviousLabel (lowerMarked two previous choice next) previousLabel :=
    ((prior two previous choice).pieces next).1.labels.injective
      (matchedLabel.trans (definition514MarkedLineOfPreviousLabel_label (lowerMarked two previous choice next) previousLabel).symm)
  have sameRaw : lowerRaw two retained previous included choice current line.1 = lowerRaw two retained previous included choice next matched.1 :=
    lower_raw_interface two retained previous included choice current next adjacent line
  change insert two retained previous included choice next localInput z (lowerRaw two retained previous included choice current line.1).val = _
  rw [sameRaw, insert_on, sameLine]
  rfl


include retained included in
theorem previous_positive : ∀ label ∈ previous, 1 ≤ label := by
  intro label member
  obtain ⟨line, named⟩ := ((terminal retained).labels.mem_labelSet label).mp (included member)
  rw [← named]
  exact (Finset.mem_Icc.mp (fullErrorRetained_labelBounds retained line)).1

variable (full : ∀ piece, ((prior two previous choice).pieces piece).1.data.IsFull)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (ell := previousLayer two) (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)
abbrev historyCarrier {X R : Type*} (_kernel : X × R → ℝ) := R
abbrev History (n : ℕ) (bounded : n ≤ (ell.1 - 1)) :=
  historyCarrier (geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included) hd positive tau fA boundary n bounded)

def historyRead : (n : ℕ) → (bounded : n ≤ (ell.1 - 1)) →
    Configuration d (whole two retained previous included choice).incidence.lineCount →
      History two retained previous included choice full hd positive tau fA boundary n bounded
  | 0, _ => fun _ => PUnit.unit
  | n + 1, bounded => fun z =>
      (nonrootRead two retained previous included choice (pieceIndex (ell := ell) n bounded) z,
        historyRead n ((Nat.le_succ n).trans bounded) z)

def rootRead : (n : ℕ) → (bounded : n ≤ (ell.1 - 1)) →
    Configuration d (whole two retained previous included choice).incidence.lineCount →
      LabelConfiguration d ((prior two previous choice).roots (rootIndex (ell := ell) n bounded))
  | 0, _ => fun z => definition514MarkedLabelConfigurationOfFull d
      (lowerMarked two previous choice (equation588FirstPositiveLayer (previousLayer two))) (project two retained previous included choice (equation588FirstPositiveLayer (previousLayer two)) z)
  | n + 1, bounded => currentRead two retained previous included choice (pieceIndex (ell := ell) n bounded)

theorem historyRead_insert (n : ℕ) (bounded : n ≤ (ell.1 - 1))
    (later : PositiveCumulantLayerIndex (ell.1 - 1)) (ordered : n < later.1)
    (localInput : Configuration d ((prior two previous choice).pieces later).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    historyRead two retained previous included choice full hd positive tau fA boundary n bounded
        (insert two retained previous included choice later localInput z) =
      historyRead two retained previous included choice full hd positive tau fA boundary n bounded z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      apply Prod.ext
      · funext line
        exact dite_eq_right (lower_nonroot_absent two retained previous included choice (pieceIndex (ell := ell) n bounded) later ordered line)
      · exact ih ((Nat.le_succ n).trans bounded) (Nat.lt_trans (Nat.lt_succ_self n) ordered)

theorem rootRead_insert (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    rootRead two retained previous included choice n ((Nat.le_succ n).trans bounded) (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z) =
      definition514MarkedLabelConfigurationOfFull d (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)) localInput := by
  cases n with
  | zero =>
      change definition514MarkedLabelConfigurationOfFull d (lowerMarked two previous choice (pieceIndex (ell := ell) 0 bounded))
        (project two retained previous included choice (pieceIndex (ell := ell) 0 bounded) (insert two retained previous included choice (pieceIndex (ell := ell) 0 bounded) localInput z)) = _
      rw [project_insert]
  | succ n =>
      funext label
      exact currentRead_insert two retained previous included choice (pieceIndex (ell := ell) n ((Nat.le_succ (n + 1)).trans bounded))
        (pieceIndex (ell := ell) (n + 1) bounded) rfl localInput z label

def birthFactor (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  ∏ line : {line : ((prior two previous choice).pieces piece).1.data.incidence.Line //
      ((prior two previous choice).pieces piece).1.labels line ∉ (prior two previous choice).roots (equation587PreviousRootIndex piece)},
    |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) (z (lowerRaw two retained previous included choice piece line.1).val)|

def futureFactor (n : ℕ) (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  ∏ piece : PositiveCumulantLayerIndex (ell.1 - 1), if n < piece.1 then birthFactor two retained previous included choice tau fA piece z else 1

theorem futureFactor_insert (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    futureFactor two retained previous included choice tau fA (n + 1) (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z) =
      futureFactor two retained previous included choice tau fA (n + 1) z := by
  apply Finset.prod_congr rfl
  intro later _
  by_cases after : n + 1 < later.1
  · rw [ite_eq_left after, ite_eq_left after]
    apply Finset.prod_congr rfl
    intro line _
    have unchanged : insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z (lowerRaw two retained previous included choice later line.1).val =
        z (lowerRaw two retained previous included choice later line.1).val :=
      dite_eq_right (lower_birth_absent two retained previous included choice (pieceIndex (ell := ell) n bounded) later after line.1 line.2)
    rw [unchanged]
  · rw [ite_eq_right after, ite_eq_right after]

theorem futureFactor_step (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    futureFactor two retained previous included choice tau fA n z = birthFactor two retained previous included choice tau fA (pieceIndex (ell := ell) n bounded) z *
      futureFactor two retained previous included choice tau fA (n + 1) z := by
  have each (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
      (if n < piece.1 then birthFactor two retained previous included choice tau fA piece z else 1) =
        (if piece = pieceIndex (ell := ell) n bounded then birthFactor two retained previous included choice tau fA (pieceIndex (ell := ell) n bounded) z else 1) *
          (if n + 1 < piece.1 then birthFactor two retained previous included choice tau fA piece z else 1) := by
    by_cases same : piece = pieceIndex (ell := ell) n bounded
    · subst piece
      simp only [pieceIndex, Nat.lt_succ_self, lt_self_iff_false, ↓reduceIte, mul_one]
    · have different : piece.1 ≠ n + 1 := fun eq => same (Subtype.ext eq)
      rw [ite_eq_right same, one_mul]
      have conditions : n < piece.1 ↔ n + 1 < piece.1 := by omega
      by_cases active : n < piece.1
      · rw [ite_eq_left active, ite_eq_left (conditions.mp active)]
      · rw [ite_eq_right active, ite_eq_right (fun after => active (conditions.mpr after))]
  unfold futureFactor
  rw [Finset.prod_congr rfl (fun piece _ => each piece), Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

def epsilonPrefix (epsilon : ℝ) (n : ℕ) : ℝ :=
  ∏ piece : PositiveCumulantLayerIndex (ell.1 - 1),
    if piece.1 ≤ n then associatedIntegralEpsilonFactor d ((prior two previous choice).pieces piece).1.data epsilon else 1

theorem epsilonPrefix_zero : epsilonPrefix (d := d) two previous choice epsilon 0 = 1 := by
  apply Finset.prod_eq_one
  intro piece _
  have positivePiece := (Finset.mem_Icc.mp piece.2).1
  exact ite_eq_right (by omega)

theorem epsilonPrefix_step (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1)) :
    epsilonPrefix (d := d) two previous choice epsilon (n + 1) =
      associatedIntegralEpsilonFactor d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data epsilon *
        epsilonPrefix (d := d) two previous choice epsilon n := by
  have each (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
      (if piece.1 ≤ n + 1 then associatedIntegralEpsilonFactor d ((prior two previous choice).pieces piece).1.data epsilon else 1) =
      (if piece = pieceIndex (ell := ell) n bounded then
        associatedIntegralEpsilonFactor d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data epsilon else 1) *
      (if piece.1 ≤ n then associatedIntegralEpsilonFactor d ((prior two previous choice).pieces piece).1.data epsilon else 1) := by
    by_cases same : piece = pieceIndex (ell := ell) n bounded
    · subst piece
      simp only [pieceIndex, le_refl, Nat.not_succ_le_self, ↓reduceIte, mul_one]
    · have different : piece.1 ≠ n + 1 := fun eq => same (Subtype.ext eq)
      rw [ite_eq_right same, one_mul]
      have conditions : piece.1 ≤ n + 1 ↔ piece.1 ≤ n := by omega
      by_cases active : piece.1 ≤ n + 1
      · rw [ite_eq_left active, ite_eq_left (conditions.mp active)]
      · rw [ite_eq_right active, ite_eq_right (fun before => active (conditions.mpr before))]
  unfold epsilonPrefix
  rw [Finset.prod_congr rfl (fun piece _ => each piece), Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]


def topBirth (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  ∏ line : {line : (terminal retained).data.incidence.Line // (terminal retained).labels line ∉ previous},
    |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) (z (topRaw two retained previous included choice line.1).val)|

theorem topBirth_lowerInsert (current : PositiveCumulantLayerIndex (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces current).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    topBirth two retained previous included choice tau fA
        (insert two retained previous included choice current localInput z) =
      topBirth two retained previous included choice tau fA z := by
  apply Finset.prod_congr rfl
  intro line _
  have unchanged : insert two retained previous included choice current localInput z
      (topRaw two retained previous included choice line.1).val =
        z (topRaw two retained previous included choice line.1).val :=
    dite_eq_right (top_birth_absent two retained previous included choice current line.1 line.2)
  rw [unchanged]

def remainingFactor (n : ℕ)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  futureFactor two retained previous included choice tau fA n z *
    topBirth two retained previous included choice tau fA z

theorem remainingFactor_step (n : ℕ) (bounded : n + 1 ≤ ell.1 - 1)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    remainingFactor two retained previous included choice tau fA n z =
      birthFactor two retained previous included choice tau fA (pieceIndex (ell := ell) n bounded) z *
        remainingFactor two retained previous included choice tau fA (n + 1) z := by
  unfold remainingFactor
  rw [futureFactor_step two retained previous included choice tau fA n bounded, mul_assoc]

theorem remainingFactor_insert (n : ℕ) (bounded : n + 1 ≤ ell.1 - 1)
    (localInput : Configuration d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    remainingFactor two retained previous included choice tau fA (n + 1)
        (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z) =
      remainingFactor two retained previous included choice tau fA (n + 1) z := by
  unfold remainingFactor
  rw [futureFactor_insert, topBirth_lowerInsert]


def literalInput (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  initialGainForestInput (forest (ell := previousLayer two) (normalizedSections parameters) choice)
    epsilon fA boundary (rootRead two retained previous included choice 0 (Nat.zero_le _) z) *
      remainingFactor two retained previous included choice tau fA 0 z

def operatorPrefix : (n : ℕ) → (bounded : n ≤ ell.1 - 1) →
    Configuration d (whole two retained previous included choice).incidence.lineCount → ℝ
  | 0, _ => literalInput two retained previous included choice (epsilon := epsilon) tau fA boundary
  | n + 1, bounded => fun z =>
      geometricUnsignedOperator
        (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice))
          full (pieceIndex (ell := ell) n bounded)) Identity.equivFin hd positive tau
        (fun localInput => operatorPrefix n ((Nat.le_succ n).trans bounded)
          (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z))
        (project two retained previous included choice (pieceIndex (ell := ell) n bounded) z)
theorem birthFactor_insert (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    birthFactor two retained previous included choice tau fA (pieceIndex (ell := ell) n bounded) (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z) =
      ∏ line : (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.data.incidence.Line,
        if (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.labels line ∈
          (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).previousLabels then 1
        else |fA ((n : ℝ≥0) * tau.1) (localInput line.val)| := by
  unfold birthFactor
  simp only [insert_on]
  symm
  let selected := fun line : (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.data.incidence.Line =>
    (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.labels line ∈
      (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).previousLabels
  let value := fun line : (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.data.incidence.Line =>
    if selected line then (1 : ℝ) else |fA ((n : ℝ≥0) * tau.1) (localInput line.val)|
  change (∏ line, value line) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype selected value]
  have selectedOne : (∏ line : {line // selected line}, value line.1) = 1 :=
    Finset.prod_eq_one (fun line _ => ite_eq_left line.2)
  rw [selectedOne, one_mul]
  exact Finset.prod_congr rfl (fun line _ => ite_eq_right line.2)

theorem prefix_read (n : ℕ) (bounded : n ≤ (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    epsilonPrefix (d := d) two previous choice epsilon n *
        operatorPrefix two retained previous included choice full hd positive tau fA boundary n bounded z =
      geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included) hd positive tau fA boundary n bounded
        (rootRead two retained previous included choice n bounded z, historyRead two retained previous included choice full hd positive tau fA boundary n bounded z) *
      remainingFactor two retained previous included choice tau fA n z := by
  induction n generalizing z with
  | zero =>
      rw [epsilonPrefix_zero, one_mul]
      rfl
  | succ n ih =>
      let next := pieceIndex (ell := ell) n bounded
      let lower : n ≤ (ell.1 - 1) := (Nat.le_succ n).trans bounded
      let priorOperator := operatorPrefix two retained previous included choice full hd positive tau fA boundary n lower
      let ePrevious := epsilonPrefix (d := d) two previous choice epsilon n
      let eCurrent := associatedIntegralEpsilonFactor d ((prior two previous choice).pieces next).1.data epsilon
      let remaining := remainingFactor two retained previous included choice tau fA (n + 1) z
      let density : Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount → ℝ :=
        definition514MarkedEquation542Input d (lowerMarked two previous choice next)
        (fun point => |fA ((n : ℝ≥0) * tau.1) point|)
        (fun previousRoot => geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included) hd positive tau fA boundary n lower
          (previousRoot, historyRead two retained previous included choice full hd positive tau fA boundary n lower z))
      have densityRead (localInput : Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount) :
          ePrevious * priorOperator (insert two retained previous included choice next localInput z) = density localInput * remaining := by
        have read := ih lower (insert two retained previous included choice next localInput z)
        rw [historyRead_insert two retained previous included choice full hd positive tau fA boundary n lower next
          (Nat.lt_succ_self n), rootRead_insert two retained previous included choice n bounded] at read
        rw [remainingFactor_step two retained previous included choice tau fA n bounded,
          remainingFactor_insert two retained previous included choice tau fA n bounded, birthFactor_insert two retained previous included choice tau fA n bounded] at read
        change ePrevious * priorOperator (insert two retained previous included choice next localInput z) = _ at read
        rw [read]
        dsimp only [density, definition514MarkedEquation542Input, remaining]
        ring
      let native : (Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount → ℝ) →
          Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount → ℝ :=
        geometricUnsignedOperator
          (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full next) Identity.equivFin hd positive tau
      have step := geometricUnsignedOperator_insert_step
        (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full next)
        Identity.equivFin hd positive tau (lowerEmbedding two retained previous included choice next)
        z priorOperator density ePrevious eCurrent remaining densityRead
      rw [epsilonPrefix_step two previous choice (epsilon := epsilon) n bounded]
      change (eCurrent * ePrevious) * native
        (fun localInput => priorOperator (insert two retained previous included choice next localInput z))
        (project two retained previous included choice next z) = _
      refine step.trans ?_
      congr 1
      change eCurrent * native density (project two retained previous included choice next z) =
        eCurrent * native density (assembleMoleculeConfiguration Identity.equivFin
          (definition514RootConfigurationOfLabels d (lowerMarked two previous choice next) (currentRead two retained previous included choice next z),
            nonrootRead two retained previous included choice next z))
      exact congrArg (fun phases : Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount =>
        eCurrent * native density phases) (project_assemble two retained previous included choice next z).symm




end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryPrefix
