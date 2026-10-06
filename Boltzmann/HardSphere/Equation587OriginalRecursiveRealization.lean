module

public import Boltzmann.HardSphere.Equation587OriginalRecursiveChoices
public import Boltzmann.HardSphere.Equation588TerminalAnchoredCanonicalWeight

/-!
# Actual regular sequence and literal forest of each original source choice

Read every selected original representative and every incoming boundary
from the finite dependent source tree. Qualification, root descent and the
terminal root identity are derived. The actual forest is the original leaf.
No inherited-label kernel or changed source-class relation is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalRecursiveRealization
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
noncomputable section

variable {parameters : Proposition325Parameters} (selectors : Sections parameters)

private def zeroIndex (layer : ℕ) : CumulantLayerIndex layer :=
  ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le layer⟩⟩

private def terminalIndex (layer : ℕ) : CumulantLayerIndex layer :=
  ⟨layer, Finset.mem_Icc.mpr ⟨Nat.zero_le layer, le_rfl⟩⟩

/-- The literal boundary reader on every original recursive tree. -/
def rootsAt : {layer : ℕ} → {roots : Finset ℕ} → Tree selectors layer roots →
    CumulantLayerIndex layer → Finset ℕ
  | 0, roots, _, _ => roots
  | layer + 1, roots, tree, index =>
      if lower : index.1 ≤ layer then
        rootsAt tree.2 ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩
      else roots

/-- Reading the final boundary recovers the specified literal root set. -/
theorem rootsAt_terminal {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots) :
    rootsAt selectors tree (terminalIndex layer) = roots := by
  cases layer with
  | zero => rfl
  | succ layer =>
      change (if lower : layer + 1 ≤ layer then _ else roots) = roots
      rw [dite_eq_right (by omega)]

/-- The actual selected molecule at a specified positive layer. -/
def pieceAt : {layer : ℕ} → {roots : Finset ℕ} → Tree selectors layer roots →
    PositiveCumulantLayerIndex layer → LabeledMolecule
  | 0, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, tree, piece =>
      if lower : piece.1 ≤ layer then
        pieceAt tree.2 ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      else ((selectors (layer + 1) roots).choose tree.1.1).1

private theorem pieceAt_qualifies :
    ∀ {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
      (piece : PositiveCumulantLayerIndex layer),
      Definition57ExactIsFRepresentativeAtRoot (layerCaps parameters piece.1) piece.1
        (rootsAt selectors tree (equation587CurrentRootIndex piece)) (pieceAt selectors tree piece)
  | 0, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, tree, piece => by
      by_cases lower : piece.1 ≤ layer
      · simp only [pieceAt, rootsAt, equation587CurrentRootIndex_value, dite_eq_left lower]
        exact pieceAt_qualifies tree.2
          ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      · have top : piece.1 = layer + 1 := by have upper := (Finset.mem_Icc.mp piece.2).2; omega
        simp only [pieceAt, rootsAt, equation587CurrentRootIndex_value, dite_eq_right lower]
        rw [top]
        exact ((selectors (layer + 1) roots).choose tree.1.1).2

private theorem pieceAt_descends :
    ∀ {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
      (piece : PositiveCumulantLayerIndex layer),
      Definition514RootDescendsIntoLabels (pieceAt selectors tree piece)
        (rootsAt selectors tree (equation587PreviousRootIndex piece))
  | 0, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, tree, piece => by
      have previousBound : piece.1 - 1 ≤ layer := by
        have bounds := Finset.mem_Icc.mp piece.2
        omega
      by_cases lower : piece.1 ≤ layer
      · simp only [pieceAt, rootsAt, equation587PreviousRootIndex_value, dite_eq_left lower, dite_eq_left previousBound]
        exact pieceAt_descends tree.2
          ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      · have previousValue : piece.1 - 1 = layer := by
          have bounds := Finset.mem_Icc.mp piece.2
          omega
        simp only [pieceAt, rootsAt, equation587PreviousRootIndex_value, dite_eq_right lower, dite_eq_left previousBound]
        have index : (⟨piece.1 - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, previousBound⟩⟩ : CumulantLayerIndex layer) =
            terminalIndex layer := Subtype.ext previousValue
        rw [index, rootsAt_terminal]
        exact (choiceLiteralEquiv (selectors (layer + 1) roots) tree.1).2.2

private def forestAt : {layer : ℕ} → {roots : Finset ℕ} → (tree : Tree selectors layer roots) →
    Equation571InitialForestSummand (rootsAt selectors tree (zeroIndex layer))
  | 0, _, tree => tree
  | _ + 1, _, tree => forestAt tree.2

private theorem forestAt_realizes :
    ∀ {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
      (_good : RealizesFirst selectors tree) (piece : PositiveCumulantLayerIndex layer)
      (_first : piece.1 = 1),
      (forestAt selectors tree).Realizes (pieceAt selectors tree piece)
  | 0, _, _, _, piece, _ => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | 1, _, tree, good, piece, first => by
      have outside : ¬ piece.1 ≤ 0 := by omega
      change tree.2.Realizes (if lower : piece.1 ≤ 0 then _ else _)
      rw [dite_eq_right outside]
      exact good
  | layer + 2, _, tree, good, piece, first => by
      have lower : piece.1 ≤ layer + 1 := by omega
      change (forestAt selectors tree.2).Realizes (if bounded : piece.1 ≤ layer + 1 then _ else _)
      rw [dite_eq_left lower]
      exact forestAt_realizes tree.2 good
        ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩ first

variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The actual original regular sequence read from EVERY original recursive
source choice. All selected molecule data and exact qualification remain. -/
def sequence (choice : SourceChoice selectors ell.1 H) :
    Equation587ExactRegularRepresentativeSequence parameters ell H where
  roots := rootsAt selectors choice.1
  pieces piece := ⟨pieceAt selectors choice.1 piece, pieceAt_qualifies selectors choice.1 piece⟩
  rootDescends piece := pieceAt_descends selectors choice.1 piece
  terminalRoot_eq := rootsAt_terminal selectors choice.1

/-- The original literal forest leaf, on the actual initial boundary of the
constructed sequence. No new forest is selected from a glued candidate. -/
def forest (choice : SourceChoice selectors ell.1 H) :
    Equation571InitialForestSummand ((sequence selectors choice).roots (equation588ZeroRootIndex ell)) :=
  forestAt selectors choice.1

/-- The original source condition gives full first-piece realization of
the SAME selected leaf forest. -/
theorem forest_realizes (choice : SourceChoice selectors ell.1 H) :
    (forest selectors choice).Realizes
      ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1 :=
  forestAt_realizes selectors choice.1 choice.2 (equation588FirstPositiveLayer ell) rfl

/-- The genuine glued exact-F root-fiber value of each original source
choice. Terminal anchoring derives its label kernel; the original terminal
cap and actual forest are retained. No source choices are identified here. -/
def glued (terminalCap : H.card ≤ parameters.A ell.1) (choice : SourceChoice selectors ell.1 H) :
    Proposition325SourceExactFRootFiber parameters ell H :=
  equation588LiteralForestRepresentativeInput_toRootFiber
    (Equation588TerminalAnchoredCanonicalWeight.anchoredInput
      (sequence selectors choice) (forest selectors choice) terminalCap (forest_realizes selectors choice))

variable (deleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
  AllODeletedCMolecule ((selectors layer roots).choose c).1.data)

private def deletionAt : {layer : ℕ} → {roots : Finset ℕ} → (tree : Tree selectors layer roots) →
    (piece : PositiveCumulantLayerIndex layer) → AllODeletedCMolecule (pieceAt selectors tree piece).data
  | 0, _, _, piece => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, roots, tree, piece => by
      by_cases lower : piece.1 ≤ layer
      · simpa only [pieceAt, dite_eq_left lower] using
          deletionAt tree.2 ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      · simpa only [pieceAt, dite_eq_right lower] using deleted (layer + 1) roots tree.1.1

variable (boundaries : ∀ roots (leaf : Equation571InitialForestSummand roots),
  leaf.Edge → InitialLinkBoundaryConvention)

private def boundaryAt : {layer : ℕ} → {roots : Finset ℕ} → (tree : Tree selectors layer roots) →
    (forestAt selectors tree).Edge → InitialLinkBoundaryConvention
  | 0, roots, tree => boundaries roots tree
  | _ + 1, _, tree => boundaryAt tree.2

/-- Read the SUPPLIED actual deletion family on the SAME selected pieces.
Existence of a family on the entire unrestricted original domain is not
inferred from this construction. -/
def deletions (choice : SourceChoice selectors ell.1 H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    AllODeletedCMolecule ((sequence selectors choice).pieces piece).1.data :=
  deletionAt selectors deleted choice.1 piece

/-- Read each original boundary convention from the SAME forest leaf. -/
def boundary (choice : SourceChoice selectors ell.1 H) :
    (forest selectors choice).Edge → InitialLinkBoundaryConvention :=
  boundaryAt selectors boundaries choice.1

private def prefixIndex {layer : ℕ} (n : ℕ) (bounded : n ≤ layer) : CumulantLayerIndex layer :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩

private def extendPhases {d : ℕ} (roots : Finset ℕ) (phases : LabelConfiguration d roots) : ℕ → PhasePoint d :=
  fun label => if belongs : label ∈ roots then phases ⟨label, belongs⟩ else 0

private theorem restrict_extend {d : ℕ} (roots : Finset ℕ) (phases : LabelConfiguration d roots) :
    (fun label : {label : ℕ // label ∈ roots} => extendPhases roots phases label.1) = phases := by
  funext label
  exact dite_eq_left label.2

private theorem castBack_heq {first second : Type} (same : first = second) (value : second) :
    HEq (Eq.mpr same value) value := by
  cases same
  rfl

private theorem liftedPrior_heq {d : ℕ} {first second : Finset ℕ} (same : first = second)
    (left right : (ℕ → PhasePoint d) → ℝ) (equal : ∀ phases, left phases = right phases) :
    HEq (fun prior : LabelConfiguration d first => left (extendPhases first prior))
      (fun prior : LabelConfiguration d second => right (extendPhases second prior)) := by
  subst second
  apply heq_of_eq
  funext prior
  exact equal _

private theorem liftedPrior_finite_heq {d : ℕ} {first second : Finset ℕ} (same : first = second)
    (left : (ℕ → PhasePoint d) → ℝ) (right : LabelConfiguration d second → ℝ)
    (equal : ∀ phases, left phases = right (fun label => phases label.1)) :
    HEq (fun prior : LabelConfiguration d first => left (extendPhases first prior)) right := by
  subst second
  apply heq_of_eq
  funext prior
  exact (equal (extendPhases first prior)).trans (congrArg right (restrict_extend first prior))

private theorem restrictedPhases_heq {d : ℕ} {first second : Finset ℕ} (same : first = second)
    (phases : ℕ → PhasePoint d) :
    HEq (fun label : {label : ℕ // label ∈ first} => phases label.1)
      (fun label : {label : ℕ // label ∈ second} => phases label.1) := by
  subst second
  rfl

open scoped NNReal

private def globalPrefix {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d) :
    (n : ℕ) → (bounded : n ≤ layer) → (ℕ → PhasePoint d) → ℝ
  | 0, _, phases =>
      Section5GeometricCSourceWeight.initialForestInput (forestAt selectors tree) epsilon fA
        (boundaryAt selectors boundaries tree) (fun label => phases label.1)
  | n + 1, bounded, phases =>
      let piece : PositiveCumulantLayerIndex layer := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
      let previous := rootsAt selectors tree (equation587PreviousRootIndex piece)
      Section5GeometricMixedSourceWeight.sourceStep (pieceAt selectors tree piece)
        (deletionAt selectors deleted tree piece) previous
        (rootsAt selectors tree (equation587CurrentRootIndex piece))
        (pieceAt_descends selectors tree piece).1 (pieceAt_qualifies selectors tree piece).1.2.2.1
        hd positive tau (fA ((n : ℝ≥0) * tau.1))
        (fun prior => globalPrefix tree hd positive tau fA n (by omega) (extendPhases previous prior))
        (fun label => phases label.1)

private theorem globalPrefix_lower {layer : ℕ} {roots : Finset ℕ}
    (tree : Tree selectors (layer + 1) roots)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (n : ℕ) (bounded : n ≤ layer) (phases : ℕ → PhasePoint d) :
    globalPrefix selectors deleted boundaries tree hd positive tau fA n (bounded.trans (Nat.le_succ layer)) phases =
      globalPrefix selectors deleted boundaries tree.2 hd positive tau fA n bounded phases := by
  induction n generalizing phases with
  | zero => rfl
  | succ n ih =>
      have previousBound : n ≤ layer := by omega
      simp only [globalPrefix, pieceAt, deletionAt, rootsAt, equation587PreviousRootIndex_value,
        equation587CurrentRootIndex_value, dite_eq_left bounded]
      congr 1
      · exact dite_eq_left bounded
      · exact castBack_heq _ _
      · exact dite_eq_left previousBound
      · exact dite_eq_left bounded
      · exact proof_irrel_heq _ _
      · exact proof_irrel_heq _ _
      · exact liftedPrior_heq (dite_eq_left previousBound) _ _ (ih previousBound)
      · exact restrictedPhases_heq (dite_eq_left bounded) phases

private theorem globalPrefix_full {layer : ℕ} {roots : Finset ℕ}
    (tree : Tree selectors layer roots)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d) (phases : ℕ → PhasePoint d) :
    globalPrefix selectors deleted boundaries tree hd positive tau fA layer le_rfl phases =
      weight selectors deleted hd positive tau fA boundaries layer roots tree (fun label => phases label.1) := by
  induction layer generalizing roots phases with
  | zero => rfl
  | succ layer ih =>
      let previous := (choiceLiteralEquiv (selectors (layer + 1) roots) tree.1).2.1
      have outside : ¬ layer + 1 ≤ layer := by omega
      have previousEq : rootsAt selectors tree (prefixIndex layer (Nat.le_succ layer)) = previous := by
        change (if lower : layer ≤ layer then rootsAt selectors tree.2 _ else roots) = previous
        exact (dite_eq_left le_rfl).trans (rootsAt_terminal selectors tree.2)
      have priorRead (priorPhases : ℕ → PhasePoint d) :
          globalPrefix selectors deleted boundaries tree hd positive tau fA layer (Nat.le_succ layer) priorPhases =
            weight selectors deleted hd positive tau fA boundaries layer previous tree.2
              (fun label => priorPhases label.1) :=
        (globalPrefix_lower selectors deleted boundaries tree hd positive tau fA layer le_rfl priorPhases).trans
          (ih tree.2 priorPhases)
      simp only [globalPrefix, weight, pieceAt, deletionAt, rootsAt,
        equation587PreviousRootIndex_value, equation587CurrentRootIndex_value, dite_eq_right outside]
      congr 1
      · exact dite_eq_right outside
      · exact castBack_heq _ _
      · exact dite_eq_right outside
      · exact proof_irrel_heq _ _
      · exact proof_irrel_heq _ _
      · exact liftedPrior_finite_heq previousEq _ _ priorRead
      · exact restrictedPhases_heq (dite_eq_right outside) phases

private theorem iterated_eq_global (choice : SourceChoice selectors ell.1 H)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (n : ℕ) (bounded : n ≤ ell.1) (phases : ℕ → PhasePoint d) :
    Section5GeometricMixedSourceWeight.iteratedSourceWeight (sequence selectors choice)
        (deletions selectors deleted choice) hd positive tau fA (forest selectors choice)
        (boundary selectors boundaries choice) false n bounded (fun label => phases label.1) =
      globalPrefix selectors deleted boundaries choice.1 hd positive tau fA n bounded phases := by
  induction n generalizing phases with
  | zero => rfl
  | succ n ih =>
      let piece : PositiveCumulantLayerIndex ell.1 := ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
      let source := sequence selectors choice
      let previous := source.roots (equation587PreviousRootIndex piece)
      let priorWeight : LabelConfiguration d previous → ℝ :=
        Section5GeometricMixedSourceWeight.iteratedSourceWeight source (deletions selectors deleted choice)
          hd positive tau fA (forest selectors choice) (boundary selectors boundaries choice) false n (by omega)
      let step := fun prior : LabelConfiguration d previous → ℝ =>
        Section5GeometricMixedSourceWeight.sourceStep (source.pieces piece).1
          (deletions selectors deleted choice piece) previous (source.roots (equation587CurrentRootIndex piece))
          (source.previousRoot_subset_labelSet piece) (source.piece_rootLabelSet_eq piece)
          hd positive tau (fA ((n : ℝ≥0) * tau.1)) prior (fun label => phases label.1)
      simp only [Section5GeometricMixedSourceWeight.iteratedSourceWeight, Bool.false_eq_true, ite_false, globalPrefix]
      change step priorWeight = step (fun prior =>
        globalPrefix selectors deleted boundaries choice.1 hd positive tau fA n (by omega)
          (extendPhases previous prior))
      apply congrArg step
      funext prior
      have existing := ih (by omega) (extendPhases previous prior)
      exact (congrArg priorWeight (restrict_extend previous prior)).symm.trans existing

/-- The finite original source choice has EXACTLY its constructed regular
sequence's existing complete nested weight on the original terminal H.
The actual supplied deletion family and leaf boundary conventions are read
back unchanged. This does not establish existence of a deletion family on
the unrestricted original domain, recursive section independence, or a
unit weighted contribution for the glued fiber. -/
theorem weight_readback (choice : SourceChoice selectors ell.1 H)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d) (phases : LabelConfiguration d H) :
    weight selectors deleted hd positive tau fA boundaries ell.1 H choice.1 phases =
      Section5GeometricMixedSourceWeight.iteratedSourceWeight (sequence selectors choice)
        (deletions selectors deleted choice) hd positive tau fA (forest selectors choice)
        (boundary selectors boundaries choice) false ell.1 le_rfl
        (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (sequence selectors choice) phases) := by
  let source := sequence selectors choice
  have terminalRead :
      (fun label : {label : ℕ // label ∈ source.roots (equation587TerminalRootIndex ell)} =>
        extendPhases H phases label.1) =
      Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration source phases := by
    funext label
    have belongs : label.1 ∈ H :=
      Eq.mp (congrArg (fun carrier : Finset ℕ => label.1 ∈ carrier) source.terminalRoot_eq) label.2
    exact dite_eq_left belongs
  have joined := (iterated_eq_global selectors deleted boundaries choice hd positive tau fA ell.1 le_rfl
    (extendPhases H phases)).trans
      (globalPrefix_full selectors deleted boundaries choice.1 hd positive tau fA (extendPhases H phases))
  have rightEq := congrArg (weight selectors deleted hd positive tau fA boundaries ell.1 H choice.1)
    (restrict_extend H phases)
  have leftEq := congrArg
    (Section5GeometricMixedSourceWeight.iteratedSourceWeight source (deletions selectors deleted choice)
      hd positive tau fA (forest selectors choice) (boundary selectors boundaries choice) false ell.1 le_rfl)
    terminalRead
  exact rightEq.symm.trans (joined.symm.trans leftEq)

end
end Boltzmann.HardSphere.Equation587OriginalRecursiveRealization
