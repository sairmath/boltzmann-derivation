module

public import Boltzmann.HardSphere.Section5GeometricFlowInjection
public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv
public import Boltzmann.Molecule.Section5ActualLifespanShears

/-!
# Original ordered stages with genuine geometric mixed source flows

Each original source piece updates its complete actual particle embedding
with Definition 3.17 geometric dynamics. The prefix starts with the
original T1. Actual adjacent root interfaces match pointwise, including
exceptional fallback inputs. No global composition or support identity
is presumed by these definitions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSourceStages
open Classical Boltzmann.Molecule MeasureTheory
open Definition322323GeometricDynamicsIntegral Section5GeometricFlowInjection
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def pieceAtIndex (index : Fin ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- The complete original piece embeds into the actual glued particle
carrier, with its own original mixed labeling retained. -/
def pieceEmbedding
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence) :
    Fin (sequence.pieces piece).1.data.incidence.lineCount ↪
      Fin (equation588CandidateMoleculeData sequence).incidence.lineCount :=
  ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle)), by
    intro first second equal
    exact pieceLabels.symm.injective
      (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal))⟩

/-- The actual geometric flow updates precisely the complete original
piece embedding, leaving every other glued particle fixed. -/
def pieceFlow
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount →
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount :=
  injectedFlow deleted pieceLabels hd positive tau tau.1 (pieceEmbedding sequence piece labels pieceLabels)

/-- The update reads back the SAME genuine geometric trajectory on every
original physical piece line. -/
theorem pieceFlow_on_line
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    pieceFlow sequence piece deleted labels pieceLabels hd positive tau phases
        (labels (equation588PieceLineToCandidateRaw sequence piece line)) =
      geometricAllOTrajectory deleted pieceLabels hd positive tau
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm p))))
        tau.1 (pieceLabels line) := by
  have result := injectedFlow_on deleted pieceLabels hd positive tau tau.1
    (pieceEmbedding sequence piece labels pieceLabels) phases (pieceLabels line)
  simpa only [pieceFlow, pieceEmbedding, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply] using result

/-- The actual first `count` original source-piece GEOMETRIC updates after
original T1, on the complete original particle configuration. -/
def stage
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (count : ℕ) (bounded : count ≤ ell.1)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount :=
  (List.ofFn (fun index : Fin count =>
    pieceFlow sequence (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)
      (deleted (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) labels
      (pieceLabels (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) hd positive tau)).foldl
    (fun phases flow => flow phases)
    (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)

private theorem stage_step
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (count : ℕ) (bounded : count < ell.1)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    stage sequence deleted labels pieceLabels hd positive tau (count + 1) (by omega) initial =
      pieceFlow sequence (pieceAtIndex ⟨count, bounded⟩) (deleted (pieceAtIndex ⟨count, bounded⟩))
        labels (pieceLabels (pieceAtIndex ⟨count, bounded⟩)) hd positive tau
        (stage sequence deleted labels pieceLabels hd positive tau count bounded.le initial) := by
  unfold stage
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

/-- The literal ordered prefix states supply the adjacent physical endpoint
matching on every true original root interface. No reduction or phase
matching premise is needed for this flow identity. -/
theorem adjacent_matching
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    let flow := fun piece =>
      geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
        (fun particle =>
          stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece
              ((pieceLabels piece).symm particle))))
    ∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (line : RootLine (sequence.pieces current).1.data.layers),
      flow next 0 ((pieceLabels next) (sequence.interfaceLineEquiv current next adjacent line).1) =
      flow current tau.1 ((pieceLabels current) line.1) := by
  dsimp only
  intro current next adjacent line
  rw [geometricAllOTrajectory_zero]
  simp only [Equiv.symm_apply_apply]
  have nextIndex : next.1 - 1 = current.1 := by omega
  simp only [nextIndex]
  have lineName : equation588PieceLineToCandidateRaw sequence current line.1 =
      equation588PieceLineToCandidateRaw sequence next (sequence.interfaceLineEquiv current next adjacent line).1 :=
    congrArg (equation588PushoutLineEquivIdentity sequence)
      (equation588PushoutLineMk_interface_eq sequence current next adjacent line)
  rw [← lineName]
  have positiveCurrent := (Finset.mem_Icc.mp current.2).1
  have bounded : current.1 - 1 < ell.1 := by have h := (Finset.mem_Icc.mp current.2).2; omega
  have indexName : pieceAtIndex ⟨current.1 - 1, bounded⟩ = current := by
    apply Subtype.ext
    exact Nat.sub_add_cancel positiveCurrent
  have step := stage_step sequence deleted labels pieceLabels hd positive tau (current.1 - 1) bounded initial
  erw [indexName] at step
  have stageName : stage sequence deleted labels pieceLabels hd positive tau
      (current.1 - 1 + 1) (by omega) initial =
      stage sequence deleted labels pieceLabels hd positive tau
        current.1 (Finset.mem_Icc.mp current.2).2 initial := by
    congr 1
    exact Nat.sub_add_cancel positiveCurrent
  rw [stageName] at step
  rw [step]
  exact pieceFlow_on_line sequence current (deleted current) labels (pieceLabels current) hd positive tau _ line.1

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSourceStages
