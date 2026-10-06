module

public import Boltzmann.HardSphere.Section5GeometricSupportAssembly
public import Boltzmann.Molecule.Definition73PhysicalInitialLabeledUniqueness
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore

/-!
# Original clock readback on simultaneous geometric source and whole supports

The constructed whole reduction is compared with any actual whole
reduction at the same original physical input and actual labeling.
Original physical-initial uniqueness identifies the complete absolute
state, and hence every original source atom clock. This is a comparison
on simultaneous supports; no missing support direction is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportClockReadback
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricSupportAssembly
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- On one original-initial conull set, actual reductions on the genuine
geometric piece trajectories have exactly the corresponding clocks of ANY
actual original whole reduction with that input and labeling. Every C/O
atom is retained, and the whole reduction is not a selected-flow oracle. -/
theorem ae_original_atom_clocks
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let trajectories := fun piece =>
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
          (fun particle => stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → whole.lineParticleEquiv = labels →
        ∀ reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1,
          (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) →
          ∀ piece atom, whole.absoluteClockAtomTimes (equation588CandidateRawAtom piece atom) =
            (reductions piece).absoluteClockAtomTimes atom := by
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  filter_upwards [ae_geometricStages_originalReduction sequence deleted labels pieceLabels hd positive tau,
    wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_unique_of_same_labeling
      wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau] with initial assemble unique
  dsimp only
  intro gamma whole initialized named reductions pieceNamed
  obtain ⟨assembled, actual, actualInitial, actualNamed, clocks⟩ := assemble reductions pieceNamed
  have same := unique assembled gamma actual whole actualInitial initialized (actualNamed.trans named.symm)
  have sameTimes := congrArg Prod.snd same.1
  intro piece atom
  exact (congrFun sameTimes (equation588CandidateRawAtom piece atom)).symm.trans (clocks piece atom)

/-- Actual strict completed subsets agree under the ORIGINAL piece-to-whole
atom injection and the actual absolute layer shift. All queries, including
zero and layer boundaries, use the same strict-past convention. This still
compares simultaneously supplied actual supports, not arbitrary geometric
candidate embeddings or a missing global support implication. -/
theorem ae_original_completedBefore
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let trajectories := fun piece =>
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
          (fun particle => stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → whole.lineParticleEquiv = labels →
        ∀ reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1,
          (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) →
          ∀ piece (query : ℝ≥0) atom,
            equation588CandidateRawAtom piece atom ∈
                whole.completedBefore (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) ↔
              atom ∈ (reductions piece).completedBefore query := by
  filter_upwards [ae_original_atom_clocks sequence deleted labels pieceLabels hd positive tau]
    with initial clocks
  dsimp only
  intro gamma whole initialized named reductions pieceNamed piece query atom
  have same := clocks gamma whole initialized named reductions pieceNamed piece atom
  have wholeOrigin : whole.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin,
      show (equation588CandidateMoleculeData sequence).layers.bounds.ellLo = 1 from rfl,
      Nat.cast_one, sub_self, zero_mul]
  have pieceOrigin : (reductions piece).realClockOrigin =
      (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 : ℝ≥0) := by
    unfold AssociatedTopologicalReduction.realClockOrigin
    rw [(sequence.piece_singleLayer piece).1]
    simp only [NNReal.coe_mul, NNReal.coe_natCast,
      Nat.cast_sub (Finset.mem_Icc.mp piece.2).1, Nat.cast_one]
  simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes, wholeOrigin,
    add_zero, pieceOrigin] at same
  let original : (equation588CandidateMoleculeData sequence).incidence.Atom :=
    equation588CandidateRawAtom piece atom
  change original ∈ whole.completedBefore (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) ↔
    atom ∈ (reductions piece).completedBefore query
  simp only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  change (whole.events.eventTime (equation588CandidateRawAtom piece atom) : ℝ) <
    (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 : ℝ≥0) ↔ _
  simp only [NNReal.coe_add, same, add_lt_add_iff_right]

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportClockReadback
