module

public import Boltzmann.HardSphere.Section5GeometricSupportClockReadback
public import Boltzmann.Molecule.Section5LayerCutActualPast

/-!
# Actual full strict-prefix split under geometric piece/whole supports

On simultaneous original supports, all genuinely earlier layers are
completed and precisely the actual current piece's strict prefix remains.
The source-to-whole atom map is the original structural injection.
This is a physical prefix comparison, not uniqueness of arbitrary
geometric submolecule embeddings.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricCompletedSplit
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricSupportClockReadback
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem actual_completed_split
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount}
    (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau)
    (query : ℝ≥0)
    (afterLower : ((piece.1 - 1 : ℕ) : ℝ≥0) * tau < query)
    (beforeUpper : query ≤ (piece.1 : ℝ≥0) * tau)
    (localPast : AtomSubmolecule (sequence.pieces piece).1.data)
    (same : ∀ atom, equation588CandidateRawAtom piece atom ∈ whole.completedBefore query ↔ atom ∈ localPast) :
    whole.completedBefore query =
      (Finset.univ.filter (fun atom =>
        ((equation588CandidateMoleculeData sequence).layers.atomLayer atom).1 < piece.1)) ∪
      localPast.image (equation588CandidateRawAtom (sequence := sequence) piece) := by
  let data := equation588CandidateMoleculeData sequence
  let layer := equation588CandidatePieceLayer piece
  ext atom
  rw [Finset.mem_union, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rcases lt_trichotomy (data.layers.atomLayer atom).1 piece.1 with lower | equal | upper
  · have before := MoleculeData.Section5LayerCutGoverning.eventTime_lt_query_of_lower_layer
      data layer whole query afterLower lower
    have member : atom ∈ whole.completedBefore query := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using before
    exact iff_of_true member (Or.inl lower)
  · have atLayer : atom ∈ data.layers.atomsAt layer :=
      (data.layers.mem_atomsAt layer atom).mpr (Subtype.ext equal)
    obtain ⟨original, originalName⟩ :=
      (equation588PieceAtomEquivCandidateAtomsAt sequence piece).surjective ⟨atom, atLayer⟩
    have named : equation588CandidateRawAtom piece original = atom := congrArg Subtype.val originalName
    have notLower : ¬ (data.layers.atomLayer atom).1 < piece.1 := by omega
    constructor
    · intro before
      exact Or.inr (Finset.mem_image.mpr ⟨original, (same original).mp (named.symm ▸ before), named⟩)
    · rintro (lower | image)
      · exact False.elim (notLower lower)
      · obtain ⟨original, before, named⟩ := Finset.mem_image.mp image
        exact named ▸ (same original).mpr before
  · have upperBound : query ≤ ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau := by
      have positive := (Finset.mem_Icc.mp piece.2).1
      simpa only [show data.layers.bounds.ellLo = 1 from rfl,
        show layer.1 = piece.1 from rfl, Nat.sub_add_cancel positive] using beforeUpper
    have after := MoleculeData.Section5LayerCutGoverning.query_le_eventTime_of_upper_layer
      data layer whole query upperBound upper
    have notPast : atom ∉ whole.completedBefore query := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using not_lt.mpr after
    apply iff_of_false notPast
    rintro (lower | image)
    · exact (not_lt_of_gt upper) lower
    · obtain ⟨original, _member, named⟩ := Finset.mem_image.mp image
      have atLayer : equation588CandidateRawAtom piece original ∈ data.layers.atomsAt layer :=
        (equation588PieceAtomEquivCandidateAtomsAt sequence piece original).2
      have sameLayer := congrArg Subtype.val ((data.layers.mem_atomsAt layer _).mp atLayer)
      rw [named] at sameLayer
      exact (ne_of_gt upper) sameLayer

/-- The actual original whole strict prefix splits into EVERY lower-layer
atom and exactly the named geometric piece prefix throughout its positive
closed layer interval. No descendant-closure premise is added to arbitrary
geometric witnesses. -/
theorem ae_original_completedBefore_split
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
          ∀ piece (query : ℝ≥0), 0 < query → query ≤ tau.1 →
            whole.completedBefore (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) =
              (Finset.univ.filter (fun atom =>
                ((equation588CandidateMoleculeData sequence).layers.atomLayer atom).1 < piece.1)) ∪
              ((reductions piece).completedBefore query).image
                (equation588CandidateRawAtom (sequence := sequence) piece) := by
  filter_upwards [ae_original_completedBefore sequence deleted labels pieceLabels hd positive tau]
    with initial same
  dsimp only
  intro gamma whole initialized named reductions pieceNamed piece query queryPositive bounded
  apply actual_completed_split sequence piece whole
    (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
  · exact lt_add_of_pos_left _ queryPositive
  · have piecePositive := (Finset.mem_Icc.mp piece.2).1
    calc
      query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 ≤
          tau.1 + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 := by gcongr
      _ = ((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (piece.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel piecePositive]
  · exact same gamma whole initialized named reductions pieceNamed piece query

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricCompletedSplit
