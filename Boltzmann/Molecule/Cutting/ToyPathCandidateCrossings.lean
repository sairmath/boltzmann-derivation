module

public import Boltzmann.Molecule.Cutting.ToyPathCandidate
public import Boltzmann.Molecule.Cutting.ToyLayerBottomTransport
public import Boltzmann.HardSphere.Equation588CandidateLayerIncidenceEquiv
public import Boltzmann.HardSphere.Equation588CandidateParticleCaps

/-!
# Literal crossing carriers of the two-layer path candidate

The native source-root/candidate-crossing equivalence gives the exact two
crossing counts. Every bottom crossing retains its original lower root's
connection to another distinct root in the same original component. The
native layer-incidence bridge lifts that connection to the actual half-open
slab `[1,2)`, so all bottom crossings belong to the original v-star carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

/-- Every original candidate line is the image of an actual first-piece
root. Terminal ownership and the literal common source labels provide the
preimage, and the inherited labeling identifies its original pushout owner. -/
theorem candidate_bottom_crossings_eq_univ :
    (candidate parameters hL m hcap₁ hcap₂).data.layers.linesCrossingAt
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom = Finset.univ := by
  let seq := sequence parameters hL m hcap₁ hcap₂
  let first := equation588FirstPositiveLayer (terminalLayer parameters hL)
  let terminal := equation587TerminalPositiveLayer (terminalLayer parameters hL)
  ext line
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨upper, hupper⟩ := toy_equation588PushoutLine_exists_terminal_of_nonterminal_roots
    seq (sequence_nonterminal_allroot parameters hL m hcap₁ hcap₂)
    ((equation588PushoutLineEquivIdentity seq).symm line)
  have hupperName : equation588PieceLineToCandidateRaw seq terminal upper = line := by
    unfold equation588PieceLineToCandidateRaw
    rw [hupper]
    exact (equation588PushoutLineEquivIdentity seq).apply_symm_apply line
  have hlabel : (seq.pieces terminal).1.labels upper ∈ (seq.pieces first).1.labels.labelSet := by
    have hmem := ((seq.pieces terminal).1.labels.mem_labelSet _).mpr ⟨upper, rfl⟩
    change (ToyPathLocal.upper m 2 {1}).labels upper ∈
      (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).labels.labelSet
    rw [ToyPathLocal.lower_labelSet]
    change (ToyPathLocal.upper m 2 {1}).labels upper ∈
      (ToyPathLocal.upper m 2 {1}).labels.labelSet at hmem
    rwa [ToyPathLocal.upper_labelSet] at hmem
  obtain ⟨lower, hlower⟩ := ((seq.pieces first).1.labels.mem_labelSet _).mp hlabel
  have hlowerLabel : (candidate parameters hL m hcap₁ hcap₂).labels
      (equation588PieceLineToCandidateRaw seq first lower) = (seq.pieces first).1.labels lower :=
    equation588CandidateLineLabeling_mk seq (inheritedLabelKernel parameters hL m hcap₁ hcap₂)
      ⟨first, lower⟩
  have hupperLabel : (candidate parameters hL m hcap₁ hcap₂).labels
      (equation588PieceLineToCandidateRaw seq terminal upper) = (seq.pieces terminal).1.labels upper :=
    equation588CandidateLineLabeling_mk seq (inheritedLabelKernel parameters hL m hcap₁ hcap₂)
      ⟨terminal, upper⟩
  have hlowerName : equation588PieceLineToCandidateRaw seq first lower = line := by
    rw [← hupperName]
    apply (candidate parameters hL m hcap₁ hcap₂).labels.injective
    exact hlowerLabel.trans (hlower.trans hupperLabel.symm)
  rw [← hlowerName]
  apply ((candidate parameters hL m hcap₁ hcap₂).data.layers.mem_linesCrossingAt _ _).mpr
  exact (equation588PieceLineToCandidateRaw_crosses_iff_isRoot seq first lower).mpr
    (ToyPathLocal.lower_all_roots m 1 lower)

/-- The literal first-layer crossing count includes both isolated lower roots. -/
theorem candidate_crossingCount_bottom :
    (candidate parameters hL m hcap₁ hcap₂).data.layers.toyCrossingCount
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom = 2 * m + 4 := by
  change ((equation588CandidateLayerData (sequence parameters hL m hcap₁ hcap₂)).linesCrossingAt
    (equation588CandidatePieceLayer
      (equation588FirstPositiveLayer (terminalLayer parameters hL)))).card = _
  rw [equation588Candidate_crossingCard_eq_sourceRootSetCard]
  change (Finset.Icc 1 (2 * m + 4)).card = 2 * m + 4
  simp

/-- The terminal core root and two actual empty-tail roots give exactly three crossings. -/
theorem candidate_crossingCount_top :
    (candidate parameters hL m hcap₁ hcap₂).data.layers.toyCrossingCount
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.top = 3 := by
  change ((equation588CandidateLayerData (sequence parameters hL m hcap₁ hcap₂)).linesCrossingAt
    (equation588CandidatePieceLayer
      (equation587TerminalPositiveLayer (terminalLayer parameters hL)))).card = _
  rw [equation588Candidate_crossingCard_eq_sourceRootSetCard]
  exact terminalRoots_card m

/-- The half-open interval used by v-star is exactly the actual bottom atom layer. -/
theorem candidate_connectionAtoms_eq_bottom :
    (candidate parameters hL m hcap₁ hcap₂).data.layers.toyConnectionAtoms
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.top =
    (candidate parameters hL m hcap₁ hcap₂).data.layers.atomsAt
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom := by
  ext atom
  rw [LayerData.mem_toyConnectionAtoms, LayerData.mem_atomsAt]
  change (1 ≤ _ ∧ _ < 2) ↔ _ = _
  constructor
  · intro h
    apply Subtype.ext
    change _ = 1
    omega
  · intro h
    rw [h]
    exact ⟨le_rfl, by change 1 < 2; decide⟩

/-- Every original bottom crossing is counted because its actual lower
root meets another distinct actual lower root, including the isolated pair. -/
theorem candidate_connectedCrossings_eq_bottom
    (orientation : (candidate parameters hL m hcap₁ hcap₂).data.incidence.BondOrientationWellFormed) :
    (candidate parameters hL m hcap₁ hcap₂).data.layers.toyConnectedCrossings orientation
      ((candidate parameters hL m hcap₁ hcap₂).data.layers.toyConnectionAtoms
        (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom
        (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.top)
      ((candidate parameters hL m hcap₁ hcap₂).data.layers.linesCrossingAt
        (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom) =
    (candidate parameters hL m hcap₁ hcap₂).data.layers.linesCrossingAt
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom := by
  let seq := sequence parameters hL m hcap₁ hcap₂
  let first := equation588FirstPositiveLayer (terminalLayer parameters hL)
  ext line
  rw [LayerData.mem_toyConnectedCrossings]
  refine ⟨And.left, fun hline => ⟨hline, ?_⟩⟩
  let source := (equation588RootLineEquivCandidateLinesCrossingAt seq first).symm ⟨line, hline⟩
  have hname : equation588PieceLineToCandidateRaw seq first source.1 = line :=
    congrArg Subtype.val ((equation588RootLineEquivCandidateLinesCrossingAt seq first).apply_symm_apply
      ⟨line, hline⟩)
  have hsource : source.1 ∈ (seq.pieces first).1.data.layers.rootLines :=
    ((seq.pieces first).1.data.layers.mem_rootLines source.1).mpr source.2
  have hdescent := (seq.rootDescends first).2 source.1 hsource
  rcases hdescent with ⟨other, hother, hne, hconn⟩ | ⟨other, hmem, _⟩
  · rw [← hname]
    apply LayerData.toyCrossingConnected_of_linesConnectedVia _ orientation _ _
      (second := equation588PieceLineToCandidateRaw seq first other)
    · apply ((candidate parameters hL m hcap₁ hcap₂).data.layers.mem_linesCrossingAt _ _).mpr
      exact (equation588PieceLineToCandidateRaw_crosses_iff_isRoot seq first other).mpr
        (((seq.pieces first).1.data.layers.mem_rootLines other).mp hother)
    · exact fun heq => hne (equation588PieceLineToCandidateRaw_injective seq first heq)
    · rw [candidate_connectionAtoms_eq_bottom]
      apply (equation588LinesConnectedVia_iff seq first source.1 other).mpr
      rwa [definition57320_atomsAt_top_eq_atomFinset (equation588Piece_singleLayerAt seq first)]
  · have hlabel := ((seq.pieces first).1.labels.mem_linesLabeledBy _ other).mp hmem
    change (seq.pieces first).1.labels other ∈ (∅ : Finset ℕ) at hlabel
    exact (Finset.notMem_empty _ hlabel).elim

/-- The exact Definition-11.23 bottom v-star count, with original arguments
`upperPrevious=1`, `upper=2`, and `lower=1`. -/
theorem candidate_connectionCount_bottom
    (orientation : (candidate parameters hL m hcap₁ hcap₂).data.incidence.BondOrientationWellFormed) :
    (candidate parameters hL m hcap₁ hcap₂).data.layers.toyConnectionCount orientation
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.top
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom = 2 * m + 4 := by
  unfold LayerData.toyConnectionCount
  rw [candidate_connectedCrossings_eq_bottom]
  exact candidate_crossingCount_bottom parameters hL m hcap₁ hcap₂

end

end Boltzmann.Molecule.ToyPathSequence
