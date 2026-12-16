module

public import Boltzmann.Molecule.Cutting.ToyPathCandidate
public import Boltzmann.Molecule.Cutting.ToyPathCandidateForest

/-!
# Concrete structural facts of the native two-piece path candidate

The same two exact source pieces and the same parameter caps give the
literal original carrier counts, labels, full C-structure, and every
single-layer bond forest. The line-label statement uses the actual terminal
occurrence equivalence. No physical input or additional cap is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

private theorem localPiece_C (m : ℕ) (k : PositiveCumulantLayerIndex 2) :
    (localPiece m k).data.incidence.IsCMolecule := by
  by_cases hone : k.1 = 1
  · simpa only [localPiece, ite_eq_left hone] using
      ToyPathLocal.lower_C m k.1 (Finset.Icc 1 (2 * m + 2))
  · simpa only [localPiece, ite_eq_right hone] using ToyPathLocal.upper_C m k.1 {1}

private theorem localPiece_full (m : ℕ) (k : PositiveCumulantLayerIndex 2) :
    (localPiece m k).data.incidence.IsFull := by
  by_cases hone : k.1 = 1
  · simpa only [localPiece, ite_eq_left hone] using
      ToyPathLocal.lower_full m k.1 (Finset.Icc 1 (2 * m + 2))
  · simpa only [localPiece, ite_eq_right hone] using ToyPathLocal.upper_full m k.1 {1}

private theorem localPiece_forest (m : ℕ) (k : PositiveCumulantLayerIndex 2) :
    ((localPiece m k).data.incidence.inducedBondMultigraph
      (localPiece m k).wellFormed.linePathWellFormed.bondOrientation
      (localPiece m k).data.incidence.atomFinset).IsForest := by
  by_cases hone : k.1 = 1
  · have heq : localPiece m k =
        ToyPathLocal.lower m k.1 (Finset.Icc 1 (2 * m + 2)) := ite_eq_left hone
    rw [heq]
    exact ToyPathLocal.lower_forest m k.1 (Finset.Icc 1 (2 * m + 2))
  · have heq : localPiece m k = ToyPathLocal.upper m k.1 {1} := ite_eq_right hone
    rw [heq]
    exact ToyPathLocal.upper_forest m k.1 {1}

private theorem sum_two (f : PositiveCumulantLayerIndex 2 → ℕ) :
    ∑ k, f k = f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  classical
  have huniv : (Finset.univ : Finset (PositiveCumulantLayerIndex 2)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext k
    have hk := Finset.mem_Icc.mp k.2
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (show k.1 = 1 ∨ k.1 = 2 by omega) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rw [huniv]
  simp

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

/-- The original full source edge slots give the actual full candidate. -/
theorem candidate_full : (candidate parameters hL m hcap₁ hcap₂).data.incidence.IsFull :=
  toy_equation588Candidate_isFull (sequence parameters hL m hcap₁ hcap₂)
    (localPiece_full m)

/-- Every actual candidate atom is one original source C-atom. -/
theorem candidate_C : (candidate parameters hL m hcap₁ hcap₂).data.incidence.IsCMolecule :=
  toy_equation588Candidate_isCMolecule (sequence parameters hL m hcap₁ hcap₂)
    (localPiece_C m)

/-- The lower and upper tagged atom carriers have their literal total size. -/
theorem candidate_atomCount :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.atomCount = 4 * m + 3 := by
  rw [show (candidate parameters hL m hcap₁ hcap₂).data.incidence =
    equation588CandidateRawIncidence (sequence parameters hL m hcap₁ hcap₂) from rfl,
    toy_equation588Candidate_atomCount]
  change (∑ k : PositiveCumulantLayerIndex 2, (localPiece m k).data.incidence.atomCount) = _
  rw [sum_two]
  change (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.atomCount +
    (ToyPathLocal.upper m 2 {1}).data.incidence.atomCount = _
  rw [(ToyPathLocal.lower_counts m 1 _).1, (ToyPathLocal.upper_counts m 2 _).1]
  omega

/-- No port is lost in the actual tagged source-port carrier. -/
theorem candidate_portCount :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.portCount = 16 * m + 12 := by
  rw [show (candidate parameters hL m hcap₁ hcap₂).data.incidence =
    equation588CandidateRawIncidence (sequence parameters hL m hcap₁ hcap₂) from rfl,
    toy_equation588Candidate_portCount]
  change (∑ k : PositiveCumulantLayerIndex 2, (localPiece m k).data.incidence.portCount) = _
  rw [sum_two]
  change (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.portCount +
    (ToyPathLocal.upper m 2 {1}).data.incidence.portCount = _
  rw [(ToyPathLocal.lower_counts m 1 _).2.1, (ToyPathLocal.upper_counts m 2 _).2.1]
  omega

/-- All original candidate lines are the actual terminal occurrences. -/
theorem candidate_lineCount :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.lineCount = 2 * m + 4 := by
  change (equation588CandidateRawIncidence
    (sequence parameters hL m hcap₁ hcap₂)).lineCount = _
  rw [toy_equation588Candidate_lineCount_of_nonterminal_roots _
    (sequence_nonterminal_allroot parameters hL m hcap₁ hcap₂)]
  exact (ToyPathLocal.upper_counts m 2 {1}).2.2.2.1

/-- The native first-piece link equivalence leaves the actual link carrier empty. -/
theorem candidate_linkCount :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.linkCount = 0 := by
  change (equation588CandidateRawIncidence
    (sequence parameters hL m hcap₁ hcap₂)).linkCount = _
  rw [toy_equation588Candidate_linkCount]
  exact ToyPathLocal.lower_zero_links m 1 (Finset.Icc 1 (2 * m + 2))

/-- The label set is transported by the literal terminal occurrence map,
including the two original empty-tail labels. -/
theorem candidate_labelSet :
    (candidate parameters hL m hcap₁ hcap₂).labels.labelSet = Finset.Icc 1 (2 * m + 4) := by
  classical
  let seq := sequence parameters hL m hcap₁ hcap₂
  let terminal := equation587TerminalPositiveLayer (terminalLayer parameters hL)
  let terminalEquiv := (toy_equation588TerminalLineEquiv_of_nonterminal_roots seq
    (sequence_nonterminal_allroot parameters hL m hcap₁ hcap₂)).trans
      (equation588PushoutLineEquivIdentity seq)
  have hnaming (line : (seq.pieces terminal).1.data.incidence.Line) :
      (candidate parameters hL m hcap₁ hcap₂).labels (terminalEquiv line) =
        (seq.pieces terminal).1.labels line :=
    equation588CandidateLineLabeling_mk seq
      (inheritedLabelKernel parameters hL m hcap₁ hcap₂) ⟨terminal, line⟩
  have hsets : (candidate parameters hL m hcap₁ hcap₂).labels.labelSet =
      (seq.pieces terminal).1.labels.labelSet := by
    ext label
    rw [(candidate parameters hL m hcap₁ hcap₂).labels.mem_labelSet,
      (seq.pieces terminal).1.labels.mem_labelSet]
    constructor
    · rintro ⟨line, hlabel⟩
      obtain ⟨source, rfl⟩ := terminalEquiv.surjective line
      exact ⟨source, (hnaming source).symm.trans hlabel⟩
    · rintro ⟨source, hlabel⟩
      exact ⟨terminalEquiv source, (hnaming source).trans hlabel⟩
  rw [hsets]
  exact ToyPathLocal.upper_labelSet m 2 {1}

/-- The same terminal root-label carrier has exactly three elements. -/
theorem candidate_rootLabelSet_card :
    ((candidate parameters hL m hcap₁ hcap₂).labels.rootLabelSet
      (candidate parameters hL m hcap₁ hcap₂).data.layers).card = 3 := by
  rw [candidate_rootLabelSet, terminalRoots_card]

/-- Each actual layer is a bond forest by the original source-piece graph
isomorphism. The candidate orientation is arbitrary and no total-rank
identity is used to infer this pointwise statement. -/
theorem candidate_layer_forest
    (orientation : (candidate parameters hL m hcap₁ hcap₂).data.incidence.BondOrientationWellFormed)
    (layer : AtomLayer (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds) :
    ((candidate parameters hL m hcap₁ hcap₂).data.incidence.inducedBondMultigraph orientation
      ((candidate parameters hL m hcap₁ hcap₂).data.layers.atomsAt layer)).IsForest :=
  toy_equation588Candidate_layer_forest (sequence parameters hL m hcap₁ hcap₂)
    (localPiece_C m)
    (fun k => (localPiece m k).wellFormed.linePathWellFormed.bondOrientation)
    (localPiece_forest m) orientation layer

end
end Boltzmann.Molecule.ToyPathSequence
