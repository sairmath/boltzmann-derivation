module

public import Boltzmann.Molecule.Cutting.Prop1218LowerPairSelection

/-!
# Actual fewest-bonds selection within the lower repair carrier

Candidates are lower atoms, but their degree and connecting ov-segment
are measured in the whole current state. The existing literal segment
constructor and the minimum of actual bond-edge counts select the pair.
Upper marked pairs are not candidates for MAINUD (4).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A legal adjacent marked pair in the current lower carrier, with
whole-state degree and intact ov-segment witnesses. -/
def proposition1218LowerLayerMarkedPair (M : RawIncidence)
    (S L : Finset M.Atom) (a b : M.Atom) : Prop :=
  a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ M.proposition1218OvAdjacentIn S a b ∧
    M.degreeIn S a = 3 ∧ M.degreeIn S b = 3

/-- Choose among lower marked pairs using the fewest actual original
bond edges in their connecting ov-segments, as prescribed by (4). -/
theorem p1218_lowerLayer_minimal_pair_exists
    (path : M.LinePathWellFormed) {S L : Finset M.Atom}
    (available : ∃ a b, M.proposition1218LowerLayerMarkedPair S L a b) :
    ∃ (a b : M.Atom) (segment : M.OvSegment),
      M.proposition1218LowerLayerMarkedPair S L a b ∧
      M.proposition1218LowerPairSegment S a b segment ∧
      ∀ (x y : M.Atom) (other : M.OvSegment),
        M.proposition1218LowerLayerMarkedPair S L x y →
        M.proposition1218LowerPairSegment S x y other →
        segment.edges.countP (fun e => decide (M.edgeForm e = .bond)) ≤
          other.edges.countP (fun e => decide (M.edgeForm e = .bond)) := by
  classical
  let candidate (n : ℕ) : Prop := ∃ (a b : M.Atom) (segment : M.OvSegment),
    M.proposition1218LowerLayerMarkedPair S L a b ∧ M.proposition1218LowerPairSegment S a b segment ∧
      segment.edges.countP (fun e => decide (M.edgeForm e = .bond)) = n
  have existsCandidate : ∃ n, candidate n := by
    obtain ⟨a, b, pair⟩ := available
    obtain ⟨segment, witness⟩ := p1218_lower_pair_segment_exists path pair.2.2.2.1
    exact ⟨_, a, b, segment, pair, witness, rfl⟩
  obtain ⟨a, b, segment, pair, witness, count⟩ := Nat.find_spec existsCandidate
  refine ⟨a, b, segment, pair, witness, ?_⟩
  intro x y other pairOther witnessOther
  rw [count]
  exact Nat.find_min' existsCandidate ⟨x, y, other, pairOther, witnessOther, rfl⟩

end Boltzmann.Molecule.RawIncidence
