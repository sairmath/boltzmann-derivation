module

public import Boltzmann.Molecule.Cutting.ToyPolygonEventPairs

/-!
# Prototype: actual unordered-pair coverage of the four polygon groups

This temporary module constructs each inverse atom index from an actual
label in an explicit block. Coverage and uniqueness use the original label
formulas and pointwise inverse identities, not equal cardinalities. No
incoming velocity or physical-rank assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- The actual first label lies in the explicit original-label block of
the chosen group. -/
theorem toyPolygonPairFirst_mem_block (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) (hparity : atom.val % 2 = group.val % 2) :
    (group.val + 1) / 2 ≤ (toyPolygonPairFirst m group atom).val ∧
      (toyPolygonPairFirst m group atom).val ≤ m + group.val / 2 := by
  have hfirst := toyPolygonPairFirst_add_half m group atom
  have ha := atom.isLt
  have hg := group.isLt
  omega

/-- The actual second label is outside the first-label block, including
the original modular wrap at zero. -/
theorem toyPolygonPairSecond_not_mem_block (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) (hparity : atom.val % 2 = group.val % 2) :
    ¬ ((group.val + 1) / 2 ≤ (toyPolygonPairSecond m group atom).val ∧
      (toyPolygonPairSecond m group atom).val ≤ m + group.val / 2) := by
  have ha := atom.isLt
  have hg := group.isLt
  change ¬ ((group.val + 1) / 2 ≤
      (m + 1 + (group.val + 1) / 2 + atom.val / 2) % (2 * m + 2) ∧
    (m + 1 + (group.val + 1) / 2 + atom.val / 2) % (2 * m + 2) ≤ m + group.val / 2)
  by_cases hsmall : m + 1 + (group.val + 1) / 2 + atom.val / 2 < 2 * m + 2
  · rw [Nat.mod_eq_of_lt hsmall]
    omega
  · have hwrap : m + 1 + (group.val + 1) / 2 + atom.val / 2 = 2 * m + 2 := by omega
    rw [hwrap, Nat.mod_self]
    omega

private theorem toy_pair_sum_cases (m : ℕ) (hm : 2 ≤ m) (group : Fin 4)
    (first second : Fin (2 * m + 2))
    (hsum : (first.val + second.val) % (2 * m + 2) =
      (group.val + (2 * m + 2) - 1) % (2 * m + 2)) :
    first.val + second.val + 1 = group.val ∨
      first.val + second.val + 1 = 2 * m + 2 + group.val := by
  have hg := group.isLt
  have hi := first.isLt
  have hj := second.isLt
  have hnext := congrArg (fun n => (n + 1) % (2 * m + 2)) hsum
  simp only [Nat.mod_add_mod] at hnext
  have hright : group.val + (2 * m + 2) - 1 + 1 = group.val + (2 * m + 2) := by omega
  rw [hright, Nat.add_mod_right, Nat.mod_eq_of_lt (show group.val < 2 * m + 2 by omega)] at hnext
  by_cases hsmall : first.val + second.val + 1 < 2 * m + 2
  · rw [Nat.mod_eq_of_lt hsmall] at hnext
    exact .inl hnext
  · have hlarge : 2 * m + 2 ≤ first.val + second.val + 1 := by omega
    rw [Nat.mod_eq_sub_mod hlarge,
      Nat.mod_eq_of_lt (show first.val + second.val + 1 - (2 * m + 2) < 2 * m + 2 by omega)] at hnext
    right
    omega

/-- An actual label in the group's first-label block and the original
pair-sum residue determine a unique native atom. The witness is explicitly
`2*(m+group/2-first)+group%2`. -/
theorem toyPolygonPair_unique_of_first_mem_block
    (m : ℕ) (hm : 2 ≤ m) (group : Fin 4) (first second : Fin (2 * m + 2))
    (hfirst : (group.val + 1) / 2 ≤ first.val ∧ first.val ≤ m + group.val / 2)
    (hsum : (first.val + second.val) % (2 * m + 2) =
      (group.val + (2 * m + 2) - 1) % (2 * m + 2)) :
    ∃! atom : Fin (2 * m + 1), atom.val % 2 = group.val % 2 ∧
      toyPolygonPairFirst m group atom = first ∧ toyPolygonPairSecond m group atom = second := by
  have hg := group.isLt
  let atom : Fin (2 * m + 1) :=
    ⟨2 * (m + group.val / 2 - first.val) + group.val % 2, by omega⟩
  have hparity : atom.val % 2 = group.val % 2 := by dsimp [atom]; omega
  have hfirstEq : toyPolygonPairFirst m group atom = first := by
    apply Fin.ext
    dsimp [toyPolygonPairFirst, atom]
    omega
  have hsecondEq : toyPolygonPairSecond m group atom = second := by
    have hnamed := toyPolygonPair_sum_mod m group atom
    rw [hfirstEq] at hnamed
    have hcases := toy_pair_sum_cases m hm group first second hsum
    have hnamedCases := toy_pair_sum_cases m hm group first
      (toyPolygonPairSecond m group atom) hnamed
    have hnamedNot := toyPolygonPairSecond_not_mem_block m group atom hparity
    have hi := first.isLt
    have hj := second.isLt
    have hn := (toyPolygonPairSecond m group atom).isLt
    apply Fin.ext
    omega
  refine ⟨atom, ⟨hparity, hfirstEq, hsecondEq⟩, ?_⟩
  intro other hother
  have hrecover := toyPolygonPair_recover_atom m group other hother.1
  rw [hother.2.1] at hrecover
  apply Fin.ext
  exact hrecover.symm

/-- Every distinct unordered original pair has this group's residue
exactly when it is the explicit pair of a unique same-parity native atom.
Both possible original-label orientations remain visible. -/
theorem toyPolygonPair_group_iff_existsUnique
    (m : ℕ) (hm : 2 ≤ m) (group : Fin 4) (first second : Fin (2 * m + 2))
    (hne : first ≠ second) :
    (first.val + second.val) % (2 * m + 2) =
        (group.val + (2 * m + 2) - 1) % (2 * m + 2) ↔
      ∃! atom : Fin (2 * m + 1), atom.val % 2 = group.val % 2 ∧
        ((toyPolygonPairFirst m group atom = first ∧ toyPolygonPairSecond m group atom = second) ∨
        (toyPolygonPairFirst m group atom = second ∧ toyPolygonPairSecond m group atom = first)) := by
  have forward (i j : Fin (2 * m + 2))
      (hi : (group.val + 1) / 2 ≤ i.val ∧ i.val ≤ m + group.val / 2)
      (hsum : (i.val + j.val) % (2 * m + 2) =
        (group.val + (2 * m + 2) - 1) % (2 * m + 2)) :
      ∃! atom : Fin (2 * m + 1), atom.val % 2 = group.val % 2 ∧
        ((toyPolygonPairFirst m group atom = i ∧ toyPolygonPairSecond m group atom = j) ∨
        (toyPolygonPairFirst m group atom = j ∧ toyPolygonPairSecond m group atom = i)) := by
    obtain ⟨atom, hatom, hunique⟩ :=
      toyPolygonPair_unique_of_first_mem_block m hm group i j hi hsum
    refine ⟨atom, ⟨hatom.1, .inl hatom.2⟩, ?_⟩
    intro other hother
    rcases hother.2 with hordered | hswapped
    · exact hunique other ⟨hother.1, hordered⟩
    · have hjNot := toyPolygonPairSecond_not_mem_block m group atom hatom.1
      rw [hatom.2.2] at hjNot
      have hj := toyPolygonPairFirst_mem_block m group other hother.1
      rw [hswapped.1] at hj
      exact (hjNot hj).elim
  constructor
  · intro hsum
    have hg := group.isLt
    have hi := first.isLt
    have hj := second.isLt
    have hvne : first.val ≠ second.val := fun h => hne (Fin.ext h)
    have hcases := toy_pair_sum_cases m hm group first second hsum
    have hblock : ((group.val + 1) / 2 ≤ first.val ∧ first.val ≤ m + group.val / 2) ∨
        ((group.val + 1) / 2 ≤ second.val ∧ second.val ≤ m + group.val / 2) := by omega
    rcases hblock with hfirst | hsecond
    · exact forward first second hfirst hsum
    · have hsum' : (second.val + first.val) % (2 * m + 2) =
          (group.val + (2 * m + 2) - 1) % (2 * m + 2) := by simpa only [Nat.add_comm] using hsum
      simpa only [or_comm] using forward second first hsecond hsum'
  · rintro ⟨atom, hatom, _⟩
    have hsum := toyPolygonPair_sum_mod m group atom
    rcases hatom.2 with hordered | hswapped
    · simpa only [hordered.1, hordered.2] using hsum
    · simpa only [hswapped.1, hswapped.2, Nat.add_comm] using hsum

end Boltzmann.Molecule
