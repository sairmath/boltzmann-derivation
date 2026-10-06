module

public import Boltzmann.Molecule.Cutting.ToySortedGhost

/-!
# The actual adjacent swap at one simple affine event

When exactly one unordered pair of original ghost labels has equal position,
the pair occupies adjacent incoming ranks. Reversing the velocity tie-break
then swaps exactly these two original labels in the actual sorting
permutation. Neither adjacency nor the permutation relation is an input.
These statements concern finite sorting at an event; they do not assume or
conclude a physical collision law or a temporal right limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- The sole equal-position pair occupies consecutive original incoming
ranks. The strict velocity inequality specifies which label is first. -/
theorem toyGhostLabelPermutation_event_pair_adjacent {N : ℕ}
    (X V : Fin N → ℝ) (time : ℝ) (first second : Fin N)
    (hposition : X first + time * V first = X second + time * V second)
    (hvelocity : V second < V first)
    (hunique : ∀ a b : Fin N, a ≠ b → X a + time * V a = X b + time * V b →
      (a = first ∧ b = second) ∨ (a = second ∧ b = first)) :
    let incoming := toyGhostLabelPermutation X V time
    incoming.symm first < incoming.symm second ∧
      (incoming.symm second).val = (incoming.symm first).val + 1 := by
  let incoming := toyGhostLabelPermutation X V time
  let r := incoming.symm first
  let s := incoming.symm second
  have hrs : r < s := (toyGhostLabelPermutation_rank_lt_iff X V time first second).mpr
    (Or.inr ⟨hposition, Or.inl hvelocity⟩)
  refine ⟨hrs, ?_⟩
  change s.val = r.val + 1
  by_contra hgap
  have hbetween : r.val + 1 < s.val := by omega
  let middle : Fin N := ⟨r.val + 1, hbetween.trans s.isLt⟩
  have hrm : r < middle := by change r.val < r.val + 1; omega
  have hms : middle < s := hbetween
  have hmono := toyGhostLabelPermutation_positions_monotone X V time
  have hleft := hmono hrm.le
  have hright := hmono hms.le
  change X (incoming r) + time * V (incoming r) ≤
    X (incoming middle) + time * V (incoming middle) at hleft
  change X (incoming middle) + time * V (incoming middle) ≤
    X (incoming s) + time * V (incoming s) at hright
  simp only [r, s, Equiv.apply_symm_apply] at hleft hright
  have hne : incoming middle ≠ first := by
    intro heq
    have hm := congrArg incoming.symm heq
    simp only [Equiv.symm_apply_apply] at hm
    exact hrm.ne hm.symm
  have heq : X (incoming middle) + time * V (incoming middle) =
      X first + time * V first := le_antisymm (hright.trans_eq hposition.symm) hleft
  rcases hunique (incoming middle) first hne heq with h | h
  · exact hne h.1
  · have hm := congrArg incoming.symm h.1
    simp only [Equiv.symm_apply_apply] at hm
    exact hms.ne hm

/-- Reversing time and velocities keeps all original positions but reverses
the velocity tie-break. At the sole equal-position pair, the resulting
actual permutation is precisely the original-label transposition. -/
theorem toyGhostLabelPermutation_event_swap {N : ℕ}
    (X V : Fin N → ℝ) (hV : Function.Injective V) (time : ℝ)
    (first second : Fin N)
    (hposition : X first + time * V first = X second + time * V second)
    (hunique : ∀ a b : Fin N, a ≠ b → X a + time * V a = X b + time * V b →
      (a = first ∧ b = second) ∨ (a = second ∧ b = first)) :
    toyGhostLabelPermutation X (fun label => -V label) (-time) =
      (toyGhostLabelPermutation X V time).trans (Equiv.swap first second) := by
  classical
  let incoming := toyGhostLabelPermutation X V time
  let swapped := incoming.trans (Equiv.swap first second)
  have hswapPosition (label : Fin N) :
      X (Equiv.swap first second label) + time * V (Equiv.swap first second label) =
        X label + time * V label :=
    Equiv.apply_swap_eq_self (v := fun a => X a + time * V a) hposition label
  have hstrict : StrictMono
      (toyGhostKey X (fun label => -V label) (-time) ∘ swapped) := by
    intro r s hrs
    have hpos := toyGhostLabelPermutation_positions_monotone X V time hrs.le
    change X (incoming r) + time * V (incoming r) ≤
      X (incoming s) + time * V (incoming s) at hpos
    change toyGhostKey X (fun label => -V label) (-time)
        (Equiv.swap first second (incoming r)) <
      toyGhostKey X (fun label => -V label) (-time)
        (Equiv.swap first second (incoming s))
    simp only [toyGhostKey, neg_mul_neg, neg_neg, Prod.Lex.toLex_lt_toLex,
      hswapPosition]
    rcases hpos.eq_or_lt with heq | hlt
    · right
      refine ⟨heq, ?_⟩
      have hvel := toyGhostLabelPermutation_incoming_velocity X V hV time r s hrs heq
      change V (incoming s) < V (incoming r) at hvel
      have hne : incoming r ≠ incoming s := fun h => hrs.ne (incoming.injective h)
      rcases hunique (incoming r) (incoming s) hne heq with h | h
      · simpa only [h.1, h.2, Equiv.swap_apply_left, Equiv.swap_apply_right] using hvel
      · simpa only [h.1, h.2, Equiv.swap_apply_left, Equiv.swap_apply_right] using hvel
    · exact Or.inl hlt
  have hsorted : swapped = Tuple.sort (toyGhostKey X (fun label => -V label) (-time)) := by
    apply Tuple.eq_sort_iff.mpr
    refine ⟨hstrict.monotone, ?_⟩
    intro r s hrs heq
    exact ((hstrict hrs).ne heq).elim
  exact hsorted.symm

end
end Boltzmann.Molecule
