module

public import Boltzmann.Molecule.Definition814DiracCopyChain

/-!
# Definition 8.12(3): an ordered nearest-selected cut-edge bijection

This is an ordered implementation model, not an asserted original-molecule
equivalence. Atoms `Fin (q + 1)` run high to low and original bonds `Fin q`
join atoms `i` and `i + 1`. The anchor is the ACTUAL minimum of the nonempty
chosen atom finset. The independent nonfixed-output carrier has three parts:
selected downward edges, an optional top free end at the anchor, and the
free member of each unselected INTERNAL atom's simple pair.

The map chooses the endpoint closer to the highest selected atom; its
inverse uses the literal adjacent original bond. Both inverse identities
are proved, not inferred from cardinalities. The bottom endpoint has no
downward source bond and is therefore deliberately absent from the first
summand; both endpoints are absent from the internal-atom summand. Zero
bonds, a singleton selected bottom atom, and nonproper selections remain
within scope. Bridging this ordered model to actual molecule atoms, bonds,
and the general-cut output carrier is a separate dependency.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition812OrderedCut

noncomputable section

variable {q : ℕ}

/-- The actual highest selected atom, derived from finite minimum. -/
def anchor (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) : Fin (q + 1) :=
  A.min' nonempty

theorem anchor_mem (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :
    anchor A nonempty ∈ A :=
  Finset.min'_mem A nonempty

theorem anchor_le (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    {atom : Fin (q + 1)} (selected : atom ∈ A) :
    (anchor A nonempty).val ≤ atom.val :=
  Finset.min'_le A atom selected

private theorem not_mem_of_lt_anchor (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) {atom : Fin (q + 1)}
    (higher : atom.val < (anchor A nonempty).val) : atom ∉ A := by
  intro selected
  have minimum := anchor_le A nonempty selected
  omega

/-- A selected atom contributes a downward bond or bottom free end exactly
when there is an original downward bond; the original bottom endpoint is
excluded by the explicit strict inequality. -/
abbrev SelectedDown (A : Finset (Fin (q + 1))) :=
  {atom : Fin (q + 1) // atom ∈ A ∧ atom.val < q}

/-- The single top free end exists precisely when the highest selected
atom is below the original top endpoint. -/
abbrev TopBoundary (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :=
  {_unit : Unit // 0 < (anchor A nonempty).val}

/-- Every unselected internal atom contributes one simple-pair free end;
the two original endpoints are excluded. -/
abbrev InternalUnselected (A : Finset (Fin (q + 1))) :=
  {atom : Fin (q + 1) // 0 < atom.val ∧ atom.val < q ∧ atom ∉ A}

/-- Independently specified nonfixed-output edge identities, with the three
geometrically distinct kinds kept as disjoint summands. -/
abbrev Output (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :=
  SelectedDown A ⊕ (TopBoundary A nonempty ⊕ InternalUnselected A)

/-- The literal nearest-anchor assignment of every original bond. -/
def toOutput (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (bond : Fin q) : Output A nonempty := by
  classical
  exact if higher : bond.val < (anchor A nonempty).val then
    if reaches : bond.val + 1 = (anchor A nonempty).val then
      Sum.inr (Sum.inl ⟨(), by omega⟩)
    else
      Sum.inr (Sum.inr ⟨bond.succ, by
        have anchorBound := (anchor A nonempty).isLt
        have strictlyHigher : bond.succ.val < (anchor A nonempty).val := by
          simp only [Fin.val_succ]
          omega
        refine ⟨by simp only [Fin.val_succ]; omega, ?_, ?_⟩
        · simp only [Fin.val_succ] at strictlyHigher ⊢
          omega
        · exact not_mem_of_lt_anchor A nonempty strictlyHigher⟩)
  else if selected : bond.castSucc ∈ A then
    Sum.inl ⟨bond.castSucc, selected, bond.isLt⟩
  else
    Sum.inr (Sum.inr ⟨bond.castSucc, by
      have positive : 0 < bond.val := by
        by_contra notPositive
        have equalAnchor : bond.castSucc = anchor A nonempty := by
          apply Fin.ext
          simp only [Fin.val_castSucc]
          omega
        apply selected
        rw [equalAnchor]
        exact anchor_mem A nonempty
      exact ⟨positive, bond.isLt, selected⟩⟩)

/-- The inverse records the exact adjacent source bond, not a choice from
a finite set with the same cardinality. -/
def fromOutput (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :
    Output A nonempty → Fin q
  | Sum.inl down => ⟨down.1.val, down.2.2⟩
  | Sum.inr (Sum.inl boundary) =>
      ⟨(anchor A nonempty).val - 1, by
        have positive := boundary.2
        have bound := (anchor A nonempty).isLt
        omega⟩
  | Sum.inr (Sum.inr internal) =>
      if _higher : internal.1.val < (anchor A nonempty).val then
        ⟨internal.1.val - 1, by have bound := internal.2.2.1; omega⟩
      else ⟨internal.1.val, internal.2.2.1⟩

/-- Exact inverse on every original bond, including bonds adjacent to the
anchor and both original endpoints. -/
theorem fromOutput_toOutput (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (bond : Fin q) : fromOutput A nonempty (toOutput A nonempty bond) = bond := by
  classical
  apply Fin.ext
  unfold toOutput
  split_ifs with higher reaches selected
  · change (anchor A nonempty).val - 1 = bond.val
    omega
  · have strictlyHigher : bond.val + 1 < (anchor A nonempty).val := by omega
    simp only [fromOutput, Fin.val_succ, dite_eq_left strictlyHigher]
    omega
  · rfl
  · simp only [fromOutput, Fin.val_castSucc, dite_eq_right higher]

/-- Exact inverse on the independently defined output identities. -/
theorem toOutput_fromOutput (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : Output A nonempty) : toOutput A nonempty (fromOutput A nonempty edge) =
      edge := by
  classical
  rcases edge with down | boundary | internal
  · let bond : Fin q := ⟨down.1.val, down.2.2⟩
    have atomEq : bond.castSucc = down.1 := Fin.ext rfl
    have notHigher : ¬ bond.val < (anchor A nonempty).val := by
      have minimum := anchor_le A nonempty down.2.1
      dsimp only [bond]
      omega
    have selected : bond.castSucc ∈ A := by rw [atomEq]; exact down.2.1
    change toOutput A nonempty bond = Sum.inl down
    rw [toOutput, dite_eq_right notHigher, dite_eq_left selected]
    apply congrArg Sum.inl
    exact Subtype.ext atomEq
  · rcases boundary with ⟨value, positive⟩
    cases value
    let bond : Fin q := ⟨(anchor A nonempty).val - 1, by
      have bound := (anchor A nonempty).isLt
      omega⟩
    have higher : bond.val < (anchor A nonempty).val := by dsimp [bond]; omega
    have reaches : bond.val + 1 = (anchor A nonempty).val := by dsimp [bond]; omega
    change toOutput A nonempty bond = Sum.inr (Sum.inl ⟨(), positive⟩)
    simp only [toOutput, dite_eq_left higher, dite_eq_left reaches]
  · by_cases higher : internal.1.val < (anchor A nonempty).val
    · let bond : Fin q := ⟨internal.1.val - 1, by
        have bound := internal.2.2.1
        omega⟩
      have positive := internal.2.1
      have bondHigher : bond.val < (anchor A nonempty).val := by dsimp [bond]; omega
      have notReaches : ¬ bond.val + 1 = (anchor A nonempty).val := by
        dsimp [bond]
        omega
      have atomEq : bond.succ = internal.1 := by
        apply Fin.ext
        simp only [Fin.val_succ]
        dsimp [bond]
        omega
      rw [fromOutput, dite_eq_left higher]
      change toOutput A nonempty bond = Sum.inr (Sum.inr internal)
      rw [toOutput, dite_eq_left bondHigher, dite_eq_right notReaches]
      apply congrArg Sum.inr
      apply congrArg Sum.inr
      exact Subtype.ext atomEq
    · let bond : Fin q := ⟨internal.1.val, internal.2.2.1⟩
      have atomEq : bond.castSucc = internal.1 := Fin.ext rfl
      have bondNotHigher : ¬ bond.val < (anchor A nonempty).val := higher
      have unselected : bond.castSucc ∉ A := by rw [atomEq]; exact internal.2.2.2
      rw [fromOutput, dite_eq_right higher]
      change toOutput A nonempty bond = Sum.inr (Sum.inr internal)
      rw [toOutput, dite_eq_right bondNotHigher, dite_eq_right unselected]
      apply congrArg Sum.inr
      apply congrArg Sum.inr
      exact Subtype.ext atomEq

/-- The exact ordered original-bond/nonfixed-output equivalence. -/
def bondOutputEquiv (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :
    Fin q ≃ Output A nonempty where
  toFun := toOutput A nonempty
  invFun := fromOutput A nonempty
  left_inv := fromOutput_toOutput A nonempty
  right_inv := toOutput_fromOutput A nonempty

/-- Original atom owner of each output edge identity. -/
def owner (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :
    Output A nonempty → Fin (q + 1)
  | Sum.inl down => down.1
  | Sum.inr (Sum.inl _) => anchor A nonempty
  | Sum.inr (Sum.inr internal) => internal.1

/-- The map selects exactly the closer endpoint: lower endpoint above the
anchor, upper endpoint at or below it. -/
theorem owner_toOutput_val (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (bond : Fin q) :
    (owner A nonempty (toOutput A nonempty bond)).val =
      if bond.val < (anchor A nonempty).val then bond.val + 1 else bond.val := by
  classical
  unfold toOutput
  split_ifs with higher reaches selected
  · change (anchor A nonempty).val = bond.val + 1
    exact reaches.symm
  · rfl
  · rfl
  · rfl

/-- Exact selected-downward label formula. -/
theorem fromOutput_selectedDown (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (down : SelectedDown A) :
    (fromOutput A nonempty (Sum.inl down)).val = down.1.val := rfl

/-- Exact top-boundary label formula. -/
theorem fromOutput_topBoundary (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (boundary : TopBoundary A nonempty) :
    (fromOutput A nonempty (Sum.inr (Sum.inl boundary))).val =
      (anchor A nonempty).val - 1 := rfl

/-- Exact simple-pair free-edge label formula. -/
theorem fromOutput_internalUnselected
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (internal : InternalUnselected A) :
    (fromOutput A nonempty (Sum.inr (Sum.inr internal))).val =
      if internal.1.val < (anchor A nonempty).val then
        internal.1.val - 1 else internal.1.val := by
  by_cases higher : internal.1.val < (anchor A nonempty).val <;>
    simp [fromOutput, higher]

/-- With no bonds, there are no nonfixed-output edges in this model. -/
theorem no_output_of_zero (A : Finset (Fin (0 + 1))) (nonempty : A.Nonempty)
    (edge : Output A nonempty) : False :=
  Fin.elim0 (fromOutput A nonempty edge)

/-- A nonempty proper chosen atom set forces at least one source bond. -/
theorem positive_bond_count_of_proper
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (proper : A ≠ Finset.univ) : 0 < q := by
  by_contra notPositive
  have zero : q = 0 := by omega
  subst q
  apply proper
  ext atom
  simp only [Finset.mem_univ, iff_true]
  have equalAnchor : atom = anchor A nonempty := by
    apply Fin.ext
    have atomBound := atom.isLt
    have anchorBound := (anchor A nonempty).isLt
    omega
  rw [equalAnchor]
  exact anchor_mem A nonempty

/-- Finite minimum on a singleton is its literal atom identity. -/
theorem anchor_singleton (atom : Fin (q + 1)) :
    anchor {atom} (Finset.singleton_nonempty atom) = atom := by
  simpa only [Finset.mem_singleton] using
    anchor_mem {atom} (Finset.singleton_nonempty atom)

/-- Selecting only the original bottom endpoint creates no nonexistent
downward output edge there; its source bonds use the other output summands. -/
theorem no_selectedDown_singleton_bottom
    (down : SelectedDown ({Fin.last q} : Finset (Fin (q + 1)))) : False := by
  have equalBottom : down.1 = Fin.last q := by
    simpa only [Finset.mem_singleton] using down.2.1
  have below := down.2.2
  rw [equalBottom] at below
  exact Nat.lt_irrefl q below

end

end Boltzmann.Molecule.Definition812OrderedCut
