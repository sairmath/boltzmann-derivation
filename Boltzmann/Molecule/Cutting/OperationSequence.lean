module

public import Boltzmann.Molecule.Cutting.CutComponent

/-!
# Definitions 8.9, 8.10, 8.11 and 8.16: operation sequences on components

Locked source: arXiv:2408.07818v3, printed pages 69–73.

> **Definition 8.9.** "In splitting, we do not change `M` but split the
> support of `Q` in (7.6) as follows: decompose 1 into finitely many indicator
> functions `1 = Σ_j 1_{S_j}`, and decompose `Q = Σ_j Q 1_{S_j}`.  Each of these
> terms corresponds to a sub-case where we make extra restrictions on the
> support of `Q` provided by the conditions defining `S_j`."

> **Definition 8.10 (Operation sequence).** "Given a molecule `M` and `Q`,
> define an operation sequence to be a sequence of operations acting on `M` or
> `Q`, such that each one is either cutting a subset of `M` as in Definition
> 8.3, or deleting an O-atom in `M` as in Definition 8.1, or splitting into
> finitely many sub-cases (by decomposing 1 into indicator functions) as in
> Definition 8.9.  We require that all the deletings must occur before all the
> cuttings (splittings can occur anywhere in the sequence).  If an operation
> sequence does not contain splitting, then we call it a cutting sequence."

> **Definition 8.16 (Ordering components after cutting).** "Suppose a molecule
> `M` becomes a new molecule `M′` after a sequence of cutting operations; we
> refer to the connected components of `M′` as final components.  We define a
> total ordering `≺cut` between these final components inductively, as
> follows: (1) In the first cutting operation, suppose `M` is cut into `M1`
> (as free) and `M2` (as fixed).  Then for any final component `X, Y` of `M′`,
> we require that `X ≺cut Y` if `X ⊆ M1` and `Y ⊆ M2`.  (2) For the final
> components that are contained in `M1` (resp. in `M2`), order them
> inductively using `≺cut` defined for the subsequent sequence of cutting
> operations applied to `M1` (resp. to `M2`)."

## Reading

The current molecule `M′` is a list of components (`CutComponent`) kept in
`≺cut` order: a cut replaces the component it acts on by its free piece
followed by its fixed remainder, in place.  Clause (1) of Definition 8.16 is
then the placement of the piece before the remainder, and clause (2) is the
in-place replacement by later cuts; both are proved below as
`cutAt_eq_append` and its consequences.  Remark 8.17's observation that cutting
elementary pieces off a remainder orders them by the time of cutting is the
same placement.

Splitting is recorded on a type `V` of associated variables as a finite family
of sub-case supports; a branch of the operation tree chooses one sub-case at
each splitting, as Definition 9.4 requires, and accumulates the chosen
restrictions.  The number of leaves of the tree is the "total number of
sub-cases" of Proposition 9.7.

Deletions (Definition 8.1) precede every cut in Definition 8.10 and change the
molecule itself; they are not part of the trees defined here, which act on the
molecule obtained after all deletions.  This module therefore covers the
cutting-and-splitting part of an operation sequence; it makes no claim about
Definition 8.1 or Definition 8.12.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

namespace CutComponent

/-! ## Definition 8.11 on a component -/

/-- The ports of one of the component's atoms that carry a fixed end. -/
noncomputable def fixedPortsAt (C : M.CutComponent) (a : M.Atom) : Finset M.Port := by
  classical
  exact (M.portsAtAtom a).filter fun p => C.portForm p = .nonemptyEnd .fixed

/-- **Definition 8.11(1) at one atom.**  Degree 2, with both fixed ends on one
side at a C-atom and non-serial at an O-atom. -/
def IsTwoAt (C : M.CutComponent) (n : M.Atom) : Prop :=
  C.degree n = 2 ∧
    (M.atomKind n = .C →
      (∀ p ∈ C.fixedPortsAt n, M.portSide p = .top) ∨
        (∀ p ∈ C.fixedPortsAt n, M.portSide p = .bottom)) ∧
    (M.atomKind n = .O →
      ∀ p ∈ C.fixedPortsAt n, ∀ q ∈ C.fixedPortsAt n, p ≠ q → ¬ M.SerialPortsAt p q)

/-- **Definition 8.11(1).** -/
def IsTwo (C : M.CutComponent) : Prop :=
  ∃ n : M.Atom, C.atoms = {n} ∧ C.IsTwoAt n

/-- **Definition 8.11(2).** -/
def IsThree (C : M.CutComponent) : Prop :=
  ∃ n : M.Atom, C.atoms = {n} ∧ C.degree n = 3

/-- **Definition 8.11(3).** -/
def IsFour (C : M.CutComponent) : Prop :=
  ∃ n : M.Atom, C.atoms = {n} ∧ C.degree n = 4

/-- Two atoms of the component joined by one of its bonds. -/
def BondBetween (C : M.CutComponent) (m n : M.Atom) : Prop :=
  ∃ p q : M.Port, M.portAtom p = m ∧ M.portAtom q = n ∧
    C.portForm p = .bond ∧ C.portForm q = .bond ∧ M.SeesAtom p n ∧ M.SeesAtom q m

/-- **Definition 8.11(4).** -/
def IsThirtyThree (C : M.CutComponent) : Prop :=
  ∃ m n : M.Atom, m ≠ n ∧ C.atoms = {m, n} ∧ C.BondBetween m n ∧
    C.degree m = 3 ∧ C.degree n = 3

/-- **Definition 8.11(5).** -/
def IsFortyFour (C : M.CutComponent) : Prop :=
  ∃ m n : M.Atom, m ≠ n ∧ C.atoms = {m, n} ∧ C.BondBetween m n ∧
    C.degree m = 4 ∧ C.degree n = 4

/-- **Definition 8.11(4), the `{33A}` case.**  Cutting one atom as free leaves
the other as a `{2}` molecule. -/
def IsThirtyThreeA (C : M.CutComponent) : Prop :=
  C.IsThirtyThree ∧ ∃ m n : M.Atom, m ≠ n ∧ C.atoms = {m, n} ∧
    (C.remainder {m}).IsTwoAt n

/-- **Definition 8.11(4), the `{33B}` case.** -/
def IsThirtyThreeB (C : M.CutComponent) : Prop :=
  C.IsThirtyThree ∧ ¬ C.IsThirtyThreeA

/-- **Definition 8.11.** -/
def IsElementary (C : M.CutComponent) : Prop :=
  C.IsTwo ∨ C.IsThree ∨ C.IsFour ∨ C.IsThirtyThree ∨ C.IsFortyFour

theorem IsThirtyThreeA.isThirtyThree {C : M.CutComponent} (h : C.IsThirtyThreeA) :
    C.IsThirtyThree := h.1

theorem IsThirtyThreeB.isThirtyThree {C : M.CutComponent} (h : C.IsThirtyThreeB) :
    C.IsThirtyThree := h.1

end CutComponent

/-! ## The current molecule as a list of components -/

/-- The current molecule `M′` of an operation sequence: its components, listed
in the order `≺cut` of Definition 8.16. -/
abbrev CutMolecule (M : RawIncidence) := List (M.CutComponent)

namespace CutMolecule

/-- The optional component: a component with atoms, or nothing. -/
def optional (C : M.CutComponent) : M.CutMolecule :=
  if C.atoms = ∅ then [] else [C]

theorem optional_of_ne (C : M.CutComponent) (h : C.atoms ≠ ∅) : optional C = [C] := by
  unfold optional; rw [ite_eq_right h]

theorem optional_of_eq (C : M.CutComponent) (h : C.atoms = ∅) : optional C = [] := by
  unfold optional; rw [ite_eq_left h]

/-- **Definition 8.3 at one component.**  The component at position `i` is
replaced, in place, by its free piece followed by its fixed remainder; a side
without atoms is not a molecule and is dropped.  An index outside the list
leaves the molecule unchanged. -/
def cutAt (mol : M.CutMolecule) (i : ℕ) (A : Finset M.Atom) : M.CutMolecule :=
  match mol[i]? with
  | none => mol
  | some C =>
      mol.take i ++ optional (C.piece A) ++ optional (C.remainder A) ++ mol.drop (i + 1)

/-- A cut is legal when it acts on an existing component and on a subset of
its atoms. -/
def LegalCut (mol : M.CutMolecule) (i : ℕ) (A : Finset M.Atom) : Prop :=
  ∃ C, mol[i]? = some C ∧ A ⊆ C.atoms

theorem cutAt_eq_append (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) (A : Finset M.Atom) :
    mol.cutAt i A =
      mol.take i ++ optional (C.piece A) ++ optional (C.remainder A) ++ mol.drop (i + 1) := by
  unfold cutAt
  rw [hC]

/-- **Definition 8.16, clauses (1) and (2).**  A cut that leaves atoms on both
sides keeps the components before and after in place, and inserts the piece
immediately before the remainder. -/
theorem cutAt_eq_append_of_proper (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} (hA : A ≠ ∅) (hrest : C.atoms \ A ≠ ∅) :
    mol.cutAt i A = mol.take i ++ [C.piece A, C.remainder A] ++ mol.drop (i + 1) := by
  rw [mol.cutAt_eq_append hC A, optional_of_ne _ hA, optional_of_ne _ hrest]
  simp

/-- A cut that takes every atom of the component leaves only the piece. -/
theorem cutAt_eq_append_of_all (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} (hA : A ≠ ∅) (hrest : C.atoms \ A = ∅) :
    mol.cutAt i A = mol.take i ++ [C.piece A] ++ mol.drop (i + 1) := by
  rw [mol.cutAt_eq_append hC A, optional_of_ne _ hA, optional_of_eq _ hrest]
  simp

theorem cutAt_of_none (mol : M.CutMolecule) {i : ℕ} (h : mol[i]? = none)
    (A : Finset M.Atom) : mol.cutAt i A = mol := by
  unfold cutAt
  rw [h]

/-- The prefix kept by a cut has the cut position as its length. -/
theorem length_take_of_getElem (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) : (mol.take i).length = i := by
  have hi : i < mol.length := (List.getElem?_eq_some_iff.mp hC).1
  simp [List.length_take, hi.le]

/-- The piece sits at the position of the cut component. -/
theorem cutAt_getElem_piece (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} (hA : A ≠ ∅) (hrest : C.atoms \ A ≠ ∅) :
    (mol.cutAt i A)[i]? = some (C.piece A) := by
  have hlen := mol.length_take_of_getElem hC
  rw [mol.cutAt_eq_append_of_proper hC hA hrest,
    List.getElem?_append_left (by simp only [List.length_append, hlen]; simp),
    List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

/-- The remainder sits immediately after the piece. -/
theorem cutAt_getElem_remainder (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} (hA : A ≠ ∅) (hrest : C.atoms \ A ≠ ∅) :
    (mol.cutAt i A)[i + 1]? = some (C.remainder A) := by
  have hlen := mol.length_take_of_getElem hC
  rw [mol.cutAt_eq_append_of_proper hC hA hrest,
    List.getElem?_append_left (by simp only [List.length_append, hlen]; simp),
    List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  rfl

/-- Components before the cut position are unchanged. -/
theorem cutAt_getElem_of_lt (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) (A : Finset M.Atom) {j : ℕ} (hj : j < i) :
    (mol.cutAt i A)[j]? = mol[j]? := by
  have hlen := mol.length_take_of_getElem hC
  rw [mol.cutAt_eq_append hC A, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj]

/-! ## The atoms of the current molecule -/

/-- The atoms of the current molecule are the atoms of its components. -/
def atomsUnion (mol : M.CutMolecule) : Finset M.Atom :=
  mol.foldr (fun C acc => C.atoms ∪ acc) ∅

theorem atomsUnion_append (l₁ l₂ : M.CutMolecule) :
    atomsUnion (l₁ ++ l₂) = atomsUnion l₁ ∪ atomsUnion l₂ := by
  induction l₁ with
  | nil => simp [atomsUnion]
  | cons C l ih =>
      simp only [atomsUnion, List.foldr_cons, List.cons_append] at ih ⊢
      rw [ih, Finset.union_assoc]

theorem atomsUnion_optional (C : M.CutComponent) : atomsUnion (optional C) = C.atoms := by
  classical
  by_cases h : C.atoms = ∅
  · rw [optional_of_eq _ h, h]; rfl
  · rw [optional_of_ne _ h]
    simp [atomsUnion]

/-- A legal cut does not change the atoms of the current molecule: the piece
and the remainder partition the cut component. -/
theorem atomsUnion_cutAt (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} (hA : A ⊆ C.atoms) :
    atomsUnion (mol.cutAt i A) = atomsUnion mol := by
  classical
  have hi : i < mol.length := (List.getElem?_eq_some_iff.mp hC).1
  have hget : mol[i] = C := (List.getElem?_eq_some_iff.mp hC).2
  have hsplit : mol = mol.take i ++ [C] ++ mol.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i mol, List.drop_eq_getElem_cons hi, hget]
    simp
  rw [mol.cutAt_eq_append hC A]
  conv_rhs => rw [hsplit]
  rw [atomsUnion_append, atomsUnion_append, atomsUnion_append, atomsUnion_append,
    atomsUnion_append, atomsUnion_optional, atomsUnion_optional]
  simp only [atomsUnion, List.foldr_cons, List.foldr_nil, CutComponent.piece_atoms,
    CutComponent.remainder_atoms, Finset.union_empty]
  rw [Finset.union_assoc _ A, Finset.union_sdiff_of_subset hA]

/-- Pairwise disjointness of the components' atom sets. -/
def Disjoint' (mol : M.CutMolecule) : Prop :=
  ∀ i j : ℕ, i ≠ j → ∀ C D : M.CutComponent, mol[i]? = some C → mol[j]? = some D →
    Disjoint C.atoms D.atoms

end CutMolecule

/-! ## Definition 8.9 and 8.10: operation trees and their branches -/

/-- **Definitions 8.9 and 8.10, the cutting-and-splitting part.**  An
operation tree on a molecule with associated variables in `V`: at each node
either the sequence ends, or a subset of one component is cut as free, or the
support of `Q` is split into finitely many sub-cases, one subtree per sub-case.
-/
inductive OperationTree (M : RawIncidence) (V : Type) : Type
  | leaf : OperationTree M V
  | cut (i : ℕ) (A : Finset M.Atom) (next : OperationTree M V) : OperationTree M V
  | split (n : ℕ) (cases : Fin n → Set V) (next : Fin n → OperationTree M V) :
      OperationTree M V

namespace OperationTree

variable {V : Type}

/-- **Definition 8.9.**  A splitting decomposes `1` into the indicator
functions of its sub-cases: the supports partition the variable space. -/
def SplitWellFormed {n : ℕ} (cases : Fin n → Set V) : Prop :=
  ∀ v : V, ∃! j : Fin n, v ∈ cases j

/-- A cutting sequence: an operation tree without splitting. -/
def IsCuttingSequence : OperationTree M V → Prop
  | leaf => True
  | cut _ _ next => next.IsCuttingSequence
  | split _ _ _ => False

/-- **The total number of sub-cases** of Proposition 9.7: the leaves. -/
def subCases : OperationTree M V → ℕ
  | leaf => 1
  | cut _ _ next => next.subCases
  | split n _ next => ∑ j : Fin n, (next j).subCases

/-- A cutting sequence has a single sub-case. -/
theorem subCases_eq_one_of_isCuttingSequence :
    ∀ t : OperationTree M V, t.IsCuttingSequence → t.subCases = 1
  | leaf, _ => rfl
  | cut _ _ next, h => subCases_eq_one_of_isCuttingSequence next h
  | split _ _ _, h => False.elim h

/-- **Definition 9.4's "picking one sub-case at each splitting".**  A branch
of an operation tree chooses one sub-case at every splitting. -/
inductive Branch : OperationTree M V → Type
  | leaf : Branch leaf
  | cut {i : ℕ} {A : Finset M.Atom} {next : OperationTree M V} :
      Branch next → Branch (OperationTree.cut i A next)
  | split {n : ℕ} {cases : Fin n → Set V} {next : Fin n → OperationTree M V}
      (j : Fin n) : Branch (next j) → Branch (OperationTree.split n cases next)

/-- The state of an operation sequence along a branch: the current molecule
in `≺cut` order and the accumulated support restriction of Definition 8.9. -/
structure State (M : RawIncidence) (V : Type) where
  /-- The components of the current molecule, in `≺cut` order. -/
  molecule : M.CutMolecule
  /-- The support restriction of the chosen sub-case. -/
  restriction : Set V

/-- Running a branch from a state: cuts act on the molecule, the chosen
sub-cases restrict the support. -/
def Branch.run : {t : OperationTree M V} → Branch t → State M V → State M V
  | _, Branch.leaf, s => s
  | OperationTree.cut i A _, Branch.cut b, s => b.run ⟨s.molecule.cutAt i A, s.restriction⟩
  | OperationTree.split _ cases _, Branch.split j b, s =>
      b.run ⟨s.molecule, s.restriction ∩ cases j⟩

/-- The whole molecule, unrestricted: the starting state of every operation
sequence on the molecule obtained after all deletions. -/
def initialState (M : RawIncidence) (V : Type) : State M V :=
  ⟨[CutComponent.whole M], Set.univ⟩

/-- Every cut of a branch is legal at the moment it is applied. -/
def Branch.Legal : {t : OperationTree M V} → Branch t → State M V → Prop
  | _, Branch.leaf, _ => True
  | OperationTree.cut i A _, Branch.cut b, s =>
      s.molecule.LegalCut i A ∧ b.Legal ⟨s.molecule.cutAt i A, s.restriction⟩
  | OperationTree.split _ cases _, Branch.split j b, s =>
      SplitWellFormed cases ∧ b.Legal ⟨s.molecule, s.restriction ∩ cases j⟩

/-- Legal branches never change the atoms of the current molecule. -/
theorem Branch.atomsUnion_run :
    ∀ {t : OperationTree M V} (b : Branch t) (s : State M V), b.Legal s →
      (b.run s).molecule.atomsUnion = s.molecule.atomsUnion
  | _, Branch.leaf, _, _ => rfl
  | OperationTree.cut i A _, Branch.cut b, s, h => by
      obtain ⟨⟨C, hC, hA⟩, hlegal⟩ := h
      rw [Branch.run, b.atomsUnion_run _ hlegal, s.molecule.atomsUnion_cutAt hC hA]
  | OperationTree.split _ cases _, Branch.split j b, s, h =>
      b.atomsUnion_run _ h.2

/-- The final molecule of a branch contains only elementary molecules
(Definition 8.11). -/
def State.OnlyElementary (s : State M V) : Prop :=
  ∀ C ∈ s.molecule, C.IsElementary

end OperationTree

end Boltzmann.Molecule.RawIncidence
