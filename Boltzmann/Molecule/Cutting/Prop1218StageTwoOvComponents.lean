module

public import Boltzmann.Molecule.Cutting.CutDirection
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Section 13: ov-component counts on a selected current-state carrier

The state `S` specifies which original maximal ov-segments are still
intact. The selected carrier `A` specifies the vertices of the component
relation: every intermediate vertex in its equivalence closure lies in
`A`. Thus the adjacency is the symmetric current-state `OvParentIn S`,
and neither the ambient ov-connectivity relation nor literal bond
connectivity is substituted for it.

Adding a finite set `B` to this carrier increases the component count by
at most `B.card`. The proof constructs a surjection from the old component
type together with the added atoms onto the new component type. The same
state `S` is used throughout; no monotonicity of component counts under
arbitrary vertex inclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- Symmetric ov-adjacency through a segment intact in the current state. -/
def proposition1218OvAdjacentIn (M : RawIncidence) (S : Finset M.Atom)
    (a b : M.Atom) : Prop :=
  M.OvParentIn S a b ∨ M.OvParentIn S b a

/-- Forgetting orientation makes current-state ov-adjacency symmetric. -/
theorem proposition1218_ovAdjacentIn_symm {S : Finset M.Atom} {a b : M.Atom}
    (h : M.proposition1218OvAdjacentIn S a b) :
    M.proposition1218OvAdjacentIn S b a :=
  h.symm

/-- Ov-connectivity with the current state and the allowed path vertices
kept separate. In particular every path vertex belongs to `A`. -/
def proposition1218SameOvComponentWithin (M : RawIncidence)
    (S A : Finset M.Atom) (a b : M.AtomIn A) : Prop :=
  Relation.EqvGen
    (fun x y : M.AtomIn A => M.proposition1218OvAdjacentIn S x.1 y.1) a b

/-- The equivalence relation defining components of the selected carrier. -/
def proposition1218OvComponentSetoid (M : RawIncidence) (S A : Finset M.Atom) :
    Setoid (M.AtomIn A) :=
  Relation.EqvGen.setoid
    (fun x y : M.AtomIn A => M.proposition1218OvAdjacentIn S x.1 y.1)

/-- Current-state ov-components with all path vertices in `A`. -/
abbrev proposition1218OvComponent (M : RawIncidence) (S A : Finset M.Atom) :=
  Quotient (M.proposition1218OvComponentSetoid S A)

/-- The quotient class containing a selected atom. -/
def proposition1218AtomOvComponent (M : RawIncidence) (S A : Finset M.Atom)
    (a : M.AtomIn A) : M.proposition1218OvComponent S A :=
  Quotient.mk (M.proposition1218OvComponentSetoid S A) a

/-- Quotient equality is precisely carrier-restricted current-state
ov-connectivity. -/
theorem proposition1218_atomOvComponent_eq_iff (M : RawIncidence)
    (S A : Finset M.Atom) (a b : M.AtomIn A) :
    M.proposition1218AtomOvComponent S A a =
        M.proposition1218AtomOvComponent S A b ↔
      M.proposition1218SameOvComponentWithin S A a b :=
  Quotient.eq

/-- The finite component count, including isolated selected atoms. -/
noncomputable def proposition1218OvComponentNumber (M : RawIncidence)
    (S A : Finset M.Atom) : ℕ :=
  Nat.card (M.proposition1218OvComponent S A)

/-- A path whose vertices belong to `A` is still a path when the allowed
carrier is enlarged to `B`; the current state is held fixed. -/
theorem proposition1218_sameOvComponentWithin_mono (M : RawIncidence)
    (S : Finset M.Atom) {A B : Finset M.Atom} (hAB : A ⊆ B)
    {a b : M.AtomIn A} (h : M.proposition1218SameOvComponentWithin S A a b) :
    M.proposition1218SameOvComponentWithin S B
      ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction h with
  | rel _ _ adjacent => exact Relation.EqvGen.rel _ _ adjacent
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The quotient map induced by enlarging only the allowed path carrier. -/
def proposition1218OvComponentIncl (M : RawIncidence) (S : Finset M.Atom)
    {A B : Finset M.Atom} (hAB : A ⊆ B) :
    M.proposition1218OvComponent S A → M.proposition1218OvComponent S B :=
  Quotient.map (fun a => ⟨a.1, hAB a.2⟩)
    (fun _ _ h => M.proposition1218_sameOvComponentWithin_mono S hAB h)

/-- The inclusion map sends an atom's old class to its new class. -/
theorem proposition1218_ovComponentIncl_atom (M : RawIncidence)
    (S : Finset M.Atom) {A B : Finset M.Atom} (hAB : A ⊆ B) (a : M.AtomIn A) :
    M.proposition1218OvComponentIncl S hAB (M.proposition1218AtomOvComponent S A a) =
      M.proposition1218AtomOvComponent S B ⟨a.1, hAB a.2⟩ :=
  rfl

/-- Old components and individual added atoms map into the components of
the union. No selected representative or component bound is supplied. -/
def proposition1218OvUnionComponentMap (M : RawIncidence) (S A B : Finset M.Atom) :
    M.proposition1218OvComponent S A ⊕ M.AtomIn B →
      M.proposition1218OvComponent S (A ∪ B) :=
  Sum.elim
    (M.proposition1218OvComponentIncl S (Finset.subset_union_left (s₂ := B)))
    (fun b => M.proposition1218AtomOvComponent S (A ∪ B)
      ⟨b.1, Finset.mem_union_right A b.2⟩)

/-- Every new component contains either an old carrier atom or an added
atom, so the map from old components plus added atoms is surjective. -/
theorem proposition1218_ovUnionComponentMap_surjective (M : RawIncidence)
    (S A B : Finset M.Atom) :
    Function.Surjective (M.proposition1218OvUnionComponentMap S A B) := by
  intro component
  obtain ⟨a, rfl⟩ := Quotient.exists_rep component
  rcases Finset.mem_union.mp a.2 with old | added
  · exact ⟨Sum.inl (M.proposition1218AtomOvComponent S A ⟨a.1, old⟩), rfl⟩
  · exact ⟨Sum.inr ⟨a.1, added⟩, rfl⟩

/-- Adding `B` costs at most one current-state ov-component per added atom.
The adjacency still uses the same ambient surviving state `S`. -/
theorem proposition1218_ovComponentNumber_union_le (M : RawIncidence)
    (S A B : Finset M.Atom) :
    M.proposition1218OvComponentNumber S (A ∪ B) ≤
      M.proposition1218OvComponentNumber S A + B.card := by
  classical
  have bound := Nat.card_le_card_of_surjective
    (M.proposition1218OvUnionComponentMap S A B)
    (M.proposition1218_ovUnionComponentMap_surjective S A B)
  have added : Nat.card (M.AtomIn B) = B.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe B
  simpa only [Nat.card_sum, added, proposition1218OvComponentNumber] using bound

/-- Enlarging `A` to `B` can add at most one component for each atom of
`B \ A`; the old components are allowed to merge. -/
theorem proposition1218_ovComponentNumber_le_add_sdiff_card (M : RawIncidence)
    (S : Finset M.Atom) {A B : Finset M.Atom} (hAB : A ⊆ B) :
    M.proposition1218OvComponentNumber S B ≤
      M.proposition1218OvComponentNumber S A + (B \ A).card := by
  have bound := M.proposition1218_ovComponentNumber_union_le S A (B \ A)
  rwa [Finset.union_sdiff_of_subset hAB] at bound

end Boltzmann.Molecule.RawIncidence
