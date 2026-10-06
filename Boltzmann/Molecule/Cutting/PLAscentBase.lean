module

public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Molecule.Cutting.Prop129Transfer
public import Boltzmann.Molecule.Cutting.ForestUnion

/-!
# The counting vocabulary of the (PL) ascent

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 98, 137 and
141-144.

This module carries the shared vocabulary in which the post-refining (PL)
argument of Proposition 12.11 and Proposition 12.13 is stated and counted.
It sits below both `Boltzmann/Molecule/Cutting/PLAscentRecursion.lean`, which
PROVES the ascent, and `Boltzmann/Molecule/Cutting/Prop1213Bounds.lean`,
which consumes it.  Nothing here is new: every declaration was moved out of
`Prop1213Bounds.lean` unchanged, so that the recursion no longer depends on
that file, which can now depend on the recursion instead.

## Remark 10.5, printed page 98, verbatim

> "**Remark 10.5.**  Let `A` be a layer interval `M_[l1:l2]` (Definition
> 10.3), or any union of connected components of a layer interval, or the same
> for thin layers (defined in Definition 12.8 below).  It is easy to see that:
> for any atoms `n`, `n'` in `A` that belong to the same particle line, and any
> atom `m` in the same particle line between `n` and `n'`, we must have `m` in
> `A`.  This implies that (i) any particle line `p` can intersect at most one
> component of `A`, and (ii) if two particle lines `p1`, `p2` are both
> connected to a particle line `p` via `A` (Definition 3.19), then `p1` and
> `p2` are also connected via `A`."

Clause (i) is `b1213Remark105` below.

## The (PL) argument, printed pages 141 and 144, verbatim

> "by repeating the (PL) argument using Proposition 12.9 (3), (6) and (7) as
> in the proof of (12.17) in Proposition 12.11, we can bound the number of
> components of `M`, `M~_>zU` and `M~_>zD` by `|H| + (2 Gamma + 4) R`"

`b1213PLAscent` below reads that sentence as a bound on the EXCEPTIONS of the
ascent: the components of the atom set that reach no particle line of the
target set and are not accounted for by an auxiliary atom set `extra`.  The
complementary bound `|H|` on the remaining components is
`b1213NatCardMeetsLine_le`, proved here from Remark 10.5(i).

## What this file proves, and what it assumes

Proved here: the component count as a `Nat.card`
(`b1213BondComponentNumber_eq`), its vanishing on the empty atom set and its
subadditivity over a finite union
(`b1213BondComponentNumber_biUnion_le`, out of
`forestUnion_componentNumber_le_add`), the two counting lemmas
`b1213NatCardMeetsLine_le` and `b1213NatCardMeetsSet_le`, and two generic
`Nat.card` estimates.

Assumed here: nothing.  `b1213Remark105` and `b1213PLAscent` are
DEFINITIONS, propositions that callers may hypothesize, not hypotheses of
this file.  `b1213PLAscent` is no longer a gap of the development at all:
`ascPLAscentOfRefinement` of
`Boltzmann/Molecule/Cutting/PLAscentRecursion.lean` proves it from printed
inputs, and `Boltzmann/Molecule/Cutting/Prop1213Bounds.lean` discharges all
six of its occurrences in Proposition 12.13 that way.  Remark 10.5(i)
remains a named hypothesis wherever it is used, as the paper's own
justification for it -- that a particle line cannot leave and re-enter a
layer interval -- is not formalized in this development.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

/-! ## Counting connected components

The printed counting uses `bondComponentNumber` through `Nat.card` of
subtypes of the component type, so that an exception count is always the
cardinality of an explicit finite collection. -/

/-- The component count as a `Nat.card`. -/
theorem b1213BondComponentNumber_eq (M : RawIncidence) (A : Finset M.Atom) :
    M.bondComponentNumber A = Nat.card (M.BondComponent A) := by
  classical
  rw [bondComponentNumber, Nat.card_eq_fintype_card]

/-- A subcollection of a finite type injecting into a `Finset` is no larger
than that `Finset`. -/
theorem b1213NatCardLe_card {alpha beta : Type*} [Finite alpha]
    (P : alpha → Prop) (t : Finset beta) (f : {a : alpha // P a} → beta)
    (hmem : ∀ x, f x ∈ t) (hinj : Function.Injective f) :
    Nat.card {a : alpha // P a} ≤ t.card := by
  classical
  have hinj' : Function.Injective
      (fun x : {a : alpha // P a} => (⟨f x, hmem x⟩ : {b // b ∈ t})) :=
    fun x y hxy => hinj (congrArg Subtype.val hxy)
  have ht : Nat.card {b : beta // b ∈ t} = t.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe t
  have hle := Nat.card_le_card_of_injective _ hinj'
  rwa [ht] at hle

/-- Splitting a finite type by a property. -/
theorem b1213NatCardSplit {alpha : Type*} [Finite alpha] (P : alpha → Prop) :
    Nat.card alpha ≤
      Nat.card {a : alpha // P a} + Nat.card {a : alpha // ¬ P a} := by
  classical
  rw [← Nat.card_sum]
  exact le_of_eq (Nat.card_congr (Equiv.sumCompl P)).symm

/-- The empty atom set has no connected components. -/
theorem b1213BondComponentNumber_empty (M : RawIncidence) :
    M.bondComponentNumber (∅ : Finset M.Atom) = 0 := by
  classical
  haveI : IsEmpty (M.BondComponent (∅ : Finset M.Atom)) :=
    ⟨fun c => absurd (Quotient.out c).2 (Finset.notMem_empty _)⟩
  simp [bondComponentNumber]

/-- **Subadditivity of the component count over a finite union.**  Iterating
`forestUnion_componentNumber_le_add` over a `Finset` of parts. -/
theorem b1213BondComponentNumber_biUnion_le {iota : Type*} [DecidableEq iota]
    (M : RawIncidence) (s : Finset iota) (f : iota → Finset M.Atom) :
    M.bondComponentNumber (s.biUnion f) ≤
      ∑ i ∈ s, M.bondComponentNumber (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.b1213BondComponentNumber_empty]
  | @insert a s hnotmem ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hnotmem]
      exact le_trans (M.forestUnion_componentNumber_le_add _ _)
        (Nat.add_le_add_left ih _)

/-- **Remark 10.5(i)**, printed page 98, verbatim:

> "any particle line `p` can intersect at most one component of `A`."

The printed remark holds for a layer interval, for a union of connected
components of a layer interval, and for the same notions built from thin
layers; every atom set it is used for below is of one of those shapes.

This is an ASSUMPTION here, not a theorem: the printed justification is the
sentence before it, that a particle line cannot leave and re-enter a layer
interval, which this development does not formalize. -/
def b1213Remark105 (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ (p : M.Line) (c d : M.BondComponent A),
    M.LineIntersectsAtomSet (M.componentOfClass A c) p →
      M.LineIntersectsAtomSet (M.componentOfClass A d) p → c = d

/-- The components of `A` that some particle line of `lines` meets are at
most `lines.card` many, by Remark 10.5(i). -/
theorem b1213NatCardMeetsLine_le (M : RawIncidence) (A : Finset M.Atom)
    (lines : Finset M.Line) (huniq : M.b1213Remark105 A) :
    Nat.card {c : M.BondComponent A //
        ∃ p ∈ lines, M.LineIntersectsAtomSet (M.componentOfClass A c) p}
      ≤ lines.card := by
  classical
  refine b1213NatCardLe_card _ lines (fun x => x.2.choose)
    (fun x => x.2.choose_spec.1) ?_
  intro x y hxy
  have hEq : x.2.choose = y.2.choose := hxy
  refine Subtype.ext (huniq x.2.choose x.1 y.1 x.2.choose_spec.2 ?_)
  rw [hEq]
  exact y.2.choose_spec.2

/-- The components of `B` that meet a subset `S` are at most `#comp(S)`
many: every such component contains a whole component of `S`. -/
theorem b1213NatCardMeetsSet_le (M : RawIncidence) {S B : Finset M.Atom}
    (hSB : S ⊆ B) :
    Nat.card {c : M.BondComponent B // ∃ a ∈ S, a ∈ M.componentOfClass B c}
      ≤ M.bondComponentNumber S := by
  classical
  have hrep : ∀ d : M.BondComponent S,
      ∃ a ∈ S, a ∈ M.componentOfClass B (M.forestUnionInclComponent hSB d) := by
    intro d
    refine ⟨(M.bondComponentRepresentative S d).1,
      (M.bondComponentRepresentative S d).2, ?_⟩
    rw [M.mem_componentOfClass]
    exact ⟨hSB (M.bondComponentRepresentative S d).2, rfl⟩
  have hsurj : Function.Surjective
      (fun d : M.BondComponent S =>
        (⟨M.forestUnionInclComponent hSB d, hrep d⟩ :
          {c : M.BondComponent B //
            ∃ a ∈ S, a ∈ M.componentOfClass B c})) := by
    rintro ⟨c, a, haS, hac⟩
    rw [M.mem_componentOfClass] at hac
    obtain ⟨haB, hEq⟩ := hac
    refine ⟨M.atomBondComponent S ⟨a, haS⟩, ?_⟩
    refine Subtype.ext ?_
    show M.forestUnionInclComponent hSB (M.atomBondComponent S ⟨a, haS⟩) = c
    rw [M.forestUnion_inclComponent_atom hSB ⟨a, haS⟩]
    exact hEq
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rwa [← M.b1213BondComponentNumber_eq S] at hle

/-! ## The (PL) ascent, stated here and proved above -/

/-- The components of `A` that meet no particle line of `lines` and contain no
atom of `extra`. -/
noncomputable def b1213PLExceptionalNumber (M : RawIncidence)
    (A : Finset M.Atom) (lines : Finset M.Line) (extra : Finset M.Atom) :
    ℕ :=
  Nat.card {c : M.BondComponent A //
    (∀ p ∈ lines, ¬ M.LineIntersectsAtomSet (M.componentOfClass A c) p) ∧
      ∀ a ∈ extra, a ∉ M.componentOfClass A c}

/-- **The post-refining (PL) argument**, printed pages 141 and 144, verbatim:

> "by repeating the (PL) argument using Proposition 12.9 (3), (6) and (7) as
> in the proof of (12.17) in Proposition 12.11, we can bound the number of
> components of `M`, `M~_>zU` and `M~_>zD` by `|H| + (2 Gamma + 4) R`"

and, for a component `X` of a thin layer interval that meets no thin layer of
the refined layer `l1`,

> "it must intersect some thin layer `M~_(l',k)` for `l' <= l1 - 1`, which
> allows us to repeat the (PL) argument using Proposition 12.9 (3), (6) and
> (7)."

Read as a bound on the EXCEPTIONS of the ascent: the components of `A` that
reach no particle line of `lines` and are not accounted for by `extra` number
at most `bound`, which the printed argument takes to be `(2 Gamma + 4) R`.
The complementary bound `|H|` on the remaining components is PROVED above
as `b1213NatCardMeetsLine_le`, out of Remark 10.5(i).

This is a DEFINITION, not an assumption.  It used to be the one step of the
printed proof of Proposition 12.13 that was assumed; it is now PROVED, by
`ascPLAscentOfRefinement` of
`Boltzmann/Molecule/Cutting/PLAscentRecursion.lean`, and every one of its six
occurrences in Proposition 12.13 is discharged in
`Boltzmann/Molecule/Cutting/Prop1213Bounds.lean`. -/
def b1213PLAscent (M : RawIncidence) (A : Finset M.Atom)
    (lines : Finset M.Line) (extra : Finset M.Atom) (bound : ℕ) : Prop :=
  M.b1213PLExceptionalNumber A lines extra ≤ bound

end RawIncidence

end Boltzmann.Molecule
