module

public import Boltzmann.Molecule.Recollision
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# The induced bond multigraph for recollision number

Definition 3.13 counts an induced undirected bond multigraph while retaining
literal bond identities.  This file packages that graph explicitly and proves
that its circuit rank is the existing `RawIncidence.recollisionNumber`.
Loops and parallel bonds remain in the edge carrier; only connectivity
forgets their identities.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace RawIncidence

noncomputable section

/-- The literal bond multigraph induced on a finite atom set. -/
def inducedBondMultigraph (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    FiniteUndirectedMultigraph (M.AtomIn A) (M.BondIn h A) where
  endpoints := fun bond => Sym2.mk
    ⟨h.parentAtom bond.1, (M.mem_bondsWithin h A bond.1).mp bond.2 |>.1⟩
    ⟨h.childAtom bond.1, (M.mem_bondsWithin h A bond.1).mp bond.2 |>.2⟩

/-- The explicit induced multigraph and `BondConnectsWithin` have the same
edge incidence. -/
theorem inducedBondMultigraph_connects_iff (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (bond : M.BondIn h A) (first second : M.AtomIn A) :
    (M.inducedBondMultigraph h A).Connects bond first second ↔
      M.BondConnectsWithin h A bond first second := by
  unfold FiniteUndirectedMultigraph.Connects inducedBondMultigraph
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩)
    · exact Or.inl
        ⟨congrArg Subtype.val hfirst, congrArg Subtype.val hsecond⟩
    · exact Or.inr
        ⟨congrArg Subtype.val hfirst, congrArg Subtype.val hsecond⟩
  · rintro (hconnects | hconnects)
    · exact Or.inl ⟨Subtype.ext hconnects.1, Subtype.ext hconnects.2⟩
    · exact Or.inr ⟨Subtype.ext hconnects.1, Subtype.ext hconnects.2⟩

/-- Multigraph adjacency is exactly the bond adjacency relation already used
in the definition of the recollision component quotient. -/
theorem inducedBondMultigraph_adjacent_iff (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (first second : M.AtomIn A) :
    (M.inducedBondMultigraph h A).Adjacent first second ↔
      M.BondAdjacent first.1 second.1 := by
  rw [M.bondAdjacent_iff_exists_bondIn_connects h A]
  exact exists_congr fun bond => M.inducedBondMultigraph_connects_iff
    h A bond first second

/-- Connectivity in the explicit induced multigraph is exactly
`SameBondComponentWithin`. -/
theorem inducedBondMultigraph_sameComponent_iff (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (first second : M.AtomIn A) :
    (M.inducedBondMultigraph h A).SameComponent first second ↔
      M.SameBondComponentWithin A first second := by
  constructor
  · intro hsame
    induction hsame with
    | rel first second hadjacent =>
        exact Relation.EqvGen.rel _ _
          ((M.inducedBondMultigraph_adjacent_iff h A first second).mp
            hadjacent)
    | refl vertex => exact Relation.EqvGen.refl vertex
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hsame
    induction hsame with
    | rel first second hadjacent =>
        exact Relation.EqvGen.rel _ _
          ((M.inducedBondMultigraph_adjacent_iff h A first second).mpr
            hadjacent)
    | refl vertex => exact Relation.EqvGen.refl vertex
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Exact equivalence between the component quotient of the explicit
multigraph and the component quotient used in `recollisionNumber`. -/
def inducedBondMultigraphComponentEquiv (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    (M.inducedBondMultigraph h A).Component ≃ M.BondComponent A where
  toFun := Quotient.map id fun first second hsame =>
    (M.inducedBondMultigraph_sameComponent_iff h A first second).mp hsame
  invFun := Quotient.map id fun first second hsame =>
    (M.inducedBondMultigraph_sameComponent_iff h A first second).mpr hsame
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro vertex
    rfl
  right_inv component := by
    refine Quotient.inductionOn component ?_
    intro vertex
    rfl

/-- Definition 3.13's recollision number is the circuit rank of the literal
induced bond multigraph. -/
theorem inducedBondMultigraph_circuitRank_eq_recollisionNumber
    (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) :
    (M.inducedBondMultigraph h A).circuitRank =
      M.recollisionNumber h A := by
  letI : DecidableRel (M.bondComponentSetoid A).r := Classical.decRel _
  letI : Fintype (M.BondComponent A) :=
    Quotient.fintype (M.bondComponentSetoid A)
  unfold FiniteUndirectedMultigraph.circuitRank recollisionNumber
    bondComponentNumber
  rw [M.card_bondIn, M.card_atomIn,
    Fintype.card_congr (M.inducedBondMultigraphComponentEquiv h A)]

end

end RawIncidence

end Boltzmann.Molecule
