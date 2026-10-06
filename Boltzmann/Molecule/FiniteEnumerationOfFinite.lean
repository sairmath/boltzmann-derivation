module

public import Boltzmann.Molecule.CumulantFormula

/-!
# Enumerations from finiteness

`FiniteEnumeration` is an explicit `card` together with an equivalence
`Fin card ≃ alpha`.  Every finiteness theorem in this development produces a
`Finite` instance instead, and nothing converted between the two.

This module supplies the conversion.  It uses choice, so the enumeration it
produces is noncomputable and its `card` is `Nat.card`.

It does not make any particular enumeration package inhabitable.  In
particular the global Definition-3.20 `F` quotient is provably infinite as
soon as one admissible representative has a nonempty root-label set, so no
enumeration of it exists at all -- see
`Proposition325GlobalFClassEnumerationObstruction`.
-/

@[expose] public section

namespace Boltzmann.Molecule

/-- Any finite type carries an enumeration.  The `card` is `Nat.card`, and
the equivalence comes from choice. -/
noncomputable def FiniteEnumeration.ofFinite (alpha : Type*) [Finite alpha] :
    FiniteEnumeration alpha where
  card := Nat.card alpha
  equiv := (Finite.equivFin alpha).symm

@[simp] theorem FiniteEnumeration.ofFinite_card (alpha : Type*)
    [Finite alpha] : (FiniteEnumeration.ofFinite alpha).card = Nat.card alpha :=
  rfl

end Boltzmann.Molecule
