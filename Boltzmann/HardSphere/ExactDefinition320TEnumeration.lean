module

public import Boltzmann.Molecule.FiniteEnumerationOfFinite
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite

/-!
# An enumeration of the exact Definition-3.20 `T` quotient

The Proposition-3.25 enumeration packages ask for a `FiniteEnumeration` of
each class family.  The finiteness this development proves lives on the
hard-sphere side, on the Definition-5.11 quotients.  The one quotient-level
bridge between the two sides carries the one-root Definition-5.11 class to
the *exact* Definition-3.20 `T` quotient, under the explicit compatibility
data of `Definition57320ExactTCompatibility`.

Composing them gives an enumeration of `ExactDefinition320T`, conditional on
that compatibility.

This is not the carrier the enumeration packages ask for.  They ask for
`Definition320T`, whose clusters are a quotient of retained `C`-atoms and so
have no representative for a particle line that occurs in the layer but meets
no retained `C`-atom -- the defect `ExactDefinition320` was written to
repair.  No comparison between the two carriers exists in this development,
and none is assumed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- **The exact Definition-3.20 `T` quotient is finite**, under the explicit
compatibility data relating it to the one-root Definition-5.11 class.

The hypothesis is the development's existing one: numerical parameter
agreement together with the implication that a Definition-5.7 representative
has no initial links. -/
theorem exactDefinition320T_finite
    (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (compatibility :
      Definition57320ExactTCompatibility parameters ell earlier) :
    Finite (ExactDefinition320T earlier) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  exact Finite.of_equiv _
    (definition511TEquivExactDefinition320T parameters ell earlier
      compatibility)

/-- An explicit enumeration of the exact Definition-3.20 `T` quotient, in the
shape the Proposition-3.25 enumeration packages consume.

It does not fill any field of those packages: their `t` field is indexed by
`Definition320T`, not by this carrier. -/
noncomputable def exactDefinition320TEnumeration
    (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (compatibility :
      Definition57320ExactTCompatibility parameters ell earlier) :
    FiniteEnumeration (ExactDefinition320T earlier) :=
  letI : Finite (ExactDefinition320T earlier) :=
    exactDefinition320T_finite parameters ell earlier compatibility
  FiniteEnumeration.ofFinite _

end Boltzmann.HardSphere
