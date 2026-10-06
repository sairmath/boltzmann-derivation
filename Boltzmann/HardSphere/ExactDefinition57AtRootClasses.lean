module

public import Boltzmann.HardSphere.ExactDefinition57Definition320RegularFBaseBridge
public import Boltzmann.HardSphere.PenroseClasses
public import Boltzmann.Molecule.CumulantFormula

/-!
# Arbitrary-root Definition-5.11 classes

Equation (5.87), printed page 57, sums over Definition-3.3 equivalence
classes of the one-layer Definition-5.7 representatives.  The displayed
root set at each layer is a literal `H_k`, not necessarily the initial
segment `[s]` used by the original Definition-5.7 implementation.

This file quotients the arbitrary-root representative carrier introduced by
the regular-F base bridge.  Every class retains its displayed literal root
finset.  At `H = Finset.Icc 1 s`, an explicit quotient equivalence records
compatibility with the existing Definition-5.11 implementation and commutes
with the two representative class constructors.

The quotient relation still preserves only the Definition-3.3 data.  In
particular, this module does not claim that a previous-layer label set carried
by non-root lines is pointwise invariant on a coarse quotient class, and it
constructs no dependent sequence or equation-(5.88) gluing map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Definition-3.3 equivalence restricted to exact regular Definition-5.7
representatives with an arbitrary literal root-label set. -/
abbrev definition57ExactFAtRootRepresentativeSetoid
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :=
  representativeSetoid
    (Definition57ExactIsFRepresentativeAtRoot parameters ell H)

/-- The arbitrary-literal-root form of Definition 5.11's regular quotient. -/
abbrev Definition511FAtRoot
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :=
  Quotient (definition57ExactFAtRootRepresentativeSetoid parameters ell H)

/-- Send an arbitrary-root exact regular representative to its
Definition-5.11 class. -/
def definition511FAtRootClass
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ)
    (M : Definition57ExactFAtRoot parameters ell H) :
    Definition511FAtRoot parameters ell H :=
  Quotient.mk _ M

/-- Two arbitrary-root representatives define the same class exactly when
their underlying labeled molecules are Definition-3.3 equivalent. -/
theorem definition511FAtRootClass_eq_iff
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ)
    (first second : Definition57ExactFAtRoot parameters ell H) :
    definition511FAtRootClass parameters ell H first =
        definition511FAtRootClass parameters ell H second ↔
      LabeledMoleculeEquivalent first.1 second.1 := by
  exact Quotient.eq_iff_equiv

/-- Every arbitrary-root Definition-5.11 regular class has exactly the
displayed literal root-label set. -/
theorem classRootLabelSet_definition511FAtRoot
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ)
    (moleculeClass : Definition511FAtRoot parameters ell H) :
    classRootLabelSet moleculeClass = H := by
  refine Quotient.inductionOn moleculeClass ?_
  intro M
  exact definition57ExactFAtRoot_rootLabelSet_eq M

/-- The arbitrary-root quotient at `[1, s]` is canonically equivalent to
the existing Definition-5.11 implementation. -/
noncomputable def definition511FAtRootIccEquiv
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition511FAtRoot parameters ell (Finset.Icc 1 s) ≃
      Definition511F parameters ell s :=
  Quotient.congr
    (definition57ExactFAtRootIccEquiv parameters ell s)
    (fun _ _ ↦ Iff.rfl)

/-- The quotient equivalence commutes with the two representative class
constructors. -/
@[simp]
theorem definition511FAtRootIccEquiv_mk
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFAtRoot parameters ell (Finset.Icc 1 s)) :
    definition511FAtRootIccEquiv parameters ell s
        (definition511FAtRootClass parameters ell (Finset.Icc 1 s) M) =
      definition511FClass parameters ell s
        (definition57ExactFAtRootIccEquiv parameters ell s M) := by
  rfl

/-- The quotient equivalence preserves the literal root-label finset; it
does not replace it by a cardinality or a normalized carrier. -/
theorem definition511FAtRootIccEquiv_classRootLabelSet
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass :
      Definition511FAtRoot parameters ell (Finset.Icc 1 s)) :
    classRootLabelSet
        (definition511FAtRootIccEquiv parameters ell s moleculeClass) =
      classRootLabelSet moleculeClass := by
  refine Quotient.inductionOn moleculeClass ?_
  intro M
  rfl

end

end Boltzmann.HardSphere
