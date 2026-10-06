module

public import Boltzmann.Molecule.Proposition325ExactRootFiberEnumerationBoundary
public import Boltzmann.Molecule.FiniteEnumerationOfFinite
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite

/-!
# The Definition-5.11 regular quotient is a fixed-root fibre

The Proposition-3.25 enumeration obstruction is confined to the root labels:
the global Definition-3.20 `F` quotient is infinite only because root labels
can be renamed, and what the paper's sums range over is one fixed-root fibre.
Nothing in this development proves such a fibre finite; the root-fibre
boundary module says so explicitly.

On the Definition-5.7 side the situation is different.  Its regular
representative predicate pins the root labels to the initial segment `[s]`
outright, so the Definition-5.11 quotient *is* the fibre over that root
carrier, and its finiteness is already known unconditionally.  This module
records that identification and the enumeration it yields.

The enumeration packages ask for the fibre of a different predicate --
`MoleculeData.IsFRepresentative` -- and no bridge between the two `F`
predicates exists in this development.  The only representative-level bridge
is the `T` one at `s = 1`, and it lands on the exact Definition-3.20 variant.
So nothing here fills a package field.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- **Every Definition-5.11 regular class has root-label set `[s]`.**

The regular representative predicate contains Definition 5.7's clause that
the root labels are the initial segment of length `s`. -/
theorem classRootLabelSet_definition511F
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511F parameters ell s) :
    classRootLabelSet moleculeClass = paperParticleLabelSet s := by
  refine Quotient.inductionOn moleculeClass ?_
  intro M
  exact M.2.1.2.2.1

/-- **The Definition-5.11 regular quotient is exactly its own fixed-root
fibre**, the fibre over `[s]`.  The fibre condition is not a restriction
here: it holds of every class. -/
noncomputable def definition511FEquivRootFiber
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition511F parameters ell s ≃
      Definition320RootFiber
        (Definition57ExactIsFRepresentative parameters ell s)
        (paperParticleLabelSet s) :=
  (Equiv.subtypeUnivEquiv
    (classRootLabelSet_definition511F parameters ell s)).symm

/-- The fixed-root fibre of the Definition-5.7 regular predicate is finite.
One line on top of the unconditional finiteness of the quotient. -/
theorem definition511FRootFiber_finite
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Finite
      (Definition320RootFiber
        (Definition57ExactIsFRepresentative parameters ell s)
        (paperParticleLabelSet s)) := by
  letI : Finite (Definition511F parameters ell s) := definition511F_finite
  exact Finite.of_equiv _ (definition511FEquivRootFiber parameters ell s)

/-- An explicit enumeration of that fixed-root fibre.

It fills no field of `Proposition325ExactRootFiberClassEnumerations`: those
fields are fibres of `MoleculeData.IsFRepresentative`, a different
predicate. -/
noncomputable def definition511FRootFiberEnumeration
    (parameters : Definition57Parameters) (ell s : ℕ) :
    FiniteEnumeration
      (Definition320RootFiber
        (Definition57ExactIsFRepresentative parameters ell s)
        (paperParticleLabelSet s)) :=
  letI := definition511FRootFiber_finite parameters ell s
  FiniteEnumeration.ofFinite _

end Boltzmann.HardSphere
