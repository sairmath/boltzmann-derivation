module

public import Boltzmann.Molecule.Section10.RealScaleErrorSource

/-!
# The entire original real error-F root fiber is finite

Use the accepted narrow-replacement real source and its OWN original
representative setoid and literal root labels. The source-to-existing-bounded
error bridge supplies the SAME old raw-code bounds. Reuse the proved old
full labeled code decoder; no new incidence reconstruction or unrelated
family equality is assumed. Every fixed-root original class is encoded,
without a supplied enumeration or a fixed-size/rho restriction.

This supplies finiteness and complete enumeration, not yet the logarithmic
Proposition-7.2 cardinality estimate or any geometric integral bound.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

/-- The complete literal-root quotient of the original real error source. -/
abbrev RealScaleErrorFRootFiber (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) :=
  Definition320RootFiber (RealScaleErrorFClauses scales Gamma ell) H

/-- The chosen original representative has the SAME literal root labels. -/
theorem realScaleError_rootLabelSet_out_eq
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {H : Finset ℕ}
    (fiber : RealScaleErrorFRootFiber scales Gamma ell H) :
    (Quotient.out fiber.1).1.labels.rootLabelSet
      (Quotient.out fiber.1).1.data.layers = H := by
  have roots := fiber.2
  rw [← Quotient.out_eq fiber.1] at roots
  exact roots

/-- Encode original real classes with the existing complete bounded-error
raw code. The original representative and every literal label remain. -/
def realScaleErrorRootFiberCode
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {H : Finset ℕ}
    (fiber : RealScaleErrorFRootFiber scales Gamma ell H) :
    ExactFRootFiberCode (scales.ceilParameters Gamma ell) H :=
  exactFErrorRepresentativeCode
    ⟨(Quotient.out fiber.1).1, (Quotient.out fiber.1).2.toExactBoundedRepresentative⟩
    (realScaleError_rootLabelSet_out_eq fiber)

/-- The existing full labeled decoder makes this an injection of the
ORIGINAL real-source quotient, not merely a code for an auxiliary class. -/
theorem realScaleErrorRootFiberCode_injective
    (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) :
    Function.Injective (realScaleErrorRootFiberCode
      (scales := scales) (Gamma := Gamma) (ell := ell) (H := H)) := by
  intro first second equal
  apply Subtype.ext
  have equivalent := labeledMoleculeEquivalent_of_exactFErrorRepresentativeCode_eq
    ⟨(Quotient.out first.1).1, (Quotient.out first.1).2.toExactBoundedRepresentative⟩
    ⟨(Quotient.out second.1).1, (Quotient.out second.1).2.toExactBoundedRepresentative⟩
    (realScaleError_rootLabelSet_out_eq first) (realScaleError_rootLabelSet_out_eq second) equal
  calc
    first.1 = Quotient.mk _ (Quotient.out first.1) := (Quotient.out_eq first.1).symm
    _ = Quotient.mk _ (Quotient.out second.1) := Quotient.sound equivalent
    _ = second.1 := Quotient.out_eq second.1

/-- Every original real error-F class with the literal roots H belongs to
one finite carrier. No source-dependent cardinality estimate is assumed. -/
theorem realScaleErrorFRootFiber_finite
    (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) :
    Finite (RealScaleErrorFRootFiber scales Gamma ell H) := by
  letI : Finite (ExactFRootFiberCode (scales.ceilParameters Gamma ell) H) :=
    exactFRootFiberCode_finite (scales.ceilParameters Gamma ell) H
  exact Finite.of_injective _ (realScaleErrorRootFiberCode_injective scales Gamma ell H)

/-- Construct a complete duplicate-free enumeration of the entire original
real error-F root fiber from the proved finite code injection. -/
def realScaleErrorFRootEnumeration
    (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) :
    FiniteEnumeration (RealScaleErrorFRootFiber scales Gamma ell H) := by
  letI := realScaleErrorFRootFiber_finite scales Gamma ell H
  exact FiniteEnumeration.ofFinite _

end
end Boltzmann.Molecule.Section10
