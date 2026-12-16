module

public import Boltzmann.Molecule.Proposition325SourceExactFRootFiberEnumerationBoundary
public import Boltzmann.Molecule.Remark513Normalization

/-!
# Corrected truncation classes on the literal equation-(3.20) root fiber

Source: arXiv:2408.07818v3, Definitions 3.3 and 3.20(4), and equation
(3.20), pages 26, 32 and 34. This uses ExactIsFTruncationErrorRepresentative,
including complete raw-line lifespan coverage, rather than the legacy
predicate currently used by Proposition325ExactRootFiberEquation320.

Taking the quotient after fixing the literal roots is proved equivalent
to taking the same fixed-root fiber of the corrected quotient. The map
keeps the original labeled molecule and its exact root labels; no relabeling,
global enumeration, factorial normalization or legacy-predicate equivalence
is involved. A supplied enumeration of the corrected root-fixed quotient
therefore transports constructively to this fiber. Finiteness itself and
the physical inequality (3.20) are separate obligations, not inputs hidden
inside a claimed proof of that inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- The corrected quotient with the literal root labels fixed to H. -/
abbrev Section15ExactTruncationRootFiber
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :=
  Definition320RootFiber
    (MoleculeData.ExactIsFTruncationErrorRepresentative parameters) H

/-- The SAME corrected representatives, restricted before taking the
Definition-3.3 quotient. Non-root labels are not bounded or normalized. -/
abbrev Section15ExactTruncationRootQuotient
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :=
  Quotient (representativeSetoid fun M =>
    MoleculeData.ExactIsFTruncationErrorRepresentative parameters M ∧
      M.labels.rootLabelSet M.data.layers = H)

/-- Positive summation layers and the terminal A_L cap are retained
literally, without replacing them by zero layers or A_ell. -/
abbrev Section15Equation320ExactTruncationFiber
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)) :=
  Section15ExactTruncationRootFiber (parameters.fParameters ell)
    (paperParticleLabelSet s.1)

/-- Forget only the representative-level root proof; keep its original
molecule and the exact same corrected quotient class. -/
def section15ExactTruncationRootQuotientToFiber
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :
    Section15ExactTruncationRootQuotient parameters H →
      Section15ExactTruncationRootFiber parameters H :=
  Quotient.lift (fun M => ⟨Quotient.mk _ ⟨M.1, M.2.1⟩, M.2.2⟩)
    (fun _ _ equivalent => Subtype.ext (Quotient.sound equivalent))

theorem section15ExactTruncationRootQuotientToFiber_bijective
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :
    Function.Bijective (section15ExactTruncationRootQuotientToFiber parameters H) := by
  constructor
  · intro first second
    refine Quotient.inductionOn₂ first second ?_
    intro a b equal
    apply Quotient.sound
    change LabeledMoleculeEquivalent a.1 b.1
    have classes : (Quotient.mk _ ⟨a.1, a.2.1⟩ : ExactDefinition320FTruncationError parameters) =
        Quotient.mk _ ⟨b.1, b.2.1⟩ := congrArg Subtype.val equal
    exact Quotient.exact classes
  · intro fiber
    let representative := Quotient.out fiber.1
    have roots : representative.1.labels.rootLabelSet representative.1.data.layers = H := by
      have exactRoots := fiber.2
      rw [← Quotient.out_eq fiber.1] at exactRoots
      exact exactRoots
    refine ⟨Quotient.mk _ ⟨representative.1, representative.2, roots⟩, ?_⟩
    exact Subtype.ext (Quotient.out_eq fiber.1)

/-- A genuine carrier equivalence, proved without a legacy identification
or any class-finiteness hypothesis. -/
def section15ExactTruncationRootQuotientEquivFiber
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :
    Section15ExactTruncationRootQuotient parameters H ≃
      Section15ExactTruncationRootFiber parameters H :=
  Equiv.ofBijective (section15ExactTruncationRootQuotientToFiber parameters H)
    (section15ExactTruncationRootQuotientToFiber_bijective parameters H)

/-- Enumeration transport along the proved corrected-carrier equivalence.
This is conditional only on enumerating its explicitly named source
quotient; it does not assert that either corrected carrier is finite. -/
def section15ExactTruncationRootEnumeration
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ)
    (enumeration : FiniteEnumeration (Section15ExactTruncationRootQuotient parameters H)) :
    FiniteEnumeration (Section15ExactTruncationRootFiber parameters H) where
  card := enumeration.card
  equiv := enumeration.equiv.trans (section15ExactTruncationRootQuotientEquivFiber parameters H)

/-- Every representative selected from the corrected fiber has the literal
root set H and satisfies the corrected full-lifespan predicate. -/
theorem section15ExactTruncationRootFiber_out
    {parameters : MoleculeData.Definition320Parameters} {H : Finset ℕ}
    (fiber : Section15ExactTruncationRootFiber parameters H) :
    MoleculeData.ExactIsFTruncationErrorRepresentative parameters (Quotient.out fiber.1).1 ∧
      (Quotient.out fiber.1).1.labels.rootLabelSet (Quotient.out fiber.1).1.data.layers = H := by
  refine ⟨(Quotient.out fiber.1).2, ?_⟩
  have exactRoots := fiber.2
  rw [← Quotient.out_eq fiber.1] at exactRoots
  exact exactRoots

/-- The positive paper root cardinality counts actual distinct original
root particle lines, not an unrelated Fin s replacement. -/
theorem section15Equation320ExactTruncationFiber_root_le_lines
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L}
    {s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)}
    (fiber : Section15Equation320ExactTruncationFiber parameters ell s) :
    s.1 ≤ (Quotient.out fiber.1).1.data.incidence.particleLineNumber := by
  exact rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
    (Quotient.out fiber.1).1 s.1 (section15ExactTruncationRootFiber_out fiber).2

end
end Boltzmann.Molecule
