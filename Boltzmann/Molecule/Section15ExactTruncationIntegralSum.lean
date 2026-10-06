module

public import Boltzmann.Molecule.Section15ExactTruncationRootFinite

/-!
# Corrected, exact-root class contribution in equation (3.20)

Source: arXiv:2408.07818v3, Definitions 3.3, 3.20(4), 3.23 and
equation (3.20), printed pages 26, 32--34. The class sum below uses the
proved-finite CORRECTED truncation fiber, positive layers, and exactly
the original roots [s] for 1 <= s <= A_L. It does not use the legacy
IsFTruncationErrorRepresentative or a global enumeration.

Numerical terms are the unsigned Definition-3.23 integrals of an explicit
coherent MoleculeClassIntegralRealization family. Representative independence
is proved only within that family, whose physical realization remains an
upstream dependency; unrelated semantic oracles are not identified. Reindexing
changes neither original root labels nor any factorial normalization.

Only the class contribution to the right-hand side is constructed. No error
function, equation-(3.20) hypothesis, physical error inequality, convergence
claim, or identification with the actual Definition-4.8 error is introduced.
The previous cumulative-error contribution requires its own source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open scoped BigOperators ENNReal

/-- A coherent actual-integral realization for every corrected class at
each queried positive layer and literal terminal-cap root carrier. -/
abbrev Section15ExactTruncationIntegralFamily (d : ℕ)
    (parameters : Proposition325Parameters) (fA : ApproximateOneParticleDensity d) :=
  ∀ (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L))
    (fiber : Section15Equation320ExactTruncationFiber parameters ell s),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA fiber.1

/-- The unsigned associated integral on the same original paper roots. -/
def section15ExactTruncationClassAbsolute
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {ell : PositiveCumulantLayerIndex parameters.L}
    {s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)}
    (fiber : Section15Equation320ExactTruncationFiber parameters ell s)
    (integral : MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA fiber.1)
    (z : PaperConfiguration d s.1) : ℝ :=
  integral.absolute (castLabelConfiguration fiber.2.symm z)

/-- The literal class norm in the corrected equation-(3.20) class sum. -/
def section15ExactTruncationClassL1
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {ell : PositiveCumulantLayerIndex parameters.L}
    {s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)}
    (fiber : Section15Equation320ExactTruncationFiber parameters ell s)
    (integral : MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA fiber.1) :
    ℝ≥0∞ :=
  paperConfigurationL1Norm (section15ExactTruncationClassAbsolute fiber integral)

/-- Any representative of this same corrected class computes the same
literal-root value using its member of the coherent realization family. -/
theorem section15ExactTruncationClassAbsolute_eq_representative
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {ell : PositiveCumulantLayerIndex parameters.L}
    {s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)}
    (fiber : Section15Equation320ExactTruncationFiber parameters ell s)
    (integral : MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA fiber.1)
    (M : LabeledMolecule)
    (satisfies : MoleculeData.ExactIsFTruncationErrorRepresentative (parameters.fParameters ell) M)
    (represents : Quotient.mk _ ⟨M, satisfies⟩ = fiber.1)
    (z : PaperConfiguration d s.1) :
    section15ExactTruncationClassAbsolute fiber integral z =
      (integral.representativeIntegralOracle M satisfies represents).absolute
        ((rootLabelSet_eq_class_of_represents M satisfies represents).trans fiber.2) z := by
  rw [section15ExactTruncationClassAbsolute, MoleculeClassIntegralRealization.absolute,
    ← integral.absolute_representation_independent M satisfies represents]
  have cast_absolute {H K : Finset ℕ} (same : H = K)
      (realization : AssociatedIntegralRealization d parameters.epsilon parameters.tau fA M)
      (roots : M.labels.rootLabelSet M.data.layers = H)
      (configuration : LabelConfiguration d K) :
      realization.absolute roots (castLabelConfiguration same.symm configuration) =
        realization.absolute (roots.trans same) configuration := by
    subst K
    rfl
  exact cast_absolute fiber.2 _ _ z

/-- Thus the norm does not depend on which representative of this class
is displayed; no equality between unrelated realization families is assumed. -/
theorem section15ExactTruncationClassL1_eq_representative
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {ell : PositiveCumulantLayerIndex parameters.L}
    {s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)}
    (fiber : Section15Equation320ExactTruncationFiber parameters ell s)
    (integral : MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA fiber.1)
    (M : LabeledMolecule)
    (satisfies : MoleculeData.ExactIsFTruncationErrorRepresentative (parameters.fParameters ell) M)
    (represents : Quotient.mk _ ⟨M, satisfies⟩ = fiber.1) :
    section15ExactTruncationClassL1 fiber integral =
      paperConfigurationL1Norm (fun z =>
        (integral.representativeIntegralOracle M satisfies represents).absolute
          ((rootLabelSet_eq_class_of_represents M satisfies represents).trans fiber.2) z) := by
  unfold section15ExactTruncationClassL1
  congr 1
  funext z
  exact section15ExactTruncationClassAbsolute_eq_representative fiber integral M satisfies represents z

/-- The same exact-root class sum evaluated with any genuine finite
enumeration. Every term is an actual unsigned-integral norm, not a score. -/
def section15ExactTruncationEnumeratedL1Sum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    (integrals : Section15ExactTruncationIntegralFamily d parameters fA)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L))
    (enumeration : FiniteEnumeration (Section15Equation320ExactTruncationFiber parameters ell s)) :
    ℝ≥0∞ :=
  ∑ index : Fin enumeration.card,
    section15ExactTruncationClassL1 (enumeration.equiv index)
      (integrals ell s (enumeration.equiv index))

/-- Reindex only the same literal H fiber. The equivalence follows from
the two duplicate-free complete enumerations, not from a legacy carrier. -/
theorem section15ExactTruncationEnumeratedL1Sum_independent
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    (integrals : Section15ExactTruncationIntegralFamily d parameters fA)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L))
    (first second : FiniteEnumeration (Section15Equation320ExactTruncationFiber parameters ell s)) :
    section15ExactTruncationEnumeratedL1Sum integrals ell s first =
      section15ExactTruncationEnumeratedL1Sum integrals ell s second := by
  apply Fintype.sum_equiv (first.equiv.trans second.equiv.symm)
  intro index
  exact congrArg (fun fiber => section15ExactTruncationClassL1 fiber (integrals ell s fiber))
    (second.equiv.apply_symm_apply (first.equiv index)).symm

/-- The corrected numerical class sum using the enumeration CONSTRUCTED
from the source carrier bounds, not a supplied finiteness premise. -/
def section15ExactTruncationL1Sum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    (integrals : Section15ExactTruncationIntegralFamily d parameters fA)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)) : ℝ≥0∞ :=
  section15ExactTruncationEnumeratedL1Sum integrals ell s
    (section15Equation320ExactTruncationEnumerations parameters ell s)

theorem section15ExactTruncationL1Sum_eq_enumeration
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    (integrals : Section15ExactTruncationIntegralFamily d parameters fA)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L))
    (enumeration : FiniteEnumeration (Section15Equation320ExactTruncationFiber parameters ell s)) :
    section15ExactTruncationL1Sum integrals ell s =
      section15ExactTruncationEnumeratedL1Sum integrals ell s enumeration :=
  section15ExactTruncationEnumeratedL1Sum_independent integrals ell s _ enumeration

/-- Restrict roots before quotienting or afterwards: the proved corrected
carrier equivalence preserves the exact numerical terms and sum. -/
theorem section15ExactTruncationL1Sum_eq_rootQuotient
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    (integrals : Section15ExactTruncationIntegralFamily d parameters fA)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L))
    (enumeration : FiniteEnumeration (Section15ExactTruncationRootQuotient
      (parameters.fParameters ell) (paperParticleLabelSet s.1))) :
    section15ExactTruncationL1Sum integrals ell s =
      ∑ index : Fin enumeration.card,
        section15ExactTruncationClassL1
          (section15ExactTruncationRootQuotientToFiber _ _ (enumeration.equiv index))
          (integrals ell s (section15ExactTruncationRootQuotientToFiber _ _
            (enumeration.equiv index))) :=
  section15ExactTruncationL1Sum_eq_enumeration integrals ell s
    (section15ExactTruncationRootEnumeration _ _ enumeration)

/-- Exactly the finite class contribution to the right-hand side of
(3.20), summed over positive layers. This is not the physical inequality. -/
def section15Equation320ExactClassContribution
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    (integrals : Section15ExactTruncationIntegralFamily d parameters fA)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)) : ℝ≥0∞ :=
  ∑ ell : PositiveCumulantLayerIndex parameters.L,
    section15ExactTruncationL1Sum integrals ell s

/-- All-layer enumeration independence retains positive ell, the same s,
the original terminal cap A_L, and the original coordinate carrier [s]. -/
theorem section15Equation320ExactClassContribution_eq_enumerations
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    (integrals : Section15ExactTruncationIntegralFamily d parameters fA)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L))
    (enumerations : ∀ ell : PositiveCumulantLayerIndex parameters.L,
      FiniteEnumeration (Section15Equation320ExactTruncationFiber parameters ell s)) :
    section15Equation320ExactClassContribution integrals s =
      ∑ ell : PositiveCumulantLayerIndex parameters.L,
        section15ExactTruncationEnumeratedL1Sum integrals ell s (enumerations ell) := by
  apply Finset.sum_congr rfl
  intro ell _
  exact section15ExactTruncationL1Sum_eq_enumeration integrals ell s (enumerations ell)

end
end Boltzmann.Molecule
