module

public import Boltzmann.HardSphere.ExactPenroseEquation510BoundedDomain
public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactNaturality

/-!
# Bounded carrier-exact naturality of equation (5.29)

This module records the purely algebraic fixed-`N` bounded-domain bridge from
the equation-(5.29) presentation to carrier-exact equation (5.15).  Component
naturality remains an explicit boundary: no inhabitant is constructed here
from factor families, locality, carrier boundaries, or the hard-sphere
dynamics.  In particular, this file makes no geometric or dynamical existence
claim.

The assembled operator is obtained from a transport family and the two
complete multiplier components of equation (5.29).  Sign covariance follows
from the exact underlying molecule-data isomorphism, while covariance of the
two multiplication operators and their composition reuses the generic
operator-conjugation lemmas.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- A multiplier family on the normalized carriers of the fixed-`N` bounded
molecule domain. -/
abbrev Definition510Equation529BoundedCarrierExactMultiplierFamily
    (d N ell : ℕ) :=
  (M : Definition57BoundedOneLayerMolecule N ell) →
    Definition57Function
      (Boltzmann.Configuration d
        M.1.molecule.data.incidence.lineCount)

/-- The transport and the two complete multiplier components of equation
(5.29), restricted to the fixed-`N` bounded domain. -/
structure Definition510Equation529BoundedCarrierExactPresentation
    (d N ell : ℕ) where
  transport : Definition57BoundedCarrierExactPenroseFamily d N ell
  truncatedIndicator :
    Definition510Equation529BoundedCarrierExactMultiplierFamily d N ell
  allowedPrimeNoninteractionMultiplier :
    Definition510Equation529BoundedCarrierExactMultiplierFamily d N ell

namespace Definition510Equation529BoundedCarrierExactPresentation

variable {d N ell : ℕ}

/-- The literal bounded-domain equation-(5.29) composition. -/
def artificialPenroseOperator
    (presentation :
      Definition510Equation529BoundedCarrierExactPresentation d N ell) :
    Definition57BoundedCarrierExactPenroseFamily d N ell :=
  fun M =>
    overlapAtomSign M.1.molecule.data •
      (presentation.transport M).comp
        ((definition57MultiplicationOperator
            (presentation.truncatedIndicator M)).comp
          (definition57MultiplicationOperator
            (presentation.allowedPrimeNoninteractionMultiplier M)))

@[simp]
theorem artificialPenroseOperator_apply
    (presentation :
      Definition510Equation529BoundedCarrierExactPresentation d N ell)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (f : Definition57Function
      (Boltzmann.Configuration d
        M.1.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d
      M.1.molecule.data.incidence.lineCount) :
    presentation.artificialPenroseOperator M f z =
      overlapAtomSign M.1.molecule.data *
        presentation.transport M
          (fun z0 => presentation.truncatedIndicator M z0 *
            (presentation.allowedPrimeNoninteractionMultiplier M z0 *
              f z0)) z := by
  rfl

end Definition510Equation529BoundedCarrierExactPresentation

/-- O-atom parity is invariant under a bounded-domain relabeling.  Boundedness
is irrelevant to the proof; the underlying exact molecule-data isomorphism is
sufficient. -/
theorem overlapAtomSign_eq_of_boundedRelabeling
    {N ell : ℕ}
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target) :
    overlapAtomSign target.1.molecule.data =
      overlapAtomSign source.1.molecule.data :=
  overlapAtomSign_eq_of_moleculeDataIso relabeling.dataIso

/-- Componentwise covariance sufficient for bounded-domain equation (5.15).
The assembled operator covariance is deliberately not stored as a field. -/
structure Definition510Equation529BoundedCarrierExactComponentNaturality
    {d N ell : ℕ}
    (presentation :
      Definition510Equation529BoundedCarrierExactPresentation d N ell) :
    Prop where
  transport_covariant : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso)
        (presentation.transport target) =
      presentation.transport source
  truncatedIndicator_covariant : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
    presentation.truncatedIndicator target targetZ =
      presentation.truncatedIndicator source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  allowedPrimeNoninteractionMultiplier_covariant : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
    presentation.allowedPrimeNoninteractionMultiplier target targetZ =
      presentation.allowedPrimeNoninteractionMultiplier source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)

namespace Definition510Equation529BoundedCarrierExactComponentNaturality

variable {d N ell : ℕ}
  {presentation :
    Definition510Equation529BoundedCarrierExactPresentation d N ell}

/-- Covariance of the bounded truncated multiplier, lifted to multiplication
operators by the generic conjugation lemma. -/
theorem truncatedMultiplicationOperator_covariant
    (natural :
      Definition510Equation529BoundedCarrierExactComponentNaturality
        presentation)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target) :
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso)
        (definition57MultiplicationOperator
          (presentation.truncatedIndicator target)) =
      definition57MultiplicationOperator
        (presentation.truncatedIndicator source) :=
  definition57ConjugateLinearOperator_multiplicationOperator
    (definition57MoleculeDataIsoConfigurationEquiv (d := d)
      relabeling.dataIso)
    (presentation.truncatedIndicator source)
    (presentation.truncatedIndicator target)
    (natural.truncatedIndicator_covariant source target relabeling)

/-- Covariance of the bounded complete `AL'(F)` multiplier, lifted to
multiplication operators by the generic conjugation lemma. -/
theorem allowedPrimeMultiplicationOperator_covariant
    (natural :
      Definition510Equation529BoundedCarrierExactComponentNaturality
        presentation)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target) :
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso)
        (definition57MultiplicationOperator
          (presentation.allowedPrimeNoninteractionMultiplier target)) =
      definition57MultiplicationOperator
        (presentation.allowedPrimeNoninteractionMultiplier source) :=
  definition57ConjugateLinearOperator_multiplicationOperator
    (definition57MoleculeDataIsoConfigurationEquiv (d := d)
      relabeling.dataIso)
    (presentation.allowedPrimeNoninteractionMultiplier source)
    (presentation.allowedPrimeNoninteractionMultiplier target)
    (natural.allowedPrimeNoninteractionMultiplier_covariant
      source target relabeling)

/-- Componentwise covariance of the bounded equation-(5.29) presentation
implies the paper-correct fixed-`N` equation (5.15). -/
theorem artificialPenroseOperator_equation515
    (natural :
      Definition510Equation529BoundedCarrierExactComponentNaturality
        presentation) :
    Definition57BoundedEquation515CarrierExact d N ell
      presentation.artificialPenroseOperator := by
  intro source target relabeling
  let coordinate :
      Equiv
        (Boltzmann.Configuration d
          target.1.molecule.data.incidence.lineCount)
        (Boltzmann.Configuration d
          source.1.molecule.data.incidence.lineCount) :=
    definition57MoleculeDataIsoConfigurationEquiv (d := d)
      relabeling.dataIso
  change definition57ConjugateLinearOperator coordinate
      (overlapAtomSign target.1.molecule.data •
        (presentation.transport target).comp
          ((definition57MultiplicationOperator
              (presentation.truncatedIndicator target)).comp
            (definition57MultiplicationOperator
              (presentation.allowedPrimeNoninteractionMultiplier target)))) =
    overlapAtomSign source.1.molecule.data •
      (presentation.transport source).comp
        ((definition57MultiplicationOperator
            (presentation.truncatedIndicator source)).comp
          (definition57MultiplicationOperator
            (presentation.allowedPrimeNoninteractionMultiplier source)))
  rw [definition57ConjugateLinearOperator_smul,
    definition57ConjugateLinearOperator_comp,
    definition57ConjugateLinearOperator_comp,
    overlapAtomSign_eq_of_boundedRelabeling source target relabeling,
    natural.transport_covariant source target relabeling,
    natural.truncatedMultiplicationOperator_covariant source target relabeling,
    natural.allowedPrimeMultiplicationOperator_covariant
      source target relabeling]

end Definition510Equation529BoundedCarrierExactComponentNaturality

end

end Boltzmann.HardSphere
