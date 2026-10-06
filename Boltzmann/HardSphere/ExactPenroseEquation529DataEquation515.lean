module

public import Boltzmann.HardSphere.ExactPenroseEquation529FullBoundedEquation515

/-!
# Equation (5.15) for arbitrary molecule-data isomorphisms

Locked source: arXiv:2408.07818v3, Definition 5.7(2c) and equation (5.15),
printed page 41; Part 2 and Part 3 of the proof of Proposition 5.16, printed
pages 52-53.

Equation (5.15) is printed for relabelings that fix the roots and preserve the
order of labels within each component, and `Definition57Equation515CarrierExact`
records it that way.  Its statement, however, mentions no label: it says that
conjugating the operator of the target molecule by the coordinate equivalence
of a molecule-data isomorphism returns the operator of the source.  Equations
(5.62)-(5.64) need exactly that statement for isomorphisms that also rename
the roots: there the single component of `M_ℓ` at root `r` is identified with
a class of `T_Λℓ`, whose representatives carry the root label `1` by
Definition 3.20(3).

This file records the strictly stronger statement
`Definition57Equation515Data…`, proves that it implies the printed one,
gives its pointwise form, and derives it on a subdomain from SEPARATELY
ASSUMED componentwise covariance under arbitrary data isomorphisms.

Using a relabeling only through its `dataIso` field in a downstream proof
does not discharge this stronger premise. Replacing the relabeling type
also strengthens the quantified flow and multiplier hypotheses. In
particular the literal Penrose selection and forbidden set on printed
pages 46--47 use the particle-label order; their stated invariance is for
the order-preserving relabelings in the paper. No arbitrary-data-isomorphism
naturality of the actual equation-(5.29) operator is proved here. Consumers
of this interface, including orbit-constancy results, remain conditional
on this stronger covariance until a genuine construction supplies it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {d N ell : ℕ}

/-! ## The root-moving statement -/

/-- Equation (5.15) at one molecule-data isomorphism, with no condition on the
labels. -/
def Definition57Equation515DataAtPair
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {source target : Definition57OneLayerMolecule ell}
    (dataIso : MoleculeDataIso source.molecule.data target.molecule.data) : Prop :=
  definition57ConjugateLinearOperator
      (definition57MoleculeDataIsoConfigurationEquiv dataIso) (penrose target) =
    penrose source

/-- Equation (5.15) for every molecule-data isomorphism. -/
def Definition57Equation515DataCarrierExact (d ell : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell) : Prop :=
  ∀ (source target : Definition57OneLayerMolecule ell)
    (dataIso : MoleculeDataIso source.molecule.data target.molecule.data),
    Definition57Equation515DataAtPair penrose dataIso

/-- **The root-moving statement implies the printed one.** -/
theorem Definition57Equation515DataCarrierExact.toEquation515CarrierExact
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (h : Definition57Equation515DataCarrierExact d ell penrose) :
    Definition57Equation515CarrierExact d ell penrose :=
  fun source target relabeling => h source target relabeling.dataIso

/-- Pointwise form: the operator of the target applied to a renamed input at a
target point is the operator of the source at the transported point. -/
theorem Definition57Equation515DataAtPair.apply
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {source target : Definition57OneLayerMolecule ell}
    {dataIso : MoleculeDataIso source.molecule.data target.molecule.data}
    (h : Definition57Equation515DataAtPair penrose dataIso)
    (f : Definition57Function
      (Boltzmann.Configuration d source.molecule.data.incidence.lineCount))
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    penrose target (definition57RenameFunctionByMoleculeDataIso dataIso f) targetZ =
      penrose source f
        (definition57MoleculeDataIsoConfigurationEquiv dataIso targetZ) := by
  have hpoint := congrArg
    (fun operator : Definition57LinearOperator
        (Boltzmann.Configuration d source.molecule.data.incidence.lineCount) =>
      operator f (definition57MoleculeDataIsoConfigurationEquiv dataIso targetZ)) h
  simpa [definition57RenameFunctionByMoleculeDataIso] using hpoint

/-- The instance carried by a printed relabeling. -/
theorem Definition57Equation515DataCarrierExact.atPair
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (h : Definition57Equation515DataCarrierExact d ell penrose)
    {source target : Definition57OneLayerMolecule ell}
    (dataIso : MoleculeDataIso source.molecule.data target.molecule.data) :
    Definition57Equation515DataAtPair penrose dataIso :=
  h source target dataIso

/-! ## The subdomain statement and its assembly -/

variable {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}

/-- Equation (5.15) for data isomorphisms between members of a subdomain. -/
def Definition57SubdomainEquation515DataCarrierExact
    (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d emb) : Prop :=
  ∀ (source target : D)
    (dataIso : MoleculeDataIso (emb source).1.molecule.data (emb target).1.molecule.data),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv dataIso) (penrose target) =
      penrose source

/-- It implies the printed subdomain statement. -/
theorem Definition57SubdomainEquation515DataCarrierExact.toSubdomainEquation515
    {penrose : Definition57SubdomainCarrierExactPenroseFamily d emb}
    (h : Definition57SubdomainEquation515DataCarrierExact emb penrose) :
    Definition57SubdomainEquation515CarrierExact emb penrose :=
  fun source target relabeling => h source target relabeling.dataIso

/-- Componentwise covariance of an equation-(5.29) presentation, stated for
data isomorphisms.  Every clause is the printed clause with the relabeling
replaced by its `dataIso`, which is all the printed proof consumes. -/
structure Definition510Equation529SubdomainDataComponentNaturality
    (presentation : Definition510Equation529SubdomainCarrierExactPresentation d emb) :
    Prop where
  transport_covariant : ∀ (source target : D)
      (dataIso : MoleculeDataIso (emb source).1.molecule.data (emb target).1.molecule.data),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d) dataIso)
        (presentation.transport target) =
      presentation.transport source
  truncatedIndicator_covariant : ∀ (source target : D)
      (dataIso : MoleculeDataIso (emb source).1.molecule.data (emb target).1.molecule.data)
      (targetZ : Boltzmann.Configuration d
        (emb target).1.molecule.data.incidence.lineCount),
    presentation.truncatedIndicator target targetZ =
      presentation.truncatedIndicator source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d) dataIso targetZ)
  allowedPrimeNoninteractionMultiplier_covariant : ∀ (source target : D)
      (dataIso : MoleculeDataIso (emb source).1.molecule.data (emb target).1.molecule.data)
      (targetZ : Boltzmann.Configuration d
        (emb target).1.molecule.data.incidence.lineCount),
    presentation.allowedPrimeNoninteractionMultiplier target targetZ =
      presentation.allowedPrimeNoninteractionMultiplier source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d) dataIso targetZ)

namespace Definition510Equation529SubdomainDataComponentNaturality

variable {presentation : Definition510Equation529SubdomainCarrierExactPresentation d emb}

/-- Strong data-isomorphism covariance, from the separately assumed strong
componentwise covariance. This is not a discharge of those physical inputs
and does not derive the stronger statement from printed (5.15). -/
theorem artificialPenroseOperator_dataEquation515
    (natural : Definition510Equation529SubdomainDataComponentNaturality presentation) :
    Definition57SubdomainEquation515DataCarrierExact emb
      presentation.artificialPenroseOperator := by
  intro source target dataIso
  let coordinate :
      Equiv
        (Boltzmann.Configuration d
          (emb target).1.molecule.data.incidence.lineCount)
        (Boltzmann.Configuration d
          (emb source).1.molecule.data.incidence.lineCount) :=
    definition57MoleculeDataIsoConfigurationEquiv (d := d) dataIso
  change definition57ConjugateLinearOperator coordinate
      (overlapAtomSign (emb target).1.molecule.data •
        (presentation.transport target).comp
          ((definition57MultiplicationOperator
              (presentation.truncatedIndicator target)).comp
            (definition57MultiplicationOperator
              (presentation.allowedPrimeNoninteractionMultiplier target)))) =
    overlapAtomSign (emb source).1.molecule.data •
      (presentation.transport source).comp
        ((definition57MultiplicationOperator
            (presentation.truncatedIndicator source)).comp
          (definition57MultiplicationOperator
            (presentation.allowedPrimeNoninteractionMultiplier source)))
  rw [definition57ConjugateLinearOperator_smul,
    definition57ConjugateLinearOperator_comp,
    definition57ConjugateLinearOperator_comp,
    overlapAtomSign_eq_of_moleculeDataIso dataIso,
    natural.transport_covariant source target dataIso,
    definition57ConjugateLinearOperator_multiplicationOperator
      (definition57MoleculeDataIsoConfigurationEquiv (d := d) dataIso)
      (presentation.truncatedIndicator source)
      (presentation.truncatedIndicator target)
      (natural.truncatedIndicator_covariant source target dataIso),
    definition57ConjugateLinearOperator_multiplicationOperator
      (definition57MoleculeDataIsoConfigurationEquiv (d := d) dataIso)
      (presentation.allowedPrimeNoninteractionMultiplier source)
      (presentation.allowedPrimeNoninteractionMultiplier target)
      (natural.allowedPrimeNoninteractionMultiplier_covariant source target dataIso)]

/-- The printed componentwise covariance is the special case at the `dataIso`
of a relabeling. -/
theorem toComponentNaturality
    (natural : Definition510Equation529SubdomainDataComponentNaturality presentation) :
    Definition510Equation529SubdomainCarrierExactComponentNaturality presentation where
  transport_covariant source target relabeling :=
    natural.transport_covariant source target relabeling.dataIso
  truncatedIndicator_covariant source target relabeling targetZ :=
    natural.truncatedIndicator_covariant source target relabeling.dataIso targetZ
  allowedPrimeNoninteractionMultiplier_covariant source target relabeling targetZ :=
    natural.allowedPrimeNoninteractionMultiplier_covariant source target
      relabeling.dataIso targetZ

end Definition510Equation529SubdomainDataComponentNaturality

/-! ## The full bounded domain -/

/-- Equation (5.15) for data isomorphisms on the full bounded domain. -/
abbrev Definition57FullBoundedEquation515DataCarrierExact (d N ell : ℕ)
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell)) : Prop :=
  Definition57SubdomainEquation515DataCarrierExact
    (definition57FullBoundedEmbedding N ell) penrose

end

end Boltzmann.HardSphere
