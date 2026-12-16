module

public import Boltzmann.HardSphere.PenroseOperatorBridge
public import Boltzmann.Molecule.DeletedClusterGraphIsomorphism

/-!
# Carrier-exact naturality of equation (5.29)

Equation (5.29) writes the artificial Penrose operator as the O-atom sign,
followed by the associated transport, the equation-(5.10) truncated
indicator, and the product of the `AL'(F)` noninteraction factors.  This
file records that composition on each molecule's exact normalized
configuration carrier and proves equation (5.15) from naturality of those
three non-sign components.

The sign is not a covariance assumption: it is derived from the exact
O-atom equivalence induced by the molecule-data isomorphism.  Likewise, the
conclusion is not stored in the hypotheses as an operator-level covariance
field.  The only covariance fields concern the transport, the truncated
indicator, and the complete `AL'(F)` multiplier.

This interface does not claim that
`Definition510Equation529RetainedBoundary` supplies such a family.  That
boundary acts on a fixed ambient one-based carrier, whereas the family below
acts on the normalized carrier of every `Definition57OneLayerMolecule`.
Constructing the three component families and their covariance laws from
the retained construction remains a separate geometric and dynamical task.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Conjugation algebra -/

/-- Conjugation by a carrier equivalence preserves operator composition.
The proof uses the inverse law for the intermediate renamed coordinate. -/
theorem definition57ConjugateLinearOperator_comp
    {Source Target : Type*} (coordinate : Equiv Target Source)
    (first second : Definition57LinearOperator Target) :
    definition57ConjugateLinearOperator coordinate (first.comp second) =
      (definition57ConjugateLinearOperator coordinate first).comp
        (definition57ConjugateLinearOperator coordinate second) := by
  ext f sourceZ
  simp only [LinearMap.comp_apply,
    definition57ConjugateLinearOperator_apply]
  apply congrArg (fun g => first g (coordinate.symm sourceZ))
  funext targetZ
  simp [definition57PullbackFunction]

/-- Conjugation by a carrier equivalence commutes with real scalar
multiplication of operators. -/
theorem definition57ConjugateLinearOperator_smul
    {Source Target : Type*} (coordinate : Equiv Target Source)
    (scalar : ℝ) (operator : Definition57LinearOperator Target) :
    definition57ConjugateLinearOperator coordinate (scalar • operator) =
      scalar • definition57ConjugateLinearOperator coordinate operator := by
  ext f sourceZ
  rfl

/-- A covariant multiplier gives conjugate multiplication operators.  The
orientation matches equation (5.15): a target point is first sent to its
source-coordinate presentation. -/
theorem definition57ConjugateLinearOperator_multiplicationOperator
    {Source Target : Type*} (coordinate : Equiv Target Source)
    (sourceMultiplier : Definition57Function Source)
    (targetMultiplier : Definition57Function Target)
    (covariant : ∀ targetZ,
      targetMultiplier targetZ = sourceMultiplier (coordinate targetZ)) :
    definition57ConjugateLinearOperator coordinate
        (definition57MultiplicationOperator targetMultiplier) =
      definition57MultiplicationOperator sourceMultiplier := by
  ext f sourceZ
  simp [definition57ConjugateLinearOperator,
    definition57PullbackFunction, definition57MultiplicationOperator,
    covariant]

/-! ## The sign transported by an exact molecule isomorphism -/

/-- An exact molecule-data isomorphism preserves the O-atom parity sign.
This is a theorem, rather than a field of the equation-(5.29) naturality
interface, because the incidence isomorphism already supplies the required
equivalence of O-atom identities. -/
theorem overlapAtomSign_eq_of_moleculeDataIso
    {source target : MoleculeData} (iso : MoleculeDataIso source target) :
    overlapAtomSign target = overlapAtomSign source := by
  have overlapNumber_eq :
      target.incidence.overlapAtomNumber =
        source.incidence.overlapAtomNumber := by
    simp only [RawIncidence.overlapAtomNumber]
    rw [← target.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card,
      ← source.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
    exact Fintype.card_congr iso.incidenceIso.oAtomEquiv.symm
  rw [overlapAtomSign, overlapAtomSign, overlapNumber_eq]

/-! ## Carrier-exact equation-(5.29) data -/

/-- A family of real multipliers on the exact normalized configuration
carrier of each one-layer molecule. -/
abbrev Definition510Equation529CarrierExactMultiplierFamily
    (d ell : ℕ) :=
  (M : Definition57OneLayerMolecule ell) →
    Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)

/-- The three non-sign components of equation (5.29), all placed on the
same exact normalized carrier.

`allowedPrimeNoninteractionMultiplier M` denotes the complete finite
product over the realized `AL'(F)` for `M`, not one individual factor.  A
concrete construction must separately certify that interpretation; this
carrier-level algebra does not manufacture an `AL'(F)` realization. -/
structure Definition510Equation529CarrierExactPresentation
    (d ell : ℕ) where
  transport : Definition57CarrierExactPenroseFamily d ell
  truncatedIndicator :
    Definition510Equation529CarrierExactMultiplierFamily d ell
  allowedPrimeNoninteractionMultiplier :
    Definition510Equation529CarrierExactMultiplierFamily d ell

namespace Definition510Equation529CarrierExactPresentation

variable {d ell : ℕ}

/-- The literal operator composition in equation (5.29) on normalized
configuration carriers:

`(-1)^|M|_O S_M ∘ 1_M^{Λ,Γ} ∘ ∏_(o ∈ AL'(F)) 1_(A_oᶜ)`.

The two indicator factors are represented by multiplication operators, so
the `AL'(F)` factor is applied first. -/
def artificialPenroseOperator
    (presentation : Definition510Equation529CarrierExactPresentation d ell) :
    Definition57CarrierExactPenroseFamily d ell :=
  fun M =>
    overlapAtomSign M.molecule.data •
      (presentation.transport M).comp
        ((definition57MultiplicationOperator
            (presentation.truncatedIndicator M)).comp
          (definition57MultiplicationOperator
            (presentation.allowedPrimeNoninteractionMultiplier M)))

@[simp]
theorem artificialPenroseOperator_apply
    (presentation : Definition510Equation529CarrierExactPresentation d ell)
    (M : Definition57OneLayerMolecule ell)
    (f : Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    presentation.artificialPenroseOperator M f z =
      overlapAtomSign M.molecule.data *
        presentation.transport M
          (fun z0 => presentation.truncatedIndicator M z0 *
            (presentation.allowedPrimeNoninteractionMultiplier M z0 *
              f z0)) z := by
  rfl

end Definition510Equation529CarrierExactPresentation

/-! ## Component-level covariance and equation (5.15) -/

/-- The component-level relabeling laws needed to deduce equation (5.15)
from the carrier-exact equation-(5.29) composition.

There is deliberately no field asserting covariance of the assembled
artificial Penrose operator.  The target-to-source orientation in the two
multiplier fields is the same orientation as
`definition57MoleculeDataIsoConfigurationEquiv`. -/
structure Definition510Equation529CarrierExactComponentNaturality
    {d ell : ℕ}
    (presentation : Definition510Equation529CarrierExactPresentation
      d ell) : Prop where
  transport_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso)
        (presentation.transport target) =
      presentation.transport source
  truncatedIndicator_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
    presentation.truncatedIndicator target targetZ =
      presentation.truncatedIndicator source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  allowedPrimeNoninteractionMultiplier_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
    presentation.allowedPrimeNoninteractionMultiplier target targetZ =
      presentation.allowedPrimeNoninteractionMultiplier source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)

namespace Definition510Equation529CarrierExactComponentNaturality

variable {d ell : ℕ}
  {presentation : Definition510Equation529CarrierExactPresentation d ell}

/-- Component covariance for the equation-(5.10) multiplier, lifted to its
multiplication operator. -/
theorem truncatedMultiplicationOperator_covariant
    (natural : Definition510Equation529CarrierExactComponentNaturality
      presentation)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) :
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

/-- Component covariance for the complete `AL'(F)` multiplier, lifted to
its multiplication operator. -/
theorem allowedPrimeMultiplicationOperator_covariant
    (natural : Definition510Equation529CarrierExactComponentNaturality
      presentation)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) :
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

/-- The carrier-exact equation-(5.29) family satisfies equation (5.15) once
its transport, truncated indicator, and complete `AL'(F)` multiplier obey
their component-level covariance laws.  O-atom sign covariance is derived
internally from the relabeling's exact molecule-data isomorphism. -/
theorem artificialPenroseOperator_equation515
    (natural : Definition510Equation529CarrierExactComponentNaturality
      presentation) :
    Definition57Equation515CarrierExact d ell
      presentation.artificialPenroseOperator := by
  intro source target relabeling
  let coordinate :
      Equiv
        (Boltzmann.Configuration d
          target.molecule.data.incidence.lineCount)
        (Boltzmann.Configuration d
          source.molecule.data.incidence.lineCount) :=
    definition57MoleculeDataIsoConfigurationEquiv (d := d)
      relabeling.dataIso
  change definition57ConjugateLinearOperator coordinate
      (overlapAtomSign target.molecule.data •
        (presentation.transport target).comp
          ((definition57MultiplicationOperator
              (presentation.truncatedIndicator target)).comp
            (definition57MultiplicationOperator
              (presentation.allowedPrimeNoninteractionMultiplier target)))) =
    overlapAtomSign source.molecule.data •
      (presentation.transport source).comp
        ((definition57MultiplicationOperator
            (presentation.truncatedIndicator source)).comp
          (definition57MultiplicationOperator
            (presentation.allowedPrimeNoninteractionMultiplier source)))
  rw [definition57ConjugateLinearOperator_smul,
    definition57ConjugateLinearOperator_comp,
    definition57ConjugateLinearOperator_comp,
    overlapAtomSign_eq_of_moleculeDataIso relabeling.dataIso,
    natural.transport_covariant source target relabeling,
    natural.truncatedMultiplicationOperator_covariant source target relabeling,
    natural.allowedPrimeMultiplicationOperator_covariant
      source target relabeling]

end Definition510Equation529CarrierExactComponentNaturality

end

end Boltzmann.HardSphere
