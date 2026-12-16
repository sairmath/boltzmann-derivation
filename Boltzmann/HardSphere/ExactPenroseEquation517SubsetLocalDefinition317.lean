module

public import Boltzmann.HardSphere.ExactPenroseEquation517SubsetLocalLemma56
public import Boltzmann.HardSphere.PartialToMoleculeOperatorBridge

/-!
# Exact Definition-3.17 data for subset-local Lemma 5.6

The subset-local Lemma-5.6 layer deliberately accepts a generic family of
certified molecule-prescription predicates.  This file supplies the physical
specialization used by the paper: every component predicate is definitionally
`definition317MoleculePrescriptionPredicate` for an explicitly supplied
`CMoleculePrescriptionContext`.

The stronger extension-invariant predicate is exposed separately.  It is the
appropriate specialization when a later argument needs invariance of the
selected reduction view under admissible global trajectory extensions.

The exact prescribed-dynamics, partial-to-molecule bridge, and source-claim
types below fix their predicate arguments definitionally.  Consequently a
later physical family realization using these types cannot substitute an
arbitrary `MoleculePrescriptionPredicate`.  The final `Over` and `At` bundles
also retain the carrier equality tying the indexed presentation to its fixed
unordered equation-(5.6) family.

No context, prescribed dynamics, flow bridge, or source claim is constructed
in this file; their physical existence remains explicit input data.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Exact componentwise Definition-3.17 predicates -/

/-- A Definition-3.17 prescription context for every one-based component of
one indexed subset-local family. -/
abbrev Definition510Equation517SubsetLocalDefinition317ComponentContexts
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (tau : ℝ≥0) :=
  (index : Definition55ComponentLabel k) →
    CMoleculePrescriptionContext d
      (family.component index).data epsilon tau

/-- The exact local prescription family whose entries are definitionally the
oracle-based predicates of Definition 3.17. -/
def definition510Equation517SubsetLocalDefinition317ComponentPrescriptionPredicates
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {tau : ℝ≥0}
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau) :
    Definition510Equation517SubsetLocalComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family :=
  fun index ↦ definition317MoleculePrescriptionPredicate (contexts index)

@[simp]
theorem
    definition510Equation517SubsetLocalDefinition317ComponentPrescriptionPredicates_apply
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {tau : ℝ≥0}
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau)
    (index : Definition55ComponentLabel k) :
    definition510Equation517SubsetLocalDefinition317ComponentPrescriptionPredicates
        contexts index =
      definition317MoleculePrescriptionPredicate (contexts index) :=
  rfl

/-- The stronger local specialization requiring Definition-3.17 reduction
views to be invariant under admissible global trajectory extensions. -/
def
    definition510Equation517SubsetLocalDefinition317ExtensionInvariantComponentPrescriptionPredicates
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {tau : ℝ≥0}
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau) :
    Definition510Equation517SubsetLocalComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family :=
  fun index ↦
    definition317ExtensionInvariantMoleculePrescriptionPredicate
      (contexts index)

@[simp]
theorem
    definition510Equation517SubsetLocalDefinition317ExtensionInvariantComponentPrescriptionPredicates_apply
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {tau : ℝ≥0}
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau)
    (index : Definition55ComponentLabel k) :
    definition510Equation517SubsetLocalDefinition317ExtensionInvariantComponentPrescriptionPredicates
        contexts index =
      definition317ExtensionInvariantMoleculePrescriptionPredicate
        (contexts index) :=
  rfl

/-! ## Exact prescribed dynamics and Lemma-5.6 claim types -/

/-- Certified local component dynamics with the predicate fixed to the exact
Definition-3.17 predicate family. -/
abbrev Definition510Equation517SubsetLocalDefinition317MoleculePrescribedDynamicsFamily
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    {tau : ℝ≥0}
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau) :=
  Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
    family
      (definition510Equation517SubsetLocalDefinition317ComponentPrescriptionPredicates
        contexts)

/-- Constructor for exact Definition-3.17 component dynamics.  It packages
only supplied certified component flows and asserts no existence theorem. -/
def definition510Equation517SubsetLocalDefinition317MoleculePrescribedDynamicsFamilyOfComponentFlows
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {tau : ℝ≥0}
    {contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau}
    (componentFlow : (index : Definition55ComponentLabel k) →
      CertifiedMoleculePrescribedDynamics d
        (family.component index).data epsilon
        (definition510Equation517SubsetLocalDefinition317ComponentPrescriptionPredicates
          contexts index)) :
    Definition510Equation517SubsetLocalDefinition317MoleculePrescribedDynamicsFamily
      family contexts where
  componentFlow := componentFlow

/-- The subset-local partial-to-molecule bridge with its prescribed dynamics
fixed to the exact Definition-3.17 predicate family. -/
abbrev Definition510Equation517SubsetLocalDefinition317PartialToMoleculeFlowBridge
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau)
    (prescribed :
      Definition510Equation517SubsetLocalDefinition317MoleculePrescribedDynamicsFamily
        family contexts) :=
  Definition510Equation517SubsetLocalPartialToMoleculeFlowBridge
    truncated family prescribed

/-- The complete subset-local Lemma-5.6 source claim with its component
prescription predicates fixed to Definition 3.17. -/
abbrev Definition510Equation517SubsetLocalDefinition317Lemma56SourceClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau)
    (prescribed :
      Definition510Equation517SubsetLocalDefinition317MoleculePrescribedDynamicsFamily
        family contexts) :=
  Definition510Equation517SubsetLocalLemma56SourceClaim
    truncated family prescribed

/-- Certified local component dynamics with the predicate fixed to the
extension-invariant Definition-3.17 specialization. -/
abbrev
    Definition510Equation517SubsetLocalDefinition317ExtensionInvariantMoleculePrescribedDynamicsFamily
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    {tau : ℝ≥0}
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau) :=
  Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
    family
      (definition510Equation517SubsetLocalDefinition317ExtensionInvariantComponentPrescriptionPredicates
        contexts)

/-- Constructor for extension-invariant Definition-3.17 component dynamics.
It only packages supplied certified flows. -/
def definition510Equation517SubsetLocalDefinition317ExtensionInvariantMoleculePrescribedDynamicsFamilyOfComponentFlows
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {tau : ℝ≥0}
    {contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau}
    (componentFlow : (index : Definition55ComponentLabel k) →
      CertifiedMoleculePrescribedDynamics d
        (family.component index).data epsilon
        (definition510Equation517SubsetLocalDefinition317ExtensionInvariantComponentPrescriptionPredicates
          contexts index)) :
    Definition510Equation517SubsetLocalDefinition317ExtensionInvariantMoleculePrescribedDynamicsFamily
      family contexts where
  componentFlow := componentFlow

/-- The local partial-to-molecule bridge at the extension-invariant exact
Definition-3.17 predicate family. -/
abbrev
    Definition510Equation517SubsetLocalDefinition317ExtensionInvariantPartialToMoleculeFlowBridge
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau)
    (prescribed :
      Definition510Equation517SubsetLocalDefinition317ExtensionInvariantMoleculePrescribedDynamicsFamily
        family contexts) :=
  Definition510Equation517SubsetLocalPartialToMoleculeFlowBridge
    truncated family prescribed

/-- The complete local Lemma-5.6 source claim at the extension-invariant
Definition-3.17 predicate family. -/
abbrev
    Definition510Equation517SubsetLocalDefinition317ExtensionInvariantLemma56SourceClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (contexts :
      Definition510Equation517SubsetLocalDefinition317ComponentContexts
        (d := d) (epsilon := epsilon) family tau)
    (prescribed :
      Definition510Equation517SubsetLocalDefinition317ExtensionInvariantMoleculePrescribedDynamicsFamily
        family contexts) :=
  Definition510Equation517SubsetLocalLemma56SourceClaim
    truncated family prescribed

/-! ## Bundles tied to one fixed unordered family -/

/-- Exact Definition-3.17 Lemma-5.6 data over an indexed presentation tied
to one fixed unordered family.  The carrier bridge remains
`indexedOver.unordered_eq`. -/
structure Definition510Equation517SubsetLocalDefinition317Lemma56DataOver
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {unordered :
      Definition510Equation517SubsetLocalUnorderedComponentFamily
        N ell parameters active k IsComponent}
    (indexedOver :
      Definition510Equation517SubsetLocalIndexedComponentFamilyOver
        unordered) where
  contexts :
    Definition510Equation517SubsetLocalDefinition317ComponentContexts
      (d := d) (epsilon := epsilon) indexedOver.indexed tau
  prescribed :
    Definition510Equation517SubsetLocalDefinition317MoleculePrescribedDynamicsFamily
      indexedOver.indexed contexts
  sourceClaim :
    Definition510Equation517SubsetLocalDefinition317Lemma56SourceClaim
      truncated indexedOver.indexed contexts prescribed

/-- The same exact data specialized to the unordered family selected by one
equation-(5.6) enumeration slot.  The supplied indexed presentation includes
the equality to `enumeration.familyAt index`. -/
abbrev Definition510Equation517SubsetLocalDefinition317Lemma56DataAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {molecules : Definition510Equation517SubsetLocalMoleculeEnumeration
      N ell parameters active}
    (enumeration :
      Definition510Equation517SubsetLocalEquation56ExactEnumeration
        IsComponent molecules)
    (index : Definition510Equation517SubsetLocalEquation56FamilyIndex
      enumeration.families)
    (indexedAt :
      Definition510Equation517SubsetLocalIndexedComponentFamilyAt
        enumeration index) :=
  Definition510Equation517SubsetLocalDefinition317Lemma56DataOver
    truncated indexedAt

/-- Extension-invariant Definition-3.17 Lemma-5.6 data over a presentation
tied to one fixed unordered family. -/
structure
    Definition510Equation517SubsetLocalDefinition317ExtensionInvariantLemma56DataOver
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {unordered :
      Definition510Equation517SubsetLocalUnorderedComponentFamily
        N ell parameters active k IsComponent}
    (indexedOver :
      Definition510Equation517SubsetLocalIndexedComponentFamilyOver
        unordered) where
  contexts :
    Definition510Equation517SubsetLocalDefinition317ComponentContexts
      (d := d) (epsilon := epsilon) indexedOver.indexed tau
  prescribed :
    Definition510Equation517SubsetLocalDefinition317ExtensionInvariantMoleculePrescribedDynamicsFamily
      indexedOver.indexed contexts
  sourceClaim :
    Definition510Equation517SubsetLocalDefinition317ExtensionInvariantLemma56SourceClaim
      truncated indexedOver.indexed contexts prescribed

/-- The extension-invariant exact data at one local equation-(5.6)
enumeration slot. -/
abbrev
    Definition510Equation517SubsetLocalDefinition317ExtensionInvariantLemma56DataAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {molecules : Definition510Equation517SubsetLocalMoleculeEnumeration
      N ell parameters active}
    (enumeration :
      Definition510Equation517SubsetLocalEquation56ExactEnumeration
        IsComponent molecules)
    (index : Definition510Equation517SubsetLocalEquation56FamilyIndex
      enumeration.families)
    (indexedAt :
      Definition510Equation517SubsetLocalIndexedComponentFamilyAt
        enumeration index) :=
  Definition510Equation517SubsetLocalDefinition317ExtensionInvariantLemma56DataOver
    truncated indexedAt

end

end Boltzmann.HardSphere
