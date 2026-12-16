module

public import Boltzmann.HardSphere.ExactPenroseEquation510SubdomainCoherence
public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedFactorizedWiring

/-!
# Factorized equation (5.29) and equation (5.15) on a subdomain

Locked source: arXiv:2408.07818v3, Definition 5.7(2), printed page 41;
Proposition 5.10 and equation (5.29), printed pages 43-44; the proof of
(5.15) after (5.31), printed page 45.

The bounded factorized equation-(5.29) presentation and its equation-(5.15)
endpoint are restated for an arbitrary type `D` embedded in the bounded
domain, following `ExactPenroseEquation510SubdomainCoherence.lean`.  Every
proof is the bounded proof with the embedding inserted; the underlying
lemmas are already stated for two explicit molecules and boundaries.

The endpoint `definition510Equation529CanonicalSubdomain_equation515` keeps
the deletion family, partial-dynamics covariance, the local governing-value
boundary, flow-map conjugacy, and `AL'(F)` factorwise naturality as explicit
premises.  The full bounded domain discharges the deletion family in
`ExactPenroseEquation529FullBoundedEquation515.lean`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

variable {d N ell : ℕ}

/-! ## Subdomain operator, multiplier, and factor families -/

/-- A carrier-exact Penrose operator family indexed by the subdomain. -/
abbrev Definition57SubdomainCarrierExactPenroseFamily
    (d : ℕ) {N ell : ℕ} {D : Type}
    (emb : D → Definition57BoundedOneLayerMolecule N ell) :=
  (M : D) →
    Definition57LinearOperator
      (Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount)

/-- Carrier-exact equation (5.15) on the subdomain: covariance between
members related by an order-preserving non-root relabeling. -/
def Definition57SubdomainEquation515CarrierExact
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d emb) : Prop :=
  ∀ (source target : D)
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv relabeling.dataIso)
        (penrose target) =
      penrose source

/-- A multiplier family on the normalized carriers of the subdomain. -/
abbrev Definition510Equation529SubdomainCarrierExactMultiplierFamily
    (d : ℕ) {N ell : ℕ} {D : Type}
    (emb : D → Definition57BoundedOneLayerMolecule N ell) :=
  (M : D) →
    Definition57Function
      (Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount)

/-- The transport and the two complete multiplier components of equation
(5.29) on the subdomain. -/
structure Definition510Equation529SubdomainCarrierExactPresentation
    (d : ℕ) {N ell : ℕ} {D : Type}
    (emb : D → Definition57BoundedOneLayerMolecule N ell) where
  transport : Definition57SubdomainCarrierExactPenroseFamily d emb
  truncatedIndicator :
    Definition510Equation529SubdomainCarrierExactMultiplierFamily d emb
  allowedPrimeNoninteractionMultiplier :
    Definition510Equation529SubdomainCarrierExactMultiplierFamily d emb

namespace Definition510Equation529SubdomainCarrierExactPresentation

variable {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}

/-- The literal equation-(5.29) composition on the subdomain. -/
def artificialPenroseOperator
    (presentation :
      Definition510Equation529SubdomainCarrierExactPresentation d emb) :
    Definition57SubdomainCarrierExactPenroseFamily d emb :=
  fun M =>
    overlapAtomSign (emb M).1.molecule.data •
      (presentation.transport M).comp
        ((definition57MultiplicationOperator
            (presentation.truncatedIndicator M)).comp
          (definition57MultiplicationOperator
            (presentation.allowedPrimeNoninteractionMultiplier M)))

@[simp]
theorem artificialPenroseOperator_apply
    (presentation :
      Definition510Equation529SubdomainCarrierExactPresentation d emb)
    (M : D)
    (f : Definition57Function
      (Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d
      (emb M).1.molecule.data.incidence.lineCount) :
    presentation.artificialPenroseOperator M f z =
      overlapAtomSign (emb M).1.molecule.data *
        presentation.transport M
          (fun z0 => presentation.truncatedIndicator M z0 *
            (presentation.allowedPrimeNoninteractionMultiplier M z0 *
              f z0)) z := by
  rfl

end Definition510Equation529SubdomainCarrierExactPresentation

/-- Componentwise covariance sufficient for subdomain equation (5.15). -/
structure Definition510Equation529SubdomainCarrierExactComponentNaturality
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (presentation :
      Definition510Equation529SubdomainCarrierExactPresentation d emb) :
    Prop where
  transport_covariant : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso)
        (presentation.transport target) =
      presentation.transport source
  truncatedIndicator_covariant : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (targetZ : Boltzmann.Configuration d
        (emb target).1.molecule.data.incidence.lineCount),
    presentation.truncatedIndicator target targetZ =
      presentation.truncatedIndicator source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  allowedPrimeNoninteractionMultiplier_covariant : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (targetZ : Boltzmann.Configuration d
        (emb target).1.molecule.data.incidence.lineCount),
    presentation.allowedPrimeNoninteractionMultiplier target targetZ =
      presentation.allowedPrimeNoninteractionMultiplier source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)

namespace Definition510Equation529SubdomainCarrierExactComponentNaturality

variable {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
  {presentation :
    Definition510Equation529SubdomainCarrierExactPresentation d emb}

/-- Covariance of the truncated multiplier lifted to multiplication
operators. -/
theorem truncatedMultiplicationOperator_covariant
    (natural :
      Definition510Equation529SubdomainCarrierExactComponentNaturality
        presentation)
    (source target : D)
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target) :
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

/-- Covariance of the complete `AL'(F)` multiplier lifted to multiplication
operators. -/
theorem allowedPrimeMultiplicationOperator_covariant
    (natural :
      Definition510Equation529SubdomainCarrierExactComponentNaturality
        presentation)
    (source target : D)
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target) :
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

/-- Componentwise covariance implies subdomain equation (5.15). -/
theorem artificialPenroseOperator_equation515
    (natural :
      Definition510Equation529SubdomainCarrierExactComponentNaturality
        presentation) :
    Definition57SubdomainEquation515CarrierExact emb
      presentation.artificialPenroseOperator := by
  intro source target relabeling
  let coordinate :
      Equiv
        (Boltzmann.Configuration d
          (emb target).1.molecule.data.incidence.lineCount)
        (Boltzmann.Configuration d
          (emb source).1.molecule.data.incidence.lineCount) :=
    definition57MoleculeDataIsoConfigurationEquiv (d := d)
      relabeling.dataIso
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
    overlapAtomSign_eq_of_boundedRelabeling (emb source) (emb target)
      relabeling,
    natural.transport_covariant source target relabeling,
    natural.truncatedMultiplicationOperator_covariant source target relabeling,
    natural.allowedPrimeMultiplicationOperator_covariant
      source target relabeling]

end Definition510Equation529SubdomainCarrierExactComponentNaturality

/-! ## Finite factor families on the subdomain -/

/-- A finite family of real factors on the normalized carrier of every
member of the subdomain. -/
structure Definition510Equation529SubdomainCarrierExactFactorFamily
    (d : ℕ) {N ell : ℕ} {D : Type}
    (emb : D → Definition57BoundedOneLayerMolecule N ell) where
  /-- The finite factor index type at one member. -/
  Index : D → Type
  /-- Finiteness of the factor index at every member. -/
  indexFintype : ∀ M, Fintype (Index M)
  /-- The normalized real-valued factor selected by an index. -/
  factor : (M : D) → Index M →
    Definition57Function
      (Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount)

namespace Definition510Equation529SubdomainCarrierExactFactorFamily

variable {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}

/-- The complete multiplier: the finite product of all factors at each
member. -/
def multiplier
    (family : Definition510Equation529SubdomainCarrierExactFactorFamily d emb) :
    Definition510Equation529SubdomainCarrierExactMultiplierFamily d emb :=
  fun M z =>
    letI := family.indexFintype M
    ∏ index : family.Index M, family.factor M index z

end Definition510Equation529SubdomainCarrierExactFactorFamily

/-- Factorwise covariance on the subdomain. -/
structure Definition510Equation529SubdomainCarrierExactFactorNaturality
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family : Definition510Equation529SubdomainCarrierExactFactorFamily d emb)
    where
  /-- Transport of finite factor indices along a subdomain relabeling. -/
  indexEquiv : ∀ (source target : D)
    (_relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target),
      family.Index source ≃ family.Index target
  /-- Covariance of corresponding factors in target-to-source coordinates. -/
  factor_covariant : ∀ (source target : D)
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target)
    (sourceIndex : family.Index source)
    (targetZ : Boltzmann.Configuration d
      (emb target).1.molecule.data.incidence.lineCount),
      family.factor target
          (indexEquiv source target relabeling sourceIndex) targetZ =
        family.factor source sourceIndex
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)

namespace Definition510Equation529SubdomainCarrierExactFactorNaturality

variable {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
  {family : Definition510Equation529SubdomainCarrierExactFactorFamily d emb}

/-- Factorwise covariance implies covariance of the complete multiplier. -/
theorem multiplier_covariant
    (natural :
      Definition510Equation529SubdomainCarrierExactFactorNaturality family)
    (source target : D)
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target)
    (targetZ : Boltzmann.Configuration d
      (emb target).1.molecule.data.incidence.lineCount) :
    family.multiplier target targetZ =
      family.multiplier source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  letI := family.indexFintype source
  letI := family.indexFintype target
  exact (Fintype.prod_equiv
    (natural.indexEquiv source target relabeling)
    (fun sourceIndex => family.factor source sourceIndex
      (definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso targetZ))
    (fun targetIndex => family.factor target targetIndex targetZ)
    (fun sourceIndex =>
      (natural.factor_covariant source target relabeling
        sourceIndex targetZ).symm)).symm

end Definition510Equation529SubdomainCarrierExactFactorNaturality

/-- Restrict a bounded factor family to the subdomain. -/
def definition510Equation529RestrictFactorFamilyToSubdomain
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (family : Definition510Equation529BoundedCarrierExactFactorFamily d N ell) :
    Definition510Equation529SubdomainCarrierExactFactorFamily d emb where
  Index M := family.Index (emb M)
  indexFintype M := family.indexFintype (emb M)
  factor M := family.factor (emb M)

/-- Restrict bounded factorwise naturality to the subdomain. -/
def definition510Equation529RestrictFactorNaturalityToSubdomain
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    {family : Definition510Equation529BoundedCarrierExactFactorFamily d N ell}
    (natural :
      Definition510Equation529BoundedCarrierExactFactorNaturality family) :
    Definition510Equation529SubdomainCarrierExactFactorNaturality
      (definition510Equation529RestrictFactorFamilyToSubdomain emb family) where
  indexEquiv source target relabeling :=
    natural.indexEquiv (emb source) (emb target) relabeling
  factor_covariant source target relabeling sourceIndex targetZ :=
    natural.factor_covariant (emb source) (emb target) relabeling
      sourceIndex targetZ

/-! ## The certified equation-(5.10) factor family on the subdomain -/

variable {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- The literal three-summand certified equation-(5.10) factor family on the
subdomain. -/
def definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family :
      Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb) :
    Definition510Equation529SubdomainCarrierExactFactorFamily d emb where
  Index M := Definition57ExactEquation510FactorIndex (emb M).1
  indexFintype _ := inferInstance
  factor M index :=
    definition57ExactEquation510NormalizeAmbientFactor (family M)
      (definition57ExactEquation510AmbientFactor
        truncated (emb M).1 (family M) index)

/-- Through the exact carrier chart, the complete factor product is the
certified equation-(5.10) truncated molecule indicator. -/
theorem
    definition57ExactEquation510SubdomainUniformTruncatedFactorFamily_multiplier_chart_restrict
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family :
      Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb)
    (M : D) (z0 : Definition51FullConfiguration d N) :
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
        truncated family).multiplier M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
      definition57ExactTruncatedMoleculeIndicator
        truncated (emb M).1 (family M) z0 := by
  classical
  calc
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
        truncated family).multiplier M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
        ∏ index : Definition57ExactEquation510FactorIndex (emb M).1,
          definition57ExactEquation510AmbientFactor
            truncated (emb M).1 (family M) index z0 := by
      unfold Definition510Equation529SubdomainCarrierExactFactorFamily.multiplier
      exact Finset.prod_congr rfl fun index _ =>
        definition57ExactEquation510NormalizeAmbientFactor_chart_restrict
          (family M)
          (definition57ExactEquation510AmbientFactor
            truncated (emb M).1 (family M) index)
          (definition57ExactEquation510AmbientFactor_dependsOnly
            truncated (emb M).1 (family M) index)
          z0
    _ = definition57ExactTruncatedMoleculeIndicator
        truncated (emb M).1 (family M) z0 :=
      definition57ExactEquation510AmbientFactor_product_eq_truncatedIndicator
        truncated (emb M).1 (family M) z0

/-! ## Subdomain permuted coherence gives factorwise naturality -/

namespace Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary

variable {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilonT tauT Lambda Gamma rule}
  {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
  {family :
    Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb}

/-- Cluster-event coherence implies covariance of every normalized cluster
factor. -/
theorem cluster_covariant_derived
    (coherence :
      Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
        truncated family)
    (source target : D)
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target)
    (cluster : Definition57ExactCluster (emb source).1.molecule)
    (targetZ : Boltzmann.Configuration d
      (emb target).1.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
        truncated family).factor target
        (Sum.inl
          (definition57ExactEquation510UniformClusterEquiv
            relabeling cluster)) targetZ =
      (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
          truncated family).factor source (Sum.inl cluster)
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  show definition53TruncatedMoleculeIndicator truncated
      ((family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv
          relabeling cluster))
      (definition51MergeConfiguration (family target).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family target)).symm targetZ) 0) =
    definition53TruncatedMoleculeIndicator truncated
      ((family source).clusters.molecule cluster)
      (definition51MergeConfiguration (family source).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family source)).symm
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) 0)
  rw [definition57ExactEquation510_permuted_merged_eq
    (family source) (family target) relabeling targetZ]
  unfold definition53TruncatedMoleculeIndicator
  classical
  exact if_congr (coherence.cluster_event_iff relabeling cluster _) rfl rfl

/-- Joined-pair-event coherence implies covariance of every normalized
joined-pair interaction factor. -/
theorem pair_covariant_derived
    (coherence :
      Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
        truncated family)
    (source target : D)
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target)
    (pair : Definition57ExactJoinedClusterEdgePair (emb source).1)
    (targetZ : Boltzmann.Configuration d
      (emb target).1.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
        truncated family).factor target
        (Sum.inr (Sum.inl
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair))) targetZ =
      (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
          truncated family).factor source (Sum.inr (Sum.inl pair))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  show definition57ExactJoinedPairInteractionIndicator truncated (emb target).1
      (family target)
      (definition51MergeConfiguration (family target).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family target)).symm targetZ) 0)
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair) =
    definition57ExactJoinedPairInteractionIndicator truncated (emb source).1
      (family source)
      (definition51MergeConfiguration (family source).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family source)).symm
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) 0)
      pair
  rw [definition57ExactEquation510_permuted_merged_eq
    (family source) (family target) relabeling targetZ]
  exact congrArg definition57PropositionIndicator
    (propext (coherence.pair_event_iff relabeling pair _))

/-- Order-event coherence implies covariance of the normalized certified
order factor. -/
theorem order_covariant_derived
    (coherence :
      Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
        truncated family)
    (source target : D)
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target)
    (targetZ : Boltzmann.Configuration d
      (emb target).1.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
        truncated family).factor target (Sum.inr (Sum.inr Unit.unit))
        targetZ =
      (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
          truncated family).factor source (Sum.inr (Sum.inr Unit.unit))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  show definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated (emb target).1
        (family target).ambient
        (definition51MergeConfiguration
          (family target).ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            (family target)).symm targetZ) 0)) =
    definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated (emb source).1
        (family source).ambient
        (definition51MergeConfiguration
          (family source).ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            (family source)).symm
            (definition57MoleculeDataIsoConfigurationEquiv (d := d)
              relabeling.dataIso targetZ)) 0))
  rw [definition57ExactEquation510_permuted_merged_eq
    (family source) (family target) relabeling targetZ]
  exact congrArg definition57PropositionIndicator
    (propext (coherence.order_event_iff relabeling _))

/-- Complete factorwise naturality of the certified equation-(5.10) family
from subdomain permuted ambient coherence. -/
def toFactorNaturality
    (coherence :
      Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
        truncated family) :
    Definition510Equation529SubdomainCarrierExactFactorNaturality
      (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
        truncated family) where
  indexEquiv source target relabeling :=
    Equiv.sumCongr
      (definition57ExactEquation510UniformClusterEquiv relabeling)
      (Equiv.sumCongr
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso)
        (Equiv.refl Unit))
  factor_covariant source target relabeling sourceIndex targetZ := by
    cases sourceIndex with
    | inl cluster =>
        exact coherence.cluster_covariant_derived
          source target relabeling cluster targetZ
    | inr remaining =>
        cases remaining with
        | inl pair =>
            exact coherence.pair_covariant_derived
              source target relabeling pair targetZ
        | inr u =>
            cases u
            exact coherence.order_covariant_derived
              source target relabeling targetZ

end Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary

/-! ## Subdomain factorized presentation and endpoint -/

/-- An equation-(5.29) presentation on the subdomain from associated
transports and two literal finite factor products. -/
def definition510Equation529SubdomainFactorizedPresentation
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : D) →
      Definition57AssociatedTransportRealization d ell (emb M).1 epsilon tau)
    (truncatedFactors :
      Definition510Equation529SubdomainCarrierExactFactorFamily d emb)
    (allowedPrimeFactors :
      Definition510Equation529SubdomainCarrierExactFactorFamily d emb) :
    Definition510Equation529SubdomainCarrierExactPresentation d emb where
  transport M := (associated M).transportOperator
  truncatedIndicator := truncatedFactors.multiplier
  allowedPrimeNoninteractionMultiplier := allowedPrimeFactors.multiplier

/-- The subdomain factorized presentation with the uniform certified
equation-(5.10) truncated factors. -/
def definition510Equation529SubdomainFactorizedPresentation_ofUniform
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family :
      Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : D) →
      Definition57AssociatedTransportRealization d ell (emb M).1 epsilon tau)
    (allowedPrime :
      Definition510Equation529SubdomainCarrierExactFactorFamily d emb) :
    Definition510Equation529SubdomainCarrierExactPresentation d emb :=
  definition510Equation529SubdomainFactorizedPresentation associated
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
      truncated family)
    allowedPrime

/-- The uniform subdomain presentation retains the certified equation-(5.10)
truncated-indicator semantics through each carrier chart. -/
theorem
    definition510Equation529SubdomainFactorizedPresentation_ofUniform_truncatedIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family :
      Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : D) →
      Definition57AssociatedTransportRealization d ell (emb M).1 epsilon tau)
    (allowedPrime :
      Definition510Equation529SubdomainCarrierExactFactorFamily d emb)
    (M : D) (z0 : Definition51FullConfiguration d N) :
    (definition510Equation529SubdomainFactorizedPresentation_ofUniform
        truncated family associated allowedPrime).truncatedIndicator M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
      definition57ExactTruncatedMoleculeIndicator
        truncated (emb M).1 (family M) z0 :=
  definition57ExactEquation510SubdomainUniformTruncatedFactorFamily_multiplier_chart_restrict
    truncated family M z0

/-- Flow-map conjugacy and factorwise naturality of both finite products
supply the three component covariance laws on the subdomain. -/
theorem definition510Equation529SubdomainComponentNaturality_ofFactorized
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : D) →
      Definition57AssociatedTransportRealization d ell (emb M).1 epsilon tau}
    {truncatedFactors :
      Definition510Equation529SubdomainCarrierExactFactorFamily d emb}
    {allowedPrimeFactors :
      Definition510Equation529SubdomainCarrierExactFactorFamily d emb}
    (flowMap_covariant : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (targetZ : Boltzmann.Configuration d
        (emb target).1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (truncated_natural :
      Definition510Equation529SubdomainCarrierExactFactorNaturality
        truncatedFactors)
    (allowedPrime_natural :
      Definition510Equation529SubdomainCarrierExactFactorNaturality
        allowedPrimeFactors) :
    Definition510Equation529SubdomainCarrierExactComponentNaturality
      (definition510Equation529SubdomainFactorizedPresentation associated
        truncatedFactors allowedPrimeFactors) where
  transport_covariant source target relabeling :=
    definition57AssociatedTransportOperator_covariant_of_flowMap
      (emb source).1 (emb target).1 (associated source) (associated target)
      (definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso)
      (flowMap_covariant source target relabeling)
  truncatedIndicator_covariant source target relabeling targetZ :=
    truncated_natural.multiplier_covariant
      source target relabeling targetZ
  allowedPrimeNoninteractionMultiplier_covariant
      source target relabeling targetZ :=
    allowedPrime_natural.multiplier_covariant
      source target relabeling targetZ

/-- Subdomain permuted coherence, flow-map conjugacy, and `AL'(F)` factorwise
naturality imply subdomain carrier-exact equation (5.15) for the factorized
equation-(5.29) artificial Penrose operator. -/
theorem definition510Equation529Subdomain_equation515_ofPermutedAmbientCoherence
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    {family :
      Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : D) →
      Definition57AssociatedTransportRealization d ell (emb M).1 epsilon tau}
    {allowedPrime :
      Definition510Equation529SubdomainCarrierExactFactorFamily d emb}
    (coherence :
      Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
        truncated family)
    (flowMap_covariant : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (targetZ : Boltzmann.Configuration d
        (emb target).1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529SubdomainCarrierExactFactorNaturality
        allowedPrime) :
    Definition57SubdomainEquation515CarrierExact emb
      (definition510Equation529SubdomainFactorizedPresentation_ofUniform
        truncated family associated
        allowedPrime).artificialPenroseOperator :=
  (definition510Equation529SubdomainComponentNaturality_ofFactorized
    flowMap_covariant coherence.toFactorNaturality
    allowedPrime_natural).artificialPenroseOperator_equation515

set_option maxHeartbeats 1000000 in
/-- **Canonical subdomain equation (5.15).**  For a selected complete
O-deletion on each member of the subdomain, proved global O-deletion
confluence supplies coherence, and the factorized presentation satisfies
carrier-exact equation (5.15) on the subdomain.  Partial-dynamics covariance,
the local governing-value boundary, flow-map conjugacy, and `AL'(F)`
factorwise naturality remain explicit. -/
theorem definition510Equation529CanonicalSubdomain_equation515
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (globalDeletion : ∀ M : D, AllODeletedCMolecule (emb M).1.molecule.data)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : D) →
      Definition57AssociatedTransportRealization d ell (emb M).1 epsilon tau}
    {allowedPrime :
      Definition510Equation529SubdomainCarrierExactFactorFamily d emb}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (flowMap_covariant : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (targetZ : Boltzmann.Configuration d
        (emb target).1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529SubdomainCarrierExactFactorNaturality
        allowedPrime) :
    Definition57SubdomainEquation515CarrierExact emb
      (definition510Equation529SubdomainFactorizedPresentation_ofUniform
        truncated
        (definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
          emb globalDeletion)
        associated allowedPrime).artificialPenroseOperator :=
  definition510Equation529Subdomain_equation515_ofPermutedAmbientCoherence
    (definition57ExactCanonicalSubdomainPermutedAmbientCoherenceBoundary_ofProvedAllODeletionIsoNormalFormCriterion
      emb globalDeletion hcovariant localGoverning)
    flowMap_covariant allowedPrime_natural

end

end Boltzmann.HardSphere
