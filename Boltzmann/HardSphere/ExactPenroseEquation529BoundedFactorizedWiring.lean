module

public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedCarrierExactNaturality
public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality

/-!
# Bounded factorized wiring for equations (5.10) and (5.29)

This module migrates the factorized equation-(5.29) chain to the fixed-`N`
bounded molecule domain.  It defines finite factor families and factorwise
naturality on that domain, restricts legacy all-molecule factor families,
and constructs the certified equation-(5.10) factor family by reusing the
existing pointwise ambient factors.  The chart theorem below proves that its
complete multiplier is exactly the certified truncated indicator.

The three event clauses of bounded permuted ambient coherence yield
factorwise covariance of the cluster, joined-pair, and order factors.  Actual
flow-map conjugacy then gives covariance of the associated transport, so the
bounded equation-(5.29) presentation satisfies bounded carrier-exact equation
(5.15).  The final implication is non-circular: covariance of the assembled
artificial Penrose operator is a conclusion, not an input.

This file does not construct bounded permuted ambient coherence.  The existing
cluster, joined-pair, oriented-docking, and canonical criterion APIs are still
indexed by the obsolete all-molecule boundary family; generalizing them to
endpoint-local boundaries remains separate work.  No inhabitant of a global
all-O deletion family, the all-O normal-form criterion, docking data, bounded
permuted coherence, associated transports, or a general `AL'(F)` family is
asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Bounded finite factor families -/

/-- A finite family of real factors on the normalized carrier of every
fixed-`N` bounded one-layer molecule. -/
structure Definition510Equation529BoundedCarrierExactFactorFamily
    (d N ell : ℕ) where
  /-- The finite factor index type at one bounded molecule. -/
  Index : Definition57BoundedOneLayerMolecule N ell → Type
  /-- Finiteness of the factor index at every bounded molecule. -/
  indexFintype : ∀ M, Fintype (Index M)
  /-- The normalized real-valued factor selected by an index. -/
  factor : (M : Definition57BoundedOneLayerMolecule N ell) → Index M →
    Definition57Function
      (Boltzmann.Configuration d
        M.1.molecule.data.incidence.lineCount)

namespace Definition510Equation529BoundedCarrierExactFactorFamily

variable {d N ell : ℕ}

/-- The complete multiplier obtained by taking the finite product of all
factors at each bounded molecule. -/
def multiplier
    (family : Definition510Equation529BoundedCarrierExactFactorFamily
      d N ell) :
    Definition510Equation529BoundedCarrierExactMultiplierFamily d N ell :=
  fun M z =>
    letI := family.indexFintype M
    ∏ index : family.Index M, family.factor M index z

end Definition510Equation529BoundedCarrierExactFactorFamily

/-- Factorwise covariance on the bounded domain.  The index equivalence is
source-to-target, while target factor values pull back to source coordinates. -/
structure Definition510Equation529BoundedCarrierExactFactorNaturality
    {d N ell : ℕ}
    (family : Definition510Equation529BoundedCarrierExactFactorFamily
      d N ell) where
  /-- Transport of finite factor indices along a bounded relabeling. -/
  indexEquiv : ∀
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (_relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target),
      family.Index source ≃ family.Index target
  /-- Covariance of corresponding factors in target-to-source coordinates. -/
  factor_covariant : ∀
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (sourceIndex : family.Index source)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount),
      family.factor target
          (indexEquiv source target relabeling sourceIndex) targetZ =
        family.factor source sourceIndex
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)

namespace Definition510Equation529BoundedCarrierExactFactorNaturality

variable {d N ell : ℕ}
  {family : Definition510Equation529BoundedCarrierExactFactorFamily
    d N ell}

/-- Factorwise covariance implies covariance of the complete finite-product
multiplier. -/
theorem multiplier_covariant
    (natural :
      Definition510Equation529BoundedCarrierExactFactorNaturality family)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount) :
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

end Definition510Equation529BoundedCarrierExactFactorNaturality

/-! ## Mechanical restriction of an existing all-molecule factor family -/

/-- Restrict a legacy normalized factor family to the fixed-`N` bounded
molecule subtype.  This is useful for an existing `AL'(F)` realization. -/
def definition510Equation529RestrictFactorFamilyToBounded
    {d N ell : ℕ}
    (family : Definition510Equation529CarrierExactFactorFamily d ell) :
    Definition510Equation529BoundedCarrierExactFactorFamily d N ell where
  Index M := family.Index M.1
  indexFintype M := family.indexFintype M.1
  factor M := family.factor M.1

/-- Restrict legacy factorwise naturality to bounded molecules. -/
def definition510Equation529RestrictFactorNaturalityToBounded
    {d N ell : ℕ}
    {family : Definition510Equation529CarrierExactFactorFamily d ell}
    (natural : Definition510Equation529CarrierExactFactorNaturality family) :
    Definition510Equation529BoundedCarrierExactFactorNaturality
      (definition510Equation529RestrictFactorFamilyToBounded
        (N := N) family) where
  indexEquiv source target relabeling :=
    natural.indexEquiv source.1 target.1 relabeling
  factor_covariant source target relabeling sourceIndex targetZ :=
    natural.factor_covariant source.1 target.1 relabeling
      sourceIndex targetZ

/-! ## The bounded certified equation-(5.10) factor family -/

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- The literal three-summand certified equation-(5.10) factor family on the
bounded domain: cluster, joined cluster-edge pair, and order factors. -/
def definition57ExactEquation510BoundedUniformTruncatedFactorFamily
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family :
      Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily
        N ell) :
    Definition510Equation529BoundedCarrierExactFactorFamily d N ell where
  Index M := Definition57ExactEquation510FactorIndex M.1
  indexFintype _ := inferInstance
  factor M index :=
    definition57ExactEquation510NormalizeAmbientFactor (family M)
      (definition57ExactEquation510AmbientFactor
        truncated M.1 (family M) index)

/-- Through the exact carrier chart, the complete bounded factor product is
the certified equation-(5.10) truncated molecule indicator. -/
theorem
    definition57ExactEquation510BoundedUniformTruncatedFactorFamily_multiplier_chart_restrict
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family :
      Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily
        N ell)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
        truncated family).multiplier M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
      definition57ExactTruncatedMoleculeIndicator
        truncated M.1 (family M) z0 := by
  classical
  calc
    (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
        truncated family).multiplier M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
        ∏ index : Definition57ExactEquation510FactorIndex M.1,
          definition57ExactEquation510AmbientFactor
            truncated M.1 (family M) index z0 := by
      unfold Definition510Equation529BoundedCarrierExactFactorFamily.multiplier
      exact Finset.prod_congr rfl fun index _ =>
        definition57ExactEquation510NormalizeAmbientFactor_chart_restrict
          (family M)
          (definition57ExactEquation510AmbientFactor
            truncated M.1 (family M) index)
          (definition57ExactEquation510AmbientFactor_dependsOnly
            truncated M.1 (family M) index)
          z0
    _ = definition57ExactTruncatedMoleculeIndicator
        truncated M.1 (family M) z0 :=
      definition57ExactEquation510AmbientFactor_product_eq_truncatedIndicator
        truncated M.1 (family M) z0

/-! ## Bounded permuted coherence gives factorwise naturality -/

namespace Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary

variable {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilonT tauT Lambda Gamma rule}
  {family :
    Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily N ell}

/-- Bounded permuted cluster-event coherence implies covariance of every
normalized cluster factor. -/
theorem cluster_covariant_derived
    (coherence :
      Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
        truncated family)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (cluster : Definition57ExactCluster source.1.molecule)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
        truncated family).factor target
        (Sum.inl
          (definition57ExactEquation510UniformClusterEquiv
            relabeling cluster)) targetZ =
      (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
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

/-- Bounded permuted joined-pair-event coherence implies covariance of every
normalized joined-pair interaction factor. -/
theorem pair_covariant_derived
    (coherence :
      Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
        truncated family)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (pair : Definition57ExactJoinedClusterEdgePair source.1)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
        truncated family).factor target
        (Sum.inr (Sum.inl
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair))) targetZ =
      (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
          truncated family).factor source (Sum.inr (Sum.inl pair))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  show definition57ExactJoinedPairInteractionIndicator truncated target.1
      (family target)
      (definition51MergeConfiguration (family target).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family target)).symm targetZ) 0)
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair) =
    definition57ExactJoinedPairInteractionIndicator truncated source.1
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

/-- Bounded permuted order-event coherence implies covariance of the
normalized certified order factor. -/
theorem order_covariant_derived
    (coherence :
      Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
        truncated family)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
        truncated family).factor target (Sum.inr (Sum.inr Unit.unit))
        targetZ =
      (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
          truncated family).factor source (Sum.inr (Sum.inr Unit.unit))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  show definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated target.1
        (family target).ambient
        (definition51MergeConfiguration
          (family target).ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            (family target)).symm targetZ) 0)) =
    definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated source.1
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

/-- Assemble complete factorwise naturality of the bounded certified
equation-(5.10) family from bounded permuted ambient coherence. -/
def toFactorNaturality
    (coherence :
      Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
        truncated family) :
    Definition510Equation529BoundedCarrierExactFactorNaturality
      (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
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

end Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary

/-! ## Bounded factorized presentation and endpoint -/

/-- Build a bounded equation-(5.29) presentation from associated transports
and two literal finite factor products. -/
def definition510Equation529BoundedFactorizedPresentation
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau)
    (truncatedFactors :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell)
    (allowedPrimeFactors :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell) :
    Definition510Equation529BoundedCarrierExactPresentation d N ell where
  transport M := (associated M).transportOperator
  truncatedIndicator := truncatedFactors.multiplier
  allowedPrimeNoninteractionMultiplier := allowedPrimeFactors.multiplier

/-- Specialize the bounded factorized presentation to the uniform certified
equation-(5.10) truncated factors. -/
def definition510Equation529BoundedFactorizedPresentation_ofUniform
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family :
      Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily
        N ell)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau)
    (allowedPrime :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell) :
    Definition510Equation529BoundedCarrierExactPresentation d N ell :=
  definition510Equation529BoundedFactorizedPresentation associated
    (definition57ExactEquation510BoundedUniformTruncatedFactorFamily
      truncated family)
    allowedPrime

/-- The specialized factorized presentation retains the exact certified
equation-(5.10) truncated-indicator semantics through each carrier chart. -/
theorem
    definition510Equation529BoundedFactorizedPresentation_ofUniform_truncatedIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family :
      Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily
        N ell)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau)
    (allowedPrime :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    (definition510Equation529BoundedFactorizedPresentation_ofUniform
        truncated family associated allowedPrime).truncatedIndicator M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
      definition57ExactTruncatedMoleculeIndicator
        truncated M.1 (family M) z0 :=
  definition57ExactEquation510BoundedUniformTruncatedFactorFamily_multiplier_chart_restrict
    truncated family M z0

/-- Actual flow-map conjugacy and factorwise naturality of both finite
products supply the three component covariance laws of bounded equation
(5.29). -/
theorem definition510Equation529BoundedComponentNaturality_ofFactorized
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau}
    {truncatedFactors :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell}
    {allowedPrimeFactors :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell}
    (flowMap_covariant : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (truncated_natural :
      Definition510Equation529BoundedCarrierExactFactorNaturality
        truncatedFactors)
    (allowedPrime_natural :
      Definition510Equation529BoundedCarrierExactFactorNaturality
        allowedPrimeFactors) :
    Definition510Equation529BoundedCarrierExactComponentNaturality
      (definition510Equation529BoundedFactorizedPresentation associated
        truncatedFactors allowedPrimeFactors) where
  transport_covariant source target relabeling :=
    definition57AssociatedTransportOperator_covariant_of_flowMap
      source.1 target.1 (associated source) (associated target)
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

/-- Bounded permuted coherence, actual flow-map conjugacy, and bounded
`AL'(F)` factorwise naturality imply fixed-`N` carrier-exact equation (5.15)
for the factorized equation-(5.29) artificial Penrose operator. -/
theorem definition510Equation529Bounded_equation515_ofPermutedAmbientCoherence
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {family :
      Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily
        N ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau}
    {allowedPrime :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell}
    (coherence :
      Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
        truncated family)
    (flowMap_covariant : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529BoundedCarrierExactFactorNaturality
        allowedPrime) :
    Definition57BoundedEquation515CarrierExact d N ell
      (definition510Equation529BoundedFactorizedPresentation_ofUniform
        truncated family associated
        allowedPrime).artificialPenroseOperator :=
  (definition510Equation529BoundedComponentNaturality_ofFactorized
    flowMap_covariant coherence.toFactorNaturality
    allowedPrime_natural).artificialPenroseOperator_equation515

end

end Boltzmann.HardSphere
