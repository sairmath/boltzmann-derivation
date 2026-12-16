module

public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactNaturality

/-!
# Flow-level naturality criteria for equation (5.29)

The transport component of equation (5.29) is the Definition-3.22
fiber-sum operator.  Its covariance must therefore be derived from the
underlying prescribed flow, rather than postulated as an equality of
assembled Penrose operators.

This file proves that an exact conjugacy of the two prescribed flow maps
induces covariance of their honest linear fiber-sum operators.  It then
packages the two multipliers in equation (5.29) as finite products and
derives their covariance by reindexing the individual factors.  Combining
these results gives equation (5.15) from flow-map conjugacy and factorwise
naturality only.

The file does not claim that the existing ambient
`Definition510Equation529RetainedBoundary` supplies these carrier-exact
families.  That construction still requires retained-boundary transport,
locality of the ambient equation-(5.10) indicator, and naturality of the
realized `AL'(F)` factors.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Prescribed-flow covariance -/

/-- The exact equivalence between the target prescribed-flow fiber and the
source prescribed-flow fiber induced by a covariant configuration map. -/
def definition57AssociatedTransportFlowPreimageEquiv
    {d ell : ℕ} (source target : Definition57OneLayerMolecule ell)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceBase : Definition57AssociatedTransportRealization
      d ell source epsilon tau)
    (targetBase : Definition57AssociatedTransportRealization
      d ell target epsilon tau)
    (coordinate :
      Boltzmann.Configuration d target.molecule.data.incidence.lineCount ≃
        Boltzmann.Configuration d source.molecule.data.incidence.lineCount)
    (sourceTime targetTime : ℝ≥0)
    (flowMap_covariant : ∀ targetZ,
      coordinate (targetBase.flow.flowMap targetTime targetZ) =
        sourceBase.flow.flowMap sourceTime (coordinate targetZ))
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount)
    (sourceZ : Boltzmann.Configuration d
      source.molecule.data.incidence.lineCount)
    (output_covariant : coordinate targetZ = sourceZ) :
    ModifiedFlowPreimage targetBase.flow.dynamics.realization targetTime targetZ ≃
      ModifiedFlowPreimage sourceBase.flow.dynamics.realization sourceTime
        sourceZ where
  toFun input := ⟨coordinate input.1, by
    change sourceBase.flow.flowMap sourceTime (coordinate input.1) =
      sourceZ
    calc
      sourceBase.flow.flowMap sourceTime (coordinate input.1) =
          coordinate (targetBase.flow.flowMap targetTime input.1) :=
        (flowMap_covariant input.1).symm
      _ = coordinate targetZ := congrArg coordinate input.2
      _ = sourceZ := output_covariant⟩
  invFun input := ⟨coordinate.symm input.1, by
    change targetBase.flow.flowMap targetTime (coordinate.symm input.1) = targetZ
    apply coordinate.injective
    calc
      coordinate
          (targetBase.flow.flowMap targetTime (coordinate.symm input.1)) =
        sourceBase.flow.flowMap sourceTime
          (coordinate (coordinate.symm input.1)) :=
            flowMap_covariant (coordinate.symm input.1)
      _ = sourceBase.flow.flowMap sourceTime input.1 := by simp
      _ = sourceZ := input.2
      _ = coordinate targetZ := output_covariant.symm⟩
  left_inv input := by
    apply Subtype.ext
    simp
  right_inv input := by
    apply Subtype.ext
    simp

@[simp]
theorem definition57AssociatedTransportFlowPreimageEquiv_apply_val
    {d ell : ℕ} (source target : Definition57OneLayerMolecule ell)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceBase : Definition57AssociatedTransportRealization
      d ell source epsilon tau)
    (targetBase : Definition57AssociatedTransportRealization
      d ell target epsilon tau)
    (coordinate :
      Boltzmann.Configuration d target.molecule.data.incidence.lineCount ≃
        Boltzmann.Configuration d source.molecule.data.incidence.lineCount)
    (sourceTime targetTime : ℝ≥0)
    (flowMap_covariant : ∀ targetZ,
      coordinate (targetBase.flow.flowMap targetTime targetZ) =
        sourceBase.flow.flowMap sourceTime (coordinate targetZ))
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount)
    (sourceZ : Boltzmann.Configuration d
      source.molecule.data.incidence.lineCount)
    (output_covariant : coordinate targetZ = sourceZ)
    (input : ModifiedFlowPreimage
      targetBase.flow.dynamics.realization targetTime targetZ) :
    (definition57AssociatedTransportFlowPreimageEquiv source target
      sourceBase targetBase coordinate sourceTime targetTime
        flowMap_covariant targetZ sourceZ output_covariant input).1 =
        coordinate input.1 :=
  rfl

/-- Exact covariance of the Definition-3.22 transport follows from
conjugacy of the two actual prescribed flow maps at the one-layer time
`tau`.

The summability proof terms need not be compared.  Each realization already
supplies universal fiber summability, and the fiber equivalence induced by
`coordinate` identifies the two displayed sums. -/
theorem definition57AssociatedTransportOperator_covariant_of_flowMap
    {d ell : ℕ} (source target : Definition57OneLayerMolecule ell)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceBase : Definition57AssociatedTransportRealization
      d ell source epsilon tau)
    (targetBase : Definition57AssociatedTransportRealization
      d ell target epsilon tau)
    (coordinate :
      Boltzmann.Configuration d target.molecule.data.incidence.lineCount ≃
        Boltzmann.Configuration d source.molecule.data.incidence.lineCount)
    (flowMap_covariant : ∀ targetZ,
      coordinate (targetBase.flow.flowMap tau.1 targetZ) =
        sourceBase.flow.flowMap tau.1 (coordinate targetZ)) :
    definition57ConjugateLinearOperator coordinate
        targetBase.transportOperator =
      sourceBase.transportOperator := by
  apply LinearMap.ext
  intro f
  funext sourceZ
  rw [definition57ConjugateLinearOperator_apply]
  change modifiedFlowOperator targetBase.flow.dynamics.realization
      (associatedTransportTime target.molecule.data tau.1)
      (definition57PullbackFunction coordinate f)
      (targetBase.rawSummable (definition57PullbackFunction coordinate f))
      (coordinate.symm sourceZ) =
    modifiedFlowOperator sourceBase.flow.dynamics.realization
      (associatedTransportTime source.molecule.data tau.1) f
      (sourceBase.rawSummable f) sourceZ
  rw [modifiedFlowOperator_eq_tsum, modifiedFlowOperator_eq_tsum]
  have associatedFlowMap_covariant : ∀ targetZ,
      coordinate (targetBase.flow.flowMap
          (associatedTransportTime target.molecule.data tau.1) targetZ) =
        sourceBase.flow.flowMap
          (associatedTransportTime source.molecule.data tau.1)
          (coordinate targetZ) := by
    intro targetZ
    simpa [definition57AssociatedTransportTime_eq_tau] using
      flowMap_covariant targetZ
  let reindex := definition57AssociatedTransportFlowPreimageEquiv
    source target sourceBase targetBase coordinate
      (associatedTransportTime source.molecule.data tau.1)
      (associatedTransportTime target.molecule.data tau.1)
      associatedFlowMap_covariant (coordinate.symm sourceZ) sourceZ
      (coordinate.apply_symm_apply sourceZ)
  simpa [reindex, definition57PullbackFunction] using
    (reindex.tsum_eq (fun input ↦ f input.1))

/-! ## Finite factor families -/

/-- A finite family of real factors on the exact normalized carrier of each
one-layer molecule.  It can represent either all factors in the
equation-(5.10) truncated indicator or all realized `AL'(F)`
noninteraction factors. -/
structure Definition510Equation529CarrierExactFactorFamily
    (d ell : ℕ) where
  Index : Definition57OneLayerMolecule ell → Type
  indexFintype : ∀ M, Fintype (Index M)
  factor : (M : Definition57OneLayerMolecule ell) → Index M →
    Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)

namespace Definition510Equation529CarrierExactFactorFamily

variable {d ell : ℕ}

/-- The complete multiplier obtained from one finite factor family. -/
def multiplier
    (family : Definition510Equation529CarrierExactFactorFamily d ell) :
    Definition510Equation529CarrierExactMultiplierFamily d ell :=
  fun M z ↦
    letI := family.indexFintype M
    ∏ index : family.Index M, family.factor M index z

end Definition510Equation529CarrierExactFactorFamily

/-- Factorwise relabeling data.  The index equivalence is oriented from the
source molecule to the target molecule; each corresponding target factor is
the pullback of its source factor along the exact configuration map. -/
structure Definition510Equation529CarrierExactFactorNaturality
    {d ell : ℕ}
    (family : Definition510Equation529CarrierExactFactorFamily d ell)
    where
  indexEquiv : ∀
    (source target : Definition57OneLayerMolecule ell)
    (_relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule),
      family.Index source ≃ family.Index target
  factor_covariant : ∀
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceIndex : family.Index source)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount),
      family.factor target
          (indexEquiv source target relabeling sourceIndex) targetZ =
        family.factor source sourceIndex
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)

namespace Definition510Equation529CarrierExactFactorNaturality

variable {d ell : ℕ}
  {family : Definition510Equation529CarrierExactFactorFamily d ell}

/-- Reindexing a finite family factor by factor proves covariance of its
complete multiplier. -/
theorem multiplier_covariant
    (natural : Definition510Equation529CarrierExactFactorNaturality family)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    family.multiplier target targetZ =
      family.multiplier source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  letI := family.indexFintype source
  letI := family.indexFintype target
  exact (Fintype.prod_equiv
    (natural.indexEquiv source target relabeling)
    (fun sourceIndex ↦ family.factor source sourceIndex
      (definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso targetZ))
    (fun targetIndex ↦ family.factor target targetIndex targetZ)
    (fun sourceIndex ↦
      (natural.factor_covariant source target relabeling
        sourceIndex targetZ).symm)).symm

end Definition510Equation529CarrierExactFactorNaturality

/-! ## A factorized carrier-exact equation-(5.29) family -/

/-- Carrier-exact equation-(5.29) data whose transport is the concrete
Definition-3.22 associated transport and whose two multipliers are literal
finite products. -/
structure Definition510Equation529CarrierExactFactorizedRealization
    (d ell : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth) where
  associated : (M : Definition57OneLayerMolecule ell) →
    Definition57AssociatedTransportRealization d ell M epsilon tau
  truncatedFactors :
    Definition510Equation529CarrierExactFactorFamily d ell
  allowedPrimeFactors :
    Definition510Equation529CarrierExactFactorFamily d ell

namespace Definition510Equation529CarrierExactFactorizedRealization

variable {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- Forget factorization while retaining the literal equation-(5.29)
operator presentation. -/
def toPresentation
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau) :
    Definition510Equation529CarrierExactPresentation d ell where
  transport := fun M ↦ (realization.associated M).transportOperator
  truncatedIndicator := realization.truncatedFactors.multiplier
  allowedPrimeNoninteractionMultiplier :=
    realization.allowedPrimeFactors.multiplier

end Definition510Equation529CarrierExactFactorizedRealization

/-- The non-circular inputs sufficient for naturality of a factorized
carrier-exact equation-(5.29) family: conjugacy of actual prescribed flow
maps and factorwise naturality of the two finite products. -/
structure Definition510Equation529CarrierExactFactorizedNaturality
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau) where
  flowMap_covariant : ∀
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((realization.associated target).flow.flowMap tau.1 targetZ) =
        (realization.associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)
  truncatedFactors_natural :
    Definition510Equation529CarrierExactFactorNaturality
      realization.truncatedFactors
  allowedPrimeFactors_natural :
    Definition510Equation529CarrierExactFactorNaturality
      realization.allowedPrimeFactors

namespace Definition510Equation529CarrierExactFactorizedNaturality

variable {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {realization : Definition510Equation529CarrierExactFactorizedRealization
    d ell epsilon tau}

/-- Flow-map and factorwise naturality imply all three component covariance
fields used by the carrier-exact equation-(5.29) assembly. -/
theorem toComponentNaturality
    (natural : Definition510Equation529CarrierExactFactorizedNaturality
      realization) :
    Definition510Equation529CarrierExactComponentNaturality
      realization.toPresentation where
  transport_covariant source target relabeling :=
    definition57AssociatedTransportOperator_covariant_of_flowMap
      source target (realization.associated source)
      (realization.associated target)
      (definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso)
      (natural.flowMap_covariant source target relabeling)
  truncatedIndicator_covariant source target relabeling targetZ :=
    natural.truncatedFactors_natural.multiplier_covariant
      source target relabeling targetZ
  allowedPrimeNoninteractionMultiplier_covariant
      source target relabeling targetZ :=
    natural.allowedPrimeFactors_natural.multiplier_covariant
      source target relabeling targetZ

/-- The factorized equation-(5.29) family satisfies Definition 5.7(2c),
equation (5.15), without an operator-level covariance hypothesis. -/
theorem artificialPenroseOperator_equation515
    (natural : Definition510Equation529CarrierExactFactorizedNaturality
      realization) :
    Definition57Equation515CarrierExact d ell
      realization.toPresentation.artificialPenroseOperator :=
  natural.toComponentNaturality.artificialPenroseOperator_equation515

end Definition510Equation529CarrierExactFactorizedNaturality

end

end Boltzmann.HardSphere
