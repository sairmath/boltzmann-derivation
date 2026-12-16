module

public import Boltzmann.HardSphere.ExactPenroseEquation529FullBoundedExtension
public import Boltzmann.HardSphere.Definition514MarkedEquation542IntegrableAE
public import Boltzmann.HardSphere.ModifiedDynamicsAEPiecewiseLiouville
public import Boltzmann.HardSphere.Proposition45

/-!
# Integrability of the (5.29) operator output, and the (5.42) integrand

Locked source: arXiv:2408.07818v3, Definition 3.22 and equation (3.4),
printed pages 27 and 32; Proposition 4.5(4), printed page 35; Proposition
5.10 and equation (5.29), printed pages 43-44; equation (5.42), printed page
50.

The (5.42) integrand is the artificial Penrose operator applied to the tensor
input `f^A ⊗ E_H`.  In the factorized form (5.29) the operator is the
associated transport of a bounded measurable multiple of its input, so its
output is integrable as soon as the input is and the associated transport
preserves `L^1`, which is Proposition 4.5(4) for the prescribed dynamics of
the molecule.  This file records that reduction and feeds it to the
almost-everywhere integrability premise of the marked (5.61) chain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped BigOperators NNReal

noncomputable section

/-! ## `L^1` preservation of the associated transport -/

namespace Definition57AssociatedTransportRealization

variable {d ell : ℕ} {M : Definition57OneLayerMolecule ell} {epsilon : ℝ}
  {tau : PositiveLayerWidth}

/-- Proposition 4.5(4) for the prescribed dynamics of the molecule. -/
def PreservesL1 (realization : Definition57AssociatedTransportRealization d ell M epsilon tau) :
    Prop :=
  ModifiedFlowPreservesL1Integral realization.flow.dynamics.realization

theorem integrable_transportOperator
    {realization : Definition57AssociatedTransportRealization d ell M epsilon tau}
    (h : realization.PreservesL1)
    {f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ}
    (hf : Integrable f) : Integrable (realization.transportOperator f) :=
  (h (associatedTransportTime M.molecule.data tau.1) f hf).transportedIntegrable

theorem integral_transportOperator
    {realization : Definition57AssociatedTransportRealization d ell M epsilon tau}
    (h : realization.PreservesL1)
    {f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ}
    (hf : Integrable f) :
    (∫ z, realization.transportOperator f z) = ∫ z, f z :=
  (h (associatedTransportTime M.molecule.data tau.1) f hf).integral_eq

/-- A Liouville decomposition of the prescribed flow at every time gives
`L^1` preservation (CYCLE 335 on the total realization). -/
theorem preservesL1_of_piecewise
    (realization : Definition57AssociatedTransportRealization d ell M epsilon tau)
    (P : ∀ t : ℝ≥0, (ModifiedDynamicsAERealization.ofTotal
      realization.flow.dynamics.realization).PiecewiseMeasurePreservingFlow t) :
    realization.PreservesL1 :=
  (ModifiedDynamicsAERealization.ofTotal_preservesL1Integral_iff _).1
    (ModifiedDynamicsAERealization.preservesL1Integral_of_piecewise _ P)

end Definition57AssociatedTransportRealization

/-! ## Bounded measurable multipliers -/

namespace Definition510Equation529SubdomainCarrierExactPresentation

variable {d N ell : ℕ} {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}

/-- The two multipliers of (5.29) are measurable and take values in `[0, 1]`. -/
structure BoundedMeasurableMultipliers
    (presentation : Definition510Equation529SubdomainCarrierExactPresentation d emb) :
    Prop where
  truncated_measurable : ∀ M, Measurable (presentation.truncatedIndicator M)
  truncated_nonneg : ∀ M z, 0 ≤ presentation.truncatedIndicator M z
  truncated_le_one : ∀ M z, presentation.truncatedIndicator M z ≤ 1
  allowed_measurable : ∀ M, Measurable (presentation.allowedPrimeNoninteractionMultiplier M)
  allowed_nonneg : ∀ M z, 0 ≤ presentation.allowedPrimeNoninteractionMultiplier M z
  allowed_le_one : ∀ M z, presentation.allowedPrimeNoninteractionMultiplier M z ≤ 1

/-- The multiplied input is integrable. -/
theorem integrable_multiplied
    {presentation : Definition510Equation529SubdomainCarrierExactPresentation d emb}
    (hmult : presentation.BoundedMeasurableMultipliers) (M : D)
    {f : Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount → ℝ}
    (hf : Integrable f) :
    Integrable fun z0 => presentation.truncatedIndicator M z0 *
      (presentation.allowedPrimeNoninteractionMultiplier M z0 * f z0) := by
  have h1 : Integrable fun z0 => presentation.allowedPrimeNoninteractionMultiplier M z0 * f z0 :=
    hf.bdd_mul (hmult.allowed_measurable M).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z0 => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmult.allowed_nonneg M z0)]
        exact hmult.allowed_le_one M z0)
  exact h1.bdd_mul (hmult.truncated_measurable M).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z0 => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hmult.truncated_nonneg M z0)]
      exact hmult.truncated_le_one M z0)

/-- **The (5.29) output is integrable** when the transport preserves
integrability. -/
theorem integrable_artificialPenroseOperator
    {presentation : Definition510Equation529SubdomainCarrierExactPresentation d emb}
    (hmult : presentation.BoundedMeasurableMultipliers) (M : D)
    (htransport : ∀ g : Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount → ℝ,
      Integrable g → Integrable (presentation.transport M g))
    {f : Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount → ℝ}
    (hf : Integrable f) :
    Integrable (presentation.artificialPenroseOperator M f) := by
  have hg := htransport _ (integrable_multiplied hmult M hf)
  refine (hg.const_mul (overlapAtomSign (emb M).1.molecule.data)).congr
    (Filter.Eventually.of_forall fun z => ?_)
  exact (presentation.artificialPenroseOperator_apply M f z).symm

end Definition510Equation529SubdomainCarrierExactPresentation

/-! ## The factorized uniform presentation -/

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

private theorem propositionIndicator_nonneg (event : Prop) :
    0 ≤ definition57PropositionIndicator event := by
  unfold definition57PropositionIndicator
  split_ifs <;> norm_num

private theorem propositionIndicator_le_one (event : Prop) :
    definition57PropositionIndicator event ≤ 1 := by
  unfold definition57PropositionIndicator
  split_ifs <;> norm_num

private theorem truncatedMoleculeIndicator_nonneg
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {ell' : ℕ} (M : Definition53OneLayerCMolecule N ell')
    (z0 : Definition51FullConfiguration d N) :
    0 ≤ definition53TruncatedMoleculeIndicator truncated M z0 := by
  unfold definition53TruncatedMoleculeIndicator
  split_ifs <;> norm_num

private theorem truncatedMoleculeIndicator_le_one
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {ell' : ℕ} (M : Definition53OneLayerCMolecule N ell')
    (z0 : Definition51FullConfiguration d N) :
    definition53TruncatedMoleculeIndicator truncated M z0 ≤ 1 := by
  unfold definition53TruncatedMoleculeIndicator
  split_ifs <;> norm_num

/-- Every certified (5.10) factor takes values in `[0, 1]`. -/
theorem definition57ExactEquation510AmbientFactor_nonneg
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (index : Definition57ExactEquation510FactorIndex M)
    (z0 : Definition51FullConfiguration d N) :
    0 ≤ definition57ExactEquation510AmbientFactor truncated M boundary index z0 := by
  rcases index with cluster | pair | u
  · exact truncatedMoleculeIndicator_nonneg truncated _ z0
  · exact propositionIndicator_nonneg _
  · exact propositionIndicator_nonneg _

theorem definition57ExactEquation510AmbientFactor_le_one
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (index : Definition57ExactEquation510FactorIndex M)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactEquation510AmbientFactor truncated M boundary index z0 ≤ 1 := by
  rcases index with cluster | pair | u
  · exact truncatedMoleculeIndicator_le_one truncated _ z0
  · exact propositionIndicator_le_one _
  · exact propositionIndicator_le_one _

namespace Definition510Equation529SubdomainCarrierExactFactorFamily

variable {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}

/-- A finite product of factors in `[0, 1]` is in `[0, 1]`. -/
theorem multiplier_nonneg
    (family : Definition510Equation529SubdomainCarrierExactFactorFamily d emb)
    (hfactor : ∀ M i z, 0 ≤ family.factor M i z) (M : D)
    (z : Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount) :
    0 ≤ family.multiplier M z := by
  unfold multiplier
  letI := family.indexFintype M
  exact Finset.prod_nonneg fun i _ => hfactor M i z

theorem multiplier_le_one
    (family : Definition510Equation529SubdomainCarrierExactFactorFamily d emb)
    (hfactor : ∀ M i z, 0 ≤ family.factor M i z)
    (hfactor' : ∀ M i z, family.factor M i z ≤ 1) (M : D)
    (z : Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount) :
    family.multiplier M z ≤ 1 := by
  unfold multiplier
  letI := family.indexFintype M
  exact Finset.prod_le_one₀ (fun i _ => hfactor M i z) (fun i _ => hfactor' M i z)

theorem measurable_multiplier
    (family : Definition510Equation529SubdomainCarrierExactFactorFamily d emb)
    (hfactor : ∀ M i, Measurable (family.factor M i)) (M : D) :
    Measurable (family.multiplier M) := by
  unfold multiplier
  letI := family.indexFintype M
  exact Finset.measurable_prod _ fun i _ => hfactor M i

end Definition510Equation529SubdomainCarrierExactFactorFamily

/-- The multipliers of the factorized uniform presentation are bounded; they
are measurable when every certified (5.10) factor and every `AL'(F)` factor
is. -/
theorem definition510Equation529SubdomainFactorizedPresentation_ofUniform_boundedMeasurableMultipliers
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family : Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : D) →
      Definition57AssociatedTransportRealization d ell (emb M).1 epsilon tau)
    (allowedPrime : Definition510Equation529SubdomainCarrierExactFactorFamily d emb)
    (htruncated : ∀ M i,
      Measurable ((definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
        truncated family).factor M i))
    (hallowed : ∀ M i, Measurable (allowedPrime.factor M i))
    (hallowed_nonneg : ∀ M i z, 0 ≤ allowedPrime.factor M i z)
    (hallowed_le_one : ∀ M i z, allowedPrime.factor M i z ≤ 1) :
    (definition510Equation529SubdomainFactorizedPresentation_ofUniform
      truncated family associated allowedPrime).BoundedMeasurableMultipliers where
  truncated_measurable M :=
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
      truncated family).measurable_multiplier htruncated M
  truncated_nonneg M z :=
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
      truncated family).multiplier_nonneg
      (fun _ i _ => definition57ExactEquation510AmbientFactor_nonneg truncated _ _ i _) M z
  truncated_le_one M z :=
    (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
      truncated family).multiplier_le_one
      (fun _ i _ => definition57ExactEquation510AmbientFactor_nonneg truncated _ _ i _)
      (fun _ i _ => definition57ExactEquation510AmbientFactor_le_one truncated _ _ i _) M z
  allowed_measurable M := allowedPrime.measurable_multiplier hallowed M
  allowed_nonneg M z := allowedPrime.multiplier_nonneg hallowed_nonneg M z
  allowed_le_one M z := allowedPrime.multiplier_le_one hallowed_nonneg hallowed_le_one M z

/-- **The (5.29) output of the factorized uniform presentation is integrable**
when the associated transports preserve `L^1`. -/
theorem definition510Equation529SubdomainFactorizedPresentation_ofUniform_integrable
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family : Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : D) →
      Definition57AssociatedTransportRealization d ell (emb M).1 epsilon tau)
    (allowedPrime : Definition510Equation529SubdomainCarrierExactFactorFamily d emb)
    (hmult : (definition510Equation529SubdomainFactorizedPresentation_ofUniform
      truncated family associated allowedPrime).BoundedMeasurableMultipliers)
    (hL1 : ∀ M, (associated M).PreservesL1) (M : D)
    {f : Boltzmann.Configuration d (emb M).1.molecule.data.incidence.lineCount → ℝ}
    (hf : Integrable f) :
    Integrable ((definition510Equation529SubdomainFactorizedPresentation_ofUniform
      truncated family associated allowedPrime).artificialPenroseOperator M f) :=
  Definition510Equation529SubdomainCarrierExactPresentation.integrable_artificialPenroseOperator
    hmult M (fun _ hg =>
      Definition57AssociatedTransportRealization.integrable_transportOperator (hL1 M) hg) hf

/-! ## The (5.42) integrand on the full bounded domain -/

/-- **Joint integrability of the (5.42) integrand** for a full bounded marked
molecule, from integrability of the tensor input `f^A ⊗ E_H`. -/
theorem definition514MarkedEquation542FullIntegrand_integrable_ofFullBounded
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family : Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily
      (definition57FullBoundedEmbedding N ell))
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : Definition57FullBoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1.1 epsilon tau)
    (allowedPrime : Definition510Equation529SubdomainCarrierExactFactorFamily d
      (definition57FullBoundedEmbedding N ell))
    (hmult : (definition510Equation529SubdomainFactorizedPresentation_ofUniform
      truncated family associated allowedPrime).BoundedMeasurableMultipliers)
    (hL1 : ∀ M, (associated M).PreservesL1)
    {parameters : Definition57Parameters} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (hfull : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule marked))
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (hinput : Integrable (definition514MarkedEquation542Input d marked fA EH)) :
    Integrable (definition514MarkedEquation542FullIntegrand
      (definition57FullBoundedPenroseExtend
        (definition510Equation529SubdomainFactorizedPresentation_ofUniform
          truncated family associated allowedPrime).artificialPenroseOperator)
      marked fA EH) := by
  unfold definition514MarkedEquation542FullIntegrand
  rw [definition57FullBoundedPenroseExtend_of_isFullBounded _ hfull]
  exact definition510Equation529SubdomainFactorizedPresentation_ofUniform_integrable
    truncated family associated allowedPrime hmult hL1 _ hinput

/-- Hence the almost-everywhere integrability premise of the marked chain. -/
theorem definition514MarkedEquation542IntegrableAE_ofFullBounded
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family : Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily
      (definition57FullBoundedEmbedding N ell))
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : Definition57FullBoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1.1 epsilon tau)
    (allowedPrime : Definition510Equation529SubdomainCarrierExactFactorFamily d
      (definition57FullBoundedEmbedding N ell))
    (hmult : (definition510Equation529SubdomainFactorizedPresentation_ofUniform
      truncated family associated allowedPrime).BoundedMeasurableMultipliers)
    (hL1 : ∀ M, (associated M).PreservesL1)
    {parameters : Definition57Parameters} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (hfull : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule marked))
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (hinput : Integrable (definition514MarkedEquation542Input d marked fA EH)) :
    Definition514MarkedEquation542IntegrableAE
      (definition57FullBoundedPenroseExtend
        (definition510Equation529SubdomainFactorizedPresentation_ofUniform
          truncated family associated allowedPrime).artificialPenroseOperator)
      marked fA EH :=
  definition514MarkedEquation542IntegrableAE_of_integrable _ marked fA EH
    (definition514MarkedEquation542FullIntegrand_integrable_ofFullBounded truncated family
      associated allowedPrime hmult hL1 marked hfull fA EH hinput)

end

end Boltzmann.HardSphere
