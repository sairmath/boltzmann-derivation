module

public import Boltzmann.HardSphere.ExtendedDynamicsAESemigroupData
public import Boltzmann.HardSphere.ContactBoundaryNull
public import Boltzmann.HardSphere.TruncatedDomainAEOfProposition45

/-!
# Proposition 4.5 from the Appendix-A inputs

Locked source: arXiv:2408.07818v3, Proposition 4.5, printed page 35, and its
proof in Appendix A, printed pages 186-188; Remark 3.16, printed page 30.

Appendix A proves Proposition 4.5 from two classical facts about the
hard-sphere flow.  The first, attributed to Alexander, is that outside a null
set the E- and T-dynamics are well defined with finitely many collisions on
every bounded horizon.  The second, used for equation (4.4), is the Liouville
decomposition of page 187: "By listing all the collisions and time ordering
them, we can divide `R^{2dN}` into a countable union of disjoint open sets
`(O_α)`, where on each `O_α` the E-dynamics contain only a fixed set of
collisions between fixed particles with a fixed time ordering.  The mapping
`H^E_N(t)`, when restricted to `O_α`, is injective and volume preserving."

This file packages those two facts, for the E- and the T-dynamics, as the
inputs `AppendixAExtendedInput` and `AppendixATruncatedInput`, and derives
from them every part of Proposition 4.5 that the Section-4 chain consumes:
the almost-everywhere well-definedness (1), the agreement with the
O-dynamics (2), both semigroup laws of (4.3), and the `L^1` preservation
(4.4).  It then assembles the Definition-4.8 sector dynamics, so the whole
Definition 4.6 to (4.18) chain, and with it equation (3.14), is inhabited
from the Appendix-A inputs alone.

The forward invariance of the good set is a field of the E-input: on
Appendix A's exceptional set, which is defined by the collision behaviour of
the trajectory through a point, it is part of the construction of that set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-! ## The E-side certificates of Appendix A -/

/-- Alexander's data for the E-dynamics: certified trajectories with unique
trajectories and finitely many collisions off a null set, whose complement is
forward invariant. -/
structure AppendixAExtendedCertificates (d N : ℕ) (epsilon : ℝ) where
  /-- Appendix A's exceptional set. -/
  exceptional : Set (Boltzmann.Configuration d N)
  /-- It is null. -/
  exceptional_null : volume exceptional = 0
  /-- A certified E-trajectory off it. -/
  certificate : ∀ z0 : Boltzmann.Configuration d N, z0 ∉ exceptional →
    ExtendedDynamicsCertificate epsilon z0
  /-- Remark 3.16's uniqueness off it. -/
  wellDefined : ∀ z0 : Boltzmann.Configuration d N, z0 ∉ exceptional →
    ExtendedDynamicsWellDefinedAt epsilon z0
  /-- Finitely many collisions on every bounded horizon. -/
  finiteCollisions : ∀ (z0 : Boltzmann.Configuration d N) (h : z0 ∉ exceptional)
      (horizon : ℝ≥0),
    (collisionTimesUpTo epsilon (certificate z0 h).trajectory horizon).Finite
  /-- The good set is forward invariant. -/
  invariant : ∀ (z0 : Boltzmann.Configuration d N) (h : z0 ∉ exceptional) (s : ℝ≥0),
    (certificate z0 h).trajectory s ∉ exceptional

namespace AppendixAExtendedCertificates

variable {d N : ℕ} {epsilon : ℝ} (c : AppendixAExtendedCertificates d N epsilon)

/-- The almost-everywhere E-realization selected by the input. -/
def realization : ExtendedDynamicsAERealization d N epsilon where
  exceptional := c.exceptional
  exceptional_null := c.exceptional_null
  certificate := c.certificate

@[simp]
theorem realization_exceptional : c.realization.exceptional = c.exceptional := rfl

theorem flowMap_eq {z0 : Boltzmann.Configuration d N} (h : z0 ∉ c.exceptional) (t : ℝ≥0) :
    c.realization.flowMap t z0 = (c.certificate z0 h).trajectory t :=
  c.realization.flowMap_of_notMem t h

/-- **Forward invariance** of the good set, as a clause of the semigroup data. -/
theorem goodSetInvariant : c.realization.GoodSetInvariant := by
  intro z0 h s
  rw [c.flowMap_eq h s]
  exact c.invariant z0 h s

/-- **Uniqueness** on the good set, from Remark 3.16. -/
theorem uniqueOnGoodSet : c.realization.UniqueOnGoodSet := by
  intro z0 h other
  obtain ⟨selected, hselected⟩ := c.wellDefined z0 h
  exact (hselected other).trans (hselected (c.certificate z0 h)).symm

/-- **The semigroup data of Proposition 4.5(3).** -/
theorem semigroupData : c.realization.SemigroupData :=
  ExtendedDynamicsAERealization.semigroupData_of_invariant_of_unique _
    c.goodSetInvariant c.uniqueOnGoodSet

/-- Proposition 4.5(5)'s finite collision histories on the selected
certificates. -/
theorem finiteCollisionHistories : c.realization.FiniteCollisionHistories :=
  c.finiteCollisions

include c in
/-- Proposition 4.5(1) for the E-dynamics. -/
theorem wellDefinedAE : ExtendedDynamicsWellDefinedAE d N epsilon := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp c.exceptional_null] with z0 h
  exact c.wellDefined z0 h

end AppendixAExtendedCertificates

/-- The E-side Appendix-A input: Alexander's certificates together with the
Liouville decomposition of page 187 at every time. -/
structure AppendixAExtendedInput (d N : ℕ) (epsilon : ℝ) where
  /-- Alexander's certificates. -/
  certificates : AppendixAExtendedCertificates d N epsilon
  /-- Page 187's decomposition into pieces on which the flow is an injective
  volume-preserving map. -/
  liouville : ∀ t : ℝ≥0, certificates.realization.PiecewiseMeasurePreservingFlow t

namespace AppendixAExtendedInput

variable {d N : ℕ} {epsilon : ℝ} (input : AppendixAExtendedInput d N epsilon)

/-- **Equation (4.4) for the E-transport.** -/
theorem preservesL1 : input.certificates.realization.PreservesL1Integral :=
  ModifiedDynamicsAERealization.preservesL1Integral_of_piecewise _ input.liouville

/-- Every fiber of the E-flow map is finite. -/
theorem finiteFibers : input.certificates.realization.FiniteFibers :=
  ModifiedDynamicsAERealization.finiteFibers_of_piecewise _ input.liouville

/-- **Equation (4.3), the E-flow law.** -/
theorem flowMap_add (t s : ℝ≥0) (z0 : Boltzmann.Configuration d N) :
    input.certificates.realization.flowMap (t + s) z0 =
      input.certificates.realization.flowMap t
        (input.certificates.realization.flowMap s z0) :=
  input.certificates.semigroupData.flowMap_add t s z0

/-- **Equation (4.3), the E-transport law.** -/
theorem flowOperator_add (t s : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ)
    (z : Boltzmann.Configuration d N) :
    input.certificates.realization.flowOperator (t + s) f
        (ModifiedDynamicsAERealization.fiberSummable_of_finiteFibers
          input.finiteFibers (t + s) f) z =
      input.certificates.realization.flowOperator t
        (input.certificates.realization.flowOperator s f
          (ModifiedDynamicsAERealization.fiberSummable_of_finiteFibers
            input.finiteFibers s f))
        (ModifiedDynamicsAERealization.fiberSummable_of_finiteFibers
          input.finiteFibers t _) z :=
  input.certificates.semigroupData.flowOperator_add input.finiteFibers t s f z

/-- **Proposition 4.5(2) on the paper's `D_N`**, almost everywhere. -/
theorem ae_flowMap_eq_original {bound : ℝ}
    (original : OriginalHardSphereFlowCertificate d N epsilon bound)
    (hepsilon : epsilon ≠ 0) :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
      ∀ (h : z0 ∈ originalRegularSet d N epsilon original.exceptional) (t : ℝ≥0),
        input.certificates.realization.flowMap t z0 = original.trajectory ⟨z0, h⟩ t :=
  input.certificates.realization.ae_flowMap_eq_original original hepsilon
    input.certificates.finiteCollisionHistories

end AppendixAExtendedInput

/-! ## The T-side certificates of Appendix A -/

/-- Alexander's data for the `(Lambda, Gamma)`-truncated dynamics.  No
invariance is required: Proposition 4.5(3) explicitly excludes the T-flow. -/
structure AppendixATruncatedCertificates {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {Lambda Gamma : ℕ} (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext d N epsilon tau Lambda Gamma) where
  exceptional : Set (Boltzmann.Configuration d N)
  exceptional_null : volume exceptional = 0
  certificate : ∀ z0 : Boltzmann.Configuration d N, z0 ∉ exceptional →
    Definition43TruncatedDynamicsCertificate reading context z0
  wellDefined : ∀ z0 : Boltzmann.Configuration d N, z0 ∉ exceptional →
    Definition43TruncatedDynamicsWellDefinedAt reading context z0

namespace AppendixATruncatedCertificates

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
  (c : AppendixATruncatedCertificates reading context)

/-- The almost-everywhere T-realization selected by the input. -/
def realization : Definition43TruncatedDynamicsAERealization reading context where
  exceptional := c.exceptional
  exceptional_null := c.exceptional_null
  certificate := c.certificate

include c in
/-- Proposition 4.5(1) for the T-dynamics. -/
theorem wellDefinedAE : Definition43TruncatedDynamicsWellDefinedAE reading context := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp c.exceptional_null] with z0 h
  exact c.wellDefined z0 h

end AppendixATruncatedCertificates

/-- The T-side Appendix-A input. -/
structure AppendixATruncatedInput {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {Lambda Gamma : ℕ} (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext d N epsilon tau Lambda Gamma) where
  certificates : AppendixATruncatedCertificates reading context
  liouville : ∀ t : ℝ≥0, certificates.realization.PiecewiseMeasurePreservingFlow t

namespace AppendixATruncatedInput

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
  (input : AppendixATruncatedInput reading context)

/-- **Equation (4.4) for the T-transport.** -/
theorem preservesL1 : input.certificates.realization.PreservesL1Integral :=
  ModifiedDynamicsAERealization.preservesL1Integral_of_piecewise _ input.liouville

end AppendixATruncatedInput

/-! ## Proposition 4.5(1) and the Definition-4.8 sector dynamics -/

variable {d N : ℕ} {parameters : Definition48Parameters}

/-- Proposition 4.5(1) from the two Appendix-A inputs. -/
theorem proposition45Part1Claim_ofAppendixA {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (extendedCertificates : AppendixAExtendedCertificates d N epsilon)
    (truncatedCertificates : AppendixATruncatedCertificates
      Definition43ClusterSizeReading.particleLineCount context) :
    Proposition45Part1Claim Definition43ClusterSizeReading.particleLineCount context :=
  ⟨extendedCertificates.wellDefinedAE, truncatedCertificates.wellDefinedAE⟩

/-- **The Definition-4.8 sector dynamics from the Appendix-A inputs.**  With
it the whole Definition 4.6 to (4.18) chain, and equation (3.14), is
inhabited. -/
def Definition48SectorAEDynamics.ofAppendixA
    (extendedInput : AppendixAExtendedInput d N parameters.epsilon)
    (truncation : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      SemanticallyCertifiedDefinition43TruncationContext d N parameters.epsilon
        parameters.tau (parameters.Lambda ell) parameters.Gamma)
    (truncatedInput : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      AppendixATruncatedInput Definition43ClusterSizeReading.particleLineCount
        (truncation ell).toDefinition43TruncationContext) :
    Definition48SectorAEDynamics d N parameters where
  extended := extendedInput.certificates.realization
  truncation := truncation
  truncated := fun ell => (truncatedInput ell).certificates.realization
  extended_preserves_integral := extendedInput.preservesL1
  truncated_preserves_integral := fun ell => (truncatedInput ell).preservesL1

@[simp]
theorem Definition48SectorAEDynamics.ofAppendixA_extended
    (extendedInput : AppendixAExtendedInput d N parameters.epsilon)
    (truncation : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      SemanticallyCertifiedDefinition43TruncationContext d N parameters.epsilon
        parameters.tau (parameters.Lambda ell) parameters.Gamma)
    (truncatedInput : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      AppendixATruncatedInput Definition43ClusterSizeReading.particleLineCount
        (truncation ell).toDefinition43TruncationContext) :
    (Definition48SectorAEDynamics.ofAppendixA extendedInput truncation truncatedInput).extended =
      extendedInput.certificates.realization :=
  rfl

end

end Boltzmann.HardSphere
