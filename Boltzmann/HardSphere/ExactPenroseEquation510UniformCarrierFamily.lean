module

public import Boltzmann.HardSphere.ExactPenroseEquation529RetainedCarrierFactors

/-!
# Uniform certified equation-(5.10) factor families over all one-layer molecules

This file lifts the single-molecule certified equation-(5.10) factor slice
of `ExactPenroseEquation529RetainedCarrierFactors` to a legacy factor family
over every one-layer molecule, the shape consumed by
`Definition510Equation529CarrierExactFactorFamily` and hence by the
factorized equation-(5.15) machinery.

The domain below predates the fixed-`N` correction.  A
`Definition57OneLayerMolecule` may have arbitrary injective natural-number
labels, so a family over every such molecule cannot supply an ambient
realization inside one fixed `[N]` as soon as the domain contains a molecule
with a line.  `ExactPenroseEquation510BoundedDomain` proves this emptiness
and introduces the paper-correct subtype with `p(M) subset [N]`.  The
declarations in this file remain useful algebraic scaffolding, but they are
not paper-facing fixed-`N` endpoints until reindexed over that bounded
subtype.

The only input beyond the shared ambient truncated-dynamics realization is
one certified equation-(5.10) carrier boundary per molecule.  That
per-molecule boundary family is the explicit open construction: it demands
a cluster reconstruction, an ambient realization, and joined-pair carrier
data for every one-layer molecule, and no inhabitant is asserted here.

The bare family also carries no cross-molecule coherence.  In particular
this file proves no factorwise naturality: transporting the cluster,
joined-pair, and order carriers along an order-preserving non-root
relabeling and proving covariance of the certified factors is a separate
obligation, and no equation-(5.15) statement is derived from this file
alone.

Everything proved here is molecule-pointwise: the three literal finite
equation-(5.10) carriers, ambient locality of every factor, the product
identity with the certified truncated indicator, and exact recovery of the
ambient values through each molecule's normalized carrier chart.  At a
retained equation-(5.29) boundary the slice of the uniform family is
definitionally the existing retained factor family.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-! ## The uniform carrier boundary -/

/-- Legacy fixed-`N` family assigning one certified equation-(5.10) carrier
boundary to every one-layer molecule, including arbitrarily labeled ones.

On every nontrivial one-layer domain this type is empty; see
`definition57ExactEquation510UniformCarrierBoundaryFamily_isEmpty_of_line`.
The paper-correct replacement is
`Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily`.  Nothing
in this legacy type relates the boundaries chosen at different molecules. -/
def Definition57ExactEquation510UniformCarrierBoundaryFamily
    (N ell : ℕ) : Type :=
  ∀ M : Definition57OneLayerMolecule ell,
    Definition57ExactEquation510CarrierBoundary N ell M

/-! ## The normalized carrier chart of one boundary -/

/-- The exact coordinate equivalence from the boundary's retained ambient
subset carrier to the molecule's normalized configuration carrier.  This is
the same chart used by the retained equation-(5.29) boundary, stated for an
arbitrary certified equation-(5.10) carrier boundary. -/
def definition57ExactEquation510CarrierChart
    {M : Definition57OneLayerMolecule ell}
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Definition51PartialConfiguration d boundary.ambient.particleSet ≃
      Boltzmann.Configuration d M.molecule.data.incidence.lineCount :=
  finiteLabelConfigurationEquiv
    (boundary.ambient.lineLabelEquiv.symm.trans Identity.equivFin)

/-- Pull an ambient factor back to the molecule's normalized carrier by
filling the complementary ambient coordinates with zero, exactly as the
retained equation-(5.29) normalization does. -/
def definition57ExactEquation510NormalizeAmbientFactor
    {M : Definition57OneLayerMolecule ell}
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (factor : Definition57Function (Definition51FullConfiguration d N)) :
    Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  fun z ↦
    factor (definition51MergeConfiguration boundary.ambient.particleSet
      ((definition57ExactEquation510CarrierChart (d := d) boundary).symm z) 0)

/-- An ambient factor evaluated through the normalized chart recovers its
value at every ambient configuration; locality makes the chosen zero
complementary configuration irrelevant. -/
theorem definition57ExactEquation510NormalizeAmbientFactor_chart_restrict
    {M : Definition57OneLayerMolecule ell}
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (factor : Definition57Function (Definition51FullConfiguration d N))
    (depends : Definition51FunctionDependsOnlyOn
      boundary.ambient.particleSet factor)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactEquation510NormalizeAmbientFactor boundary factor
        (definition57ExactEquation510CarrierChart boundary
          (definition51RestrictConfiguration
            boundary.ambient.particleSet z0)) =
      factor z0 := by
  simp only [definition57ExactEquation510NormalizeAmbientFactor,
    Equiv.symm_apply_apply]
  apply depends
  exact congrArg Prod.fst
    ((definition51SplitConfiguration
      boundary.ambient.particleSet).apply_symm_apply
        (definition51RestrictConfiguration
          boundary.ambient.particleSet z0, 0))

/-! ## The three literal certified equation-(5.10) factor carriers -/

/-- The disjoint union of the three finite carriers printed in equation
(5.10) at one molecule: exact clusters, multiplicity-free joined
cluster-edge pairs, and one copy of the certified order factor. -/
abbrev Definition57ExactEquation510FactorIndex
    (M : Definition57OneLayerMolecule ell) :=
  Sum (Definition57ExactCluster M.molecule)
    (Sum (Definition57ExactJoinedClusterEdgePair M) Unit)

/-- One literal ambient factor in the certified equation-(5.10) product at
one molecule. -/
def definition57ExactEquation510AmbientFactor
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Definition57ExactEquation510FactorIndex M →
      Definition57Function (Definition51FullConfiguration d N)
  | .inl cluster =>
      definition53TruncatedMoleculeIndicator truncated
        (boundary.clusters.molecule cluster)
  | .inr (.inl pair) =>
      fun z0 ↦ definition57ExactJoinedPairInteractionIndicator
        truncated M boundary z0 pair
  | .inr (.inr _) =>
      fun z0 ↦ definition57PropositionIndicator
        (Definition57ExactCertifiedOverlapOrderEvent
          truncated M boundary.ambient z0)

/-- Every literal certified equation-(5.10) factor depends only on the
ambient support of its molecule. -/
theorem definition57ExactEquation510AmbientFactor_dependsOnly
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (index : Definition57ExactEquation510FactorIndex M) :
    Definition51FunctionDependsOnlyOn boundary.ambient.particleSet
      (definition57ExactEquation510AmbientFactor
        truncated M boundary index) := by
  cases index with
  | inl cluster =>
      exact definition51FunctionDependsOnlyOn_mono
        (definition57ExactEquation510ClusterParticleSet_subset_ambient
          M boundary cluster)
        (definition53TruncatedMoleculeIndicator truncated
          (boundary.clusters.molecule cluster))
        (definition53TruncatedMoleculeIndicator_dependsOnly_particleSet
          truncated (boundary.clusters.molecule cluster))
  | inr remaining =>
      cases remaining with
      | inl pair =>
          simpa [definition57ExactEquation510AmbientFactor] using
            definition57ExactJoinedPairInteractionIndicator_dependsOnly_ambient
              truncated M boundary pair
      | inr _ =>
          simpa [definition57ExactEquation510AmbientFactor] using
            definition57ExactCertifiedOverlapOrderIndicator_dependsOnly_particleSet
              truncated M boundary.ambient

/-- The product over the three literal finite carriers is exactly the
certified equation-(5.10) indicator of the molecule. -/
theorem definition57ExactEquation510AmbientFactor_product_eq_truncatedIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    (∏ index : Definition57ExactEquation510FactorIndex M,
      definition57ExactEquation510AmbientFactor
        truncated M boundary index z0) =
      definition57ExactTruncatedMoleculeIndicator truncated M boundary z0 := by
  rw [definition57Equation510AtCertifiedBoundary truncated M boundary z0]
  simp [Definition57ExactEquation510FactorIndex,
    definition57ExactEquation510AmbientFactor]
  ring

/-! ## The uniform factor family -/

/-- The uniform certified equation-(5.10) factor family: at every one-layer
molecule, the three literal finite factor carriers with each factor pulled
back to that molecule's normalized carrier through its boundary chart.

Only the per-molecule carrier boundary family is consumed.  No
cross-molecule coherence, no factorwise naturality, and no equation-(5.15)
statement is asserted. -/
def definition57ExactEquation510UniformTruncatedFactorFamily
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell) :
    Definition510Equation529CarrierExactFactorFamily d ell where
  Index M := Definition57ExactEquation510FactorIndex M
  indexFintype _ := inferInstance
  factor M index :=
    definition57ExactEquation510NormalizeAmbientFactor (family M)
      (definition57ExactEquation510AmbientFactor
        truncated M (family M) index)

/-- The uniform family's complete multiplier at one molecule is the pullback
of that molecule's certified equation-(5.10) indicator through its
normalized carrier chart. -/
theorem definition57ExactEquation510UniformTruncatedFactorFamily_multiplier_eq
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    (M : Definition57OneLayerMolecule ell)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).multiplier M z =
      definition57ExactTruncatedMoleculeIndicator truncated M (family M)
        (definition51MergeConfiguration (family M).ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            (family M)).symm z) 0) := by
  show (∏ index : Definition57ExactEquation510FactorIndex M,
      definition57ExactEquation510AmbientFactor truncated M (family M) index
        (definition51MergeConfiguration (family M).ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            (family M)).symm z) 0)) = _
  exact definition57ExactEquation510AmbientFactor_product_eq_truncatedIndicator
    truncated M (family M)
    (definition51MergeConfiguration (family M).ambient.particleSet
      ((definition57ExactEquation510CarrierChart (d := d)
        (family M)).symm z) 0)

/-- Each uniform-family factor evaluated through the boundary chart recovers
the corresponding ambient factor at every ambient configuration. -/
theorem definition57ExactEquation510UniformTruncatedFactorFamily_factor_chart_restrict
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    (M : Definition57OneLayerMolecule ell)
    (index : Definition57ExactEquation510FactorIndex M)
    (z0 : Definition51FullConfiguration d N) :
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).factor M index
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
      definition57ExactEquation510AmbientFactor
        truncated M (family M) index z0 :=
  definition57ExactEquation510NormalizeAmbientFactor_chart_restrict
    (family M)
    (definition57ExactEquation510AmbientFactor truncated M (family M) index)
    (definition57ExactEquation510AmbientFactor_dependsOnly
      truncated M (family M) index)
    z0

/-- The uniform family's multiplier evaluated through the boundary chart is
the certified equation-(5.10) indicator at every ambient configuration. -/
theorem definition57ExactEquation510UniformTruncatedFactorFamily_multiplier_chart_restrict
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    (M : Definition57OneLayerMolecule ell)
    (z0 : Definition51FullConfiguration d N) :
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).multiplier M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
      definition57ExactTruncatedMoleculeIndicator
        truncated M (family M) z0 := by
  classical
  calc
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).multiplier M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
        ∏ index : Definition57ExactEquation510FactorIndex M,
          definition57ExactEquation510AmbientFactor
            truncated M (family M) index z0 := by
      unfold Definition510Equation529CarrierExactFactorFamily.multiplier
      exact Finset.prod_congr rfl fun index _ ↦
        definition57ExactEquation510UniformTruncatedFactorFamily_factor_chart_restrict
          truncated family M index z0
    _ = definition57ExactTruncatedMoleculeIndicator
        truncated M (family M) z0 :=
      definition57ExactEquation510AmbientFactor_product_eq_truncatedIndicator
        truncated M (family M) z0

/-! ## Agreement with the retained equation-(5.29) slice -/

section RetainedAgreement

variable {s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N} {two_le_Lambda : 2 ≤ Lambda}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {epsilonR : ℝ} {tauR : PositiveLayerWidth}

/-- At a retained equation-(5.29) boundary, the generalized ambient factor
is definitionally the retained ambient factor. -/
theorem definition57ExactEquation510AmbientFactor_eq_retained
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilonR tauR)
    (index : realization.Definition510Equation529RetainedTruncatedFactorIndex) :
    definition57ExactEquation510AmbientFactor realization.truncated
        realization.retained realization.equation510Boundary index =
      realization.retainedTruncatedAmbientFactor index := by
  cases index with
  | inl cluster => rfl
  | inr remaining => cases remaining with
    | inl pair => rfl
    | inr _ => rfl

/-- At a retained equation-(5.29) boundary, the generalized normalization is
definitionally the retained normalization. -/
theorem definition57ExactEquation510NormalizeAmbientFactor_eq_retained
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilonR tauR)
    (factor : Definition57Function realization.Phase) :
    definition57ExactEquation510NormalizeAmbientFactor
        realization.equation510Boundary factor =
      realization.normalizeAmbientFactor factor :=
  rfl

end RetainedAgreement

end

end Boltzmann.HardSphere
