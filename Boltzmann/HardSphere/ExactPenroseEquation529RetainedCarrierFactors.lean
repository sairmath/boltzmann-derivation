module

public import Boltzmann.HardSphere.ExactPenroseEquation510MiddleLocality
public import Boltzmann.HardSphere.ExactPenroseEquation529
public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality
public import Boltzmann.HardSphere.PartialDynamicsLocalizedOperators

/-!
# Retained-carrier factors for equation (5.29)

This file extracts the two finite multiplier families in equation (5.29)
from one supplied `Definition510Equation529RetainedBoundary` and places them
on that retained molecule's exact normalized configuration carrier.

The equation-(5.10) family has its three literal finite carriers: exact
deleted clusters, multiplicity-free joined cluster-edge pairs, and one copy
of the certified overlap-order factor.  Existing locality theorems prove
that every such factor depends only on the retained ambient particle set.
Consequently its normalized value is independent of the zero complementary
configuration used to define a section of the ambient restriction map.

The `AL'(F)` family uses the literal subtype
`Definition510AllowedPrimeIndex`. Its ambient product is already the
multiplier in equation (5.29). The interface below keeps factorwise
retained-coordinate locality explicit. The downstream module
`Definition529AllowedPrimePairSupportLocality` proves that interface for
every supplied retained boundary: equal initial coordinates on the two
cluster supports give equal partial and composed trajectories, and proved
reduction-witness independence compares the selected interaction contexts.
No locality of the context-selection function itself is required. The
explicit interface is retained here for dependency layering and existing
consumers; its inhabitance is no longer an unresolved hypothesis.

Everything here is pointwise in one supplied retained boundary.  No global
family over all one-layer molecules, no cross-molecule index equivalence,
no flow-map conjugacy, and no equation-(5.15) theorem is asserted.  The
equation-(5.10) order factor remains the certified full-reduction refinement
implemented by `Definition57ExactCertifiedOverlapOrderEvent`; this file does
not prove its converse to the paper's literal `1_prec` predicate.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## A finite factor family at one exact molecule carrier -/

/-- A finite family of real factors on the exact normalized configuration
carrier of one one-layer molecule.

Unlike `Definition510Equation529CarrierExactFactorFamily`, this type is a
single-molecule slice.  It can therefore be constructed from one retained
boundary without inventing values for unrelated molecules. -/
structure Definition510Equation529CarrierExactFactorFamilyAt
    (d ell : ℕ) (M : Definition57OneLayerMolecule ell) where
  Index : Type
  indexFintype : Fintype Index
  factor : Index → Definition57Function
    (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)

namespace Definition510Equation529CarrierExactFactorFamilyAt

variable {d ell : ℕ} {M : Definition57OneLayerMolecule ell}

/-- The complete finite multiplier of a factor family at one molecule. -/
def multiplier
    (family : Definition510Equation529CarrierExactFactorFamilyAt d ell M) :
    Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  fun z ↦
    letI := family.indexFintype
    ∏ index : family.Index, family.factor index z

end Definition510Equation529CarrierExactFactorFamilyAt

/-! ## Normalizing an ambient retained-coordinate factor -/

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
  {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- Pull an ambient factor back to the normalized retained carrier by filling
the complementary ambient coordinates with zero.

The direction of `retainedPhaseEquiv.symm` is essential: a normalized
configuration is first converted to the retained physical subset carrier
and only then merged into the one-based ambient configuration. -/
def normalizeAmbientFactor
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (factor : Definition57Function realization.Phase) :
    Definition57Function
      (Boltzmann.Configuration d
        realization.retained.molecule.data.incidence.lineCount) :=
  fun z ↦
    factor (definition51MergeConfiguration
      realization.equation510Boundary.ambient.particleSet
      (realization.retainedPhaseEquiv.symm z) 0)

/-- A retained-coordinate ambient factor evaluated through the normalized
chart recovers its value at every ambient configuration.  Locality makes the
chosen zero complementary configuration irrelevant. -/
theorem normalizeAmbientFactor_chart_restrict
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (factor : Definition57Function realization.Phase)
    (depends : Definition51FunctionDependsOnlyOn
      realization.equation510Boundary.ambient.particleSet factor)
    (z0 : realization.Phase) :
    realization.normalizeAmbientFactor factor
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) =
      factor z0 := by
  simp only [normalizeAmbientFactor, Equiv.symm_apply_apply]
  apply depends
  exact congrArg Prod.fst
    ((definition51SplitConfiguration
      realization.equation510Boundary.ambient.particleSet).apply_symm_apply
        (definition51RestrictConfiguration
          realization.equation510Boundary.ambient.particleSet z0, 0))

/-! ## The three literal certified equation-(5.10) factor carriers -/

/-- The disjoint union of the three finite carriers printed in equation
(5.10): exact clusters, multiplicity-free joined cluster-edge pairs, and one
copy of the certified order factor. -/
abbrev Definition510Equation529RetainedTruncatedFactorIndex
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau) :=
  Sum (Definition57ExactCluster realization.retained.molecule)
    (Sum (Definition57ExactJoinedClusterEdgePair realization.retained) Unit)

/-- One literal ambient factor in the certified equation-(5.10) product. -/
def retainedTruncatedAmbientFactor
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau) :
    realization.Definition510Equation529RetainedTruncatedFactorIndex →
      Definition57Function realization.Phase
  | .inl cluster =>
      definition53TruncatedMoleculeIndicator realization.truncated
        (realization.equation510Boundary.clusters.molecule cluster)
  | .inr (.inl pair) =>
      fun z0 ↦ definition57ExactJoinedPairInteractionIndicator
        realization.truncated realization.retained
          realization.equation510Boundary z0 pair
  | .inr (.inr _) =>
      fun z0 ↦ definition57PropositionIndicator
        (Definition57ExactCertifiedOverlapOrderEvent
          realization.truncated realization.retained
            realization.equation510Boundary.ambient z0)

/-- Every literal certified equation-(5.10) factor depends only on the exact
ambient support of the retained molecule. -/
theorem retainedTruncatedAmbientFactor_dependsOnly
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (index :
      realization.Definition510Equation529RetainedTruncatedFactorIndex) :
    Definition51FunctionDependsOnlyOn
      realization.equation510Boundary.ambient.particleSet
      (realization.retainedTruncatedAmbientFactor index) := by
  cases index with
  | inl cluster =>
      exact definition51FunctionDependsOnlyOn_mono
        (definition57ExactEquation510ClusterParticleSet_subset_ambient
          realization.retained realization.equation510Boundary cluster)
        (definition53TruncatedMoleculeIndicator realization.truncated
          (realization.equation510Boundary.clusters.molecule cluster))
        (definition53TruncatedMoleculeIndicator_dependsOnly_particleSet
          realization.truncated
          (realization.equation510Boundary.clusters.molecule cluster))
  | inr remaining =>
      cases remaining with
      | inl pair =>
          simpa [retainedTruncatedAmbientFactor] using
            definition57ExactJoinedPairInteractionIndicator_dependsOnly_ambient
              realization.truncated realization.retained
                realization.equation510Boundary pair
      | inr _ =>
          simpa [retainedTruncatedAmbientFactor] using
            definition57ExactCertifiedOverlapOrderIndicator_dependsOnly_particleSet
              realization.truncated realization.retained
                realization.equation510Boundary.ambient

/-- The product over the three literal finite carriers is exactly the
existing ambient certified equation-(5.10) indicator. -/
theorem retainedTruncatedAmbientFactor_product_eq_truncatedIndicator
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase) :
    (∏ index :
        realization.Definition510Equation529RetainedTruncatedFactorIndex,
      realization.retainedTruncatedAmbientFactor index z0) =
      realization.truncatedIndicator z0 := by
  change (∏ index :
      realization.Definition510Equation529RetainedTruncatedFactorIndex,
    realization.retainedTruncatedAmbientFactor index z0) =
    definition57ExactTruncatedMoleculeIndicator realization.truncated
      realization.retained realization.equation510Boundary z0
  rw [definition57Equation510AtCertifiedBoundary
    realization.truncated realization.retained
      realization.equation510Boundary z0]
  simp [Definition510Equation529RetainedTruncatedFactorIndex,
    retainedTruncatedAmbientFactor]
  ring

/-- The literal certified equation-(5.10) factor family on the normalized
retained carrier. -/
def retainedTruncatedFactorFamily
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition510Equation529CarrierExactFactorFamilyAt
      d ell realization.retained where
  Index :=
    realization.Definition510Equation529RetainedTruncatedFactorIndex
  indexFintype := inferInstance
  factor index := realization.normalizeAmbientFactor
    (realization.retainedTruncatedAmbientFactor index)

/-- The normalized complete factor multiplier is the pullback of the
existing certified equation-(5.10) indicator. -/
theorem retainedTruncatedFactorFamily_multiplier_eq
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (z : Boltzmann.Configuration d
      realization.retained.molecule.data.incidence.lineCount) :
    realization.retainedTruncatedFactorFamily.multiplier z =
      realization.normalizeAmbientFactor realization.truncatedIndicator z := by
  change (∏ index :
      realization.Definition510Equation529RetainedTruncatedFactorIndex,
    realization.retainedTruncatedAmbientFactor index
      (definition51MergeConfiguration
        realization.equation510Boundary.ambient.particleSet
        (realization.retainedPhaseEquiv.symm z) 0)) = _
  exact realization.retainedTruncatedAmbientFactor_product_eq_truncatedIndicator
    (definition51MergeConfiguration
      realization.equation510Boundary.ambient.particleSet
      (realization.retainedPhaseEquiv.symm z) 0)

/-- Factorwise recovery of every literal certified equation-(5.10) factor at
an arbitrary ambient configuration. -/
theorem retainedTruncatedFactorFamily_factor_chart_restrict
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (index :
      realization.Definition510Equation529RetainedTruncatedFactorIndex)
    (z0 : realization.Phase) :
    realization.retainedTruncatedFactorFamily.factor index
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) =
      realization.retainedTruncatedAmbientFactor index z0 :=
  realization.normalizeAmbientFactor_chart_restrict
    (realization.retainedTruncatedAmbientFactor index)
    (realization.retainedTruncatedAmbientFactor_dependsOnly index) z0

/-- Complete-product recovery of the certified equation-(5.10) indicator at
an arbitrary ambient configuration. -/
theorem retainedTruncatedFactorFamily_multiplier_chart_restrict
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase) :
    realization.retainedTruncatedFactorFamily.multiplier
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) =
      realization.truncatedIndicator z0 := by
  rw [realization.retainedTruncatedFactorFamily_multiplier_eq]
  have truncatedDepends : Definition51FunctionDependsOnlyOn
      realization.equation510Boundary.ambient.particleSet
      realization.truncatedIndicator := by
    intro first second hrestriction
    rw [← realization.retainedTruncatedAmbientFactor_product_eq_truncatedIndicator
      first,
      ← realization.retainedTruncatedAmbientFactor_product_eq_truncatedIndicator
        second]
    exact (definition51FunctionDependsOnlyOn_fintypeProduct
      realization.equation510Boundary.ambient.particleSet
      realization.retainedTruncatedAmbientFactor
      realization.retainedTruncatedAmbientFactor_dependsOnly)
        first second hrestriction
  exact realization.normalizeAmbientFactor_chart_restrict
    realization.truncatedIndicator truncatedDepends z0

/-! ## The literal `AL'(F)` factor family -/

/-- One literal ambient `AL'(F)` noninteraction factor. -/
def retainedAllowedPrimeAmbientFactor
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    Definition57Function realization.Phase :=
  realization.allowedPrimeNoninteractionFactor index

/-- The product of the literal ambient `AL'(F)` factors is exactly the
existing residual noninteraction multiplier. -/
theorem retainedAllowedPrimeAmbientFactor_product_eq
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase) :
    (∏ index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F,
      realization.retainedAllowedPrimeAmbientFactor index z0) =
      realization.allowedPrimeNoninteractionMultiplier z0 := by
  exact
    (realization.allowedPrimeNoninteractionMultiplier_eq_product z0).symm

/-- Factorwise retained-coordinate locality for the `AL'(F)` factor family.

This interface does not assume covariance or equality of the assembled
multiplier. The downstream `Definition529AllowedPrimePairSupportLocality`
module proves it for every supplied retained boundary using exact pair
trajectory locality and reduction-witness independence. -/
def Definition510Equation529AllowedPrimeFactorLocality
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau) : Prop :=
  ∀ index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F,
    Definition51FunctionDependsOnlyOn
      realization.equation510Boundary.ambient.particleSet
      (realization.retainedAllowedPrimeAmbientFactor index)

/-- The literal `AL'(F)` factor family on the normalized retained carrier,
relative only to factorwise retained-coordinate locality. -/
def retainedAllowedPrimeFactorFamily
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (_locality :
      Definition510Equation529AllowedPrimeFactorLocality realization) :
    Definition510Equation529CarrierExactFactorFamilyAt
      d ell realization.retained where
  Index := Definition510AllowedPrimeIndex
    base s_le_N Lambda two_le_Lambda F
  indexFintype := inferInstance
  factor index := realization.normalizeAmbientFactor
    (realization.retainedAllowedPrimeAmbientFactor index)

/-- The normalized `AL'(F)` multiplier is exactly the pullback of the
existing ambient residual multiplier. -/
theorem retainedAllowedPrimeFactorFamily_multiplier_eq
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (locality :
      Definition510Equation529AllowedPrimeFactorLocality realization)
    (z : Boltzmann.Configuration d
      realization.retained.molecule.data.incidence.lineCount) :
    (realization.retainedAllowedPrimeFactorFamily locality).multiplier z =
      realization.normalizeAmbientFactor
        realization.allowedPrimeNoninteractionMultiplier z := by
  change (∏ index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F,
    realization.retainedAllowedPrimeAmbientFactor index
      (definition51MergeConfiguration
        realization.equation510Boundary.ambient.particleSet
        (realization.retainedPhaseEquiv.symm z) 0)) = _
  exact realization.retainedAllowedPrimeAmbientFactor_product_eq
    (definition51MergeConfiguration
      realization.equation510Boundary.ambient.particleSet
      (realization.retainedPhaseEquiv.symm z) 0)

/-- Factorwise recovery of every literal `AL'(F)` factor at an arbitrary
ambient configuration. -/
theorem retainedAllowedPrimeFactorFamily_factor_chart_restrict
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (locality :
      Definition510Equation529AllowedPrimeFactorLocality realization)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (z0 : realization.Phase) :
    (realization.retainedAllowedPrimeFactorFamily locality).factor index
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) =
      realization.retainedAllowedPrimeAmbientFactor index z0 :=
  realization.normalizeAmbientFactor_chart_restrict
    (realization.retainedAllowedPrimeAmbientFactor index)
    (locality index) z0

/-- Complete-product recovery of the literal `AL'(F)` multiplier at an
arbitrary ambient configuration. -/
theorem retainedAllowedPrimeFactorFamily_multiplier_chart_restrict
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (locality :
      Definition510Equation529AllowedPrimeFactorLocality realization)
    (z0 : realization.Phase) :
    (realization.retainedAllowedPrimeFactorFamily locality).multiplier
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) =
      realization.allowedPrimeNoninteractionMultiplier z0 := by
  rw [realization.retainedAllowedPrimeFactorFamily_multiplier_eq]
  have multiplierDepends : Definition51FunctionDependsOnlyOn
      realization.equation510Boundary.ambient.particleSet
      realization.allowedPrimeNoninteractionMultiplier := by
    intro first second hrestriction
    rw [← realization.retainedAllowedPrimeAmbientFactor_product_eq first,
      ← realization.retainedAllowedPrimeAmbientFactor_product_eq second]
    exact (definition51FunctionDependsOnlyOn_fintypeProduct
      realization.equation510Boundary.ambient.particleSet
      realization.retainedAllowedPrimeAmbientFactor locality)
        first second hrestriction
  exact realization.normalizeAmbientFactor_chart_restrict
    realization.allowedPrimeNoninteractionMultiplier multiplierDepends z0

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
