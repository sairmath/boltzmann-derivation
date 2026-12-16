module

public import Boltzmann.HardSphere.Definition514ActualLabeledAssociatedIntegralFactorization

/-!
# Epsilon-prefactor factorization for the actual associated integral

In Proposition 5.16, equations (5.58)--(5.60) split a molecule into its
non-single residual and its single-root components.  The prefactor in (5.42)
is indexed by the number of nonroot particle lines, so the same split must be
proved for that carrier before it can be combined with the fixed-root actual
associated-integral factorization.

The actual nonroot-line equivalence supplies the cardinality identity below.
It yields an explicit identity of integer exponents and, for the paper's
positive epsilon, the corresponding product identity for integer powers.  The
last theorem combines this arithmetic with the fixed-root actual
associated-integral factorization while retaining its fixed compatible family
of actual prescribed flows and its componentwise `L1` hypotheses.

This remains a fixed-family labeled-associated counterpart of the
factorization used in (5.60).  It neither establishes the arbitrary-input
Penrose operator identity (5.59) nor completes Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
  MeasureTheory Classical
open scoped NNReal BigOperators ENNReal

noncomputable section

private abbrev c593Residual
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :=
  canonicalComponentRestrictionLabeledMolecule M.1
    (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev c593NormalizedSingle
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The ambient nonroot-line count is the residual count plus the sum of the
single-component counts.  This is cardinality extracted from the explicit
nonroot-line equivalence, not a replacement for that carrier equivalence. -/
theorem definition514Residual_add_sum_single_nonrootLineNumber_eq :
    (c593Residual M Hprev).data.layers.nonrootLineNumber +
        ∑ root : Definition514SingleRoot M Hprev,
          (c593NormalizedSingle M Hprev root).data.layers.nonrootLineNumber =
      M.1.data.layers.nonrootLineNumber := by
  calc
    _ = Fintype.card (NonrootLine (c593Residual M Hprev).data.layers) +
        ∑ root : Definition514SingleRoot M Hprev,
          Fintype.card
            (NonrootLine (c593NormalizedSingle M Hprev root).data.layers) := by
      simp only [fintypeCard_nonrootLine]
    _ = Fintype.card
        (NonrootLine (c593Residual M Hprev).data.layers ⊕
          (Σ root : Definition514SingleRoot M Hprev,
            NonrootLine (c593NormalizedSingle M Hprev root).data.layers)) := by
      rw [Fintype.card_sum, Fintype.card_sigma]
    _ = Fintype.card (NonrootLine M.1.data.layers) :=
      Fintype.card_congr
        (definition514NonrootLineEquivResidualAndSingleComponents M Hprev).symm
    _ = M.1.data.layers.nonrootLineNumber :=
      fintypeCard_nonrootLine M.1.data.layers

/-- The Definition-3.23 integer exponent is additive over the actual residual
and single components. -/
theorem definition514AssociatedIntegralEpsilonExponent_eq_residual_add_sum_single
    (d : ℕ) :
    associatedIntegralEpsilonExponent d M.1.data =
      associatedIntegralEpsilonExponent d (c593Residual M Hprev).data +
        ∑ root : Definition514SingleRoot M Hprev,
          associatedIntegralEpsilonExponent d
            (c593NormalizedSingle M Hprev root).data := by
  unfold associatedIntegralEpsilonExponent
  push_cast
  rw [← definition514Residual_add_sum_single_nonrootLineNumber_eq M Hprev]
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

private theorem prod_zpow_eq_zpow_sum_c593
    {ι : Type*} [Fintype ι] (epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (exponent : ι → ℤ) :
    (∏ i, epsilon ^ exponent i) = epsilon ^ (∑ i, exponent i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
        ← zpow_add₀ hepsilon]

/-- For positive epsilon, the ambient associated-integral prefactor is the
product of the genuine residual prefactor and all single-component
prefactors. -/
theorem definition514Residual_mul_prod_single_associatedIntegralEpsilonFactor_eq
    (d : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    associatedIntegralEpsilonFactor d (c593Residual M Hprev).data epsilon *
        ∏ root : Definition514SingleRoot M Hprev,
          associatedIntegralEpsilonFactor d
            (c593NormalizedSingle M Hprev root).data epsilon =
      associatedIntegralEpsilonFactor d M.1.data epsilon := by
  unfold associatedIntegralEpsilonFactor
  rw [prod_zpow_eq_zpow_sum_c593 epsilon hepsilon.ne']
  rw [← zpow_add₀ hepsilon.ne']
  rw [← definition514AssociatedIntegralEpsilonExponent_eq_residual_add_sum_single
    M Hprev d]

variable {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (context : CMoleculePrescriptionContext d M.1.data epsilon layerWidth.1)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth.1)
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (factor : ℕ → PhasePoint d → ℝ)
    (localSummable : Definition514LabeledAssociatedComponentTransportSummable
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure factor)
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)

/-- Exact fixed-root factorization including the Definition-3.23 epsilon
prefactor.  The conclusion retains ambient integrability from the same
componentwise `L1` hypotheses used in the fixed-root actual associated-integral
factorization. -/
theorem definition514LabeledAssociatedTransport_fixedRoot_epsilonIntegral_factorization
    (roots : MoleculeRootConfiguration d (c593Residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeRootConfiguration d
          (c593NormalizedSingle M Hprev root).data))
    (hresidual : Integrable
      (definition514ComponentAssociatedTransportFixedRootFactor M Hprev
        layerWidth context ambientLabels ambientRealization componentLabels
          base localContext hclosure factor localSummable none roots.1))
    (hsingle : ∀ root : Definition514SingleRoot M Hprev,
      Integrable
        (definition514ComponentAssociatedTransportFixedRootFactor M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure factor localSummable (some root)
              (roots.2 root))) :
    let originalRoot :=
      definition514RootConfigurationMeasurableEquiv M Hprev d roots
    let ambientOperator := fun z =>
      associatedTransportOperator
        (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
          epsilon layerWidth ambientLabels)
        layerWidth
        (definition514AmbientInheritedInputTensor M Hprev ambientLabels factor)
        (definition514LabeledAssociatedAmbientTransportSummable M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure hwellDefined factor localSummable) z
    Integrable (fun nonroots => ambientOperator
      (assembleMoleculeConfiguration ambientLabels (originalRoot, nonroots))) ∧
    associatedIntegralEpsilonFactor d M.1.data epsilon *
        (∫ nonroots, ambientOperator
          (assembleMoleculeConfiguration ambientLabels
            (originalRoot, nonroots))) =
      (associatedIntegralEpsilonFactor d (c593Residual M Hprev).data epsilon *
        ∫ residualNonroot,
          definition514ComponentAssociatedTransportFixedRootFactor M Hprev
            layerWidth context ambientLabels ambientRealization componentLabels
              base localContext hclosure factor localSummable none roots.1
                residualNonroot) *
        ∏ root : Definition514SingleRoot M Hprev,
          associatedIntegralEpsilonFactor d
              (c593NormalizedSingle M Hprev root).data epsilon *
            ∫ singleNonroot,
              definition514ComponentAssociatedTransportFixedRootFactor M Hprev
                layerWidth context ambientLabels ambientRealization componentLabels
                  base localContext hclosure factor localSummable (some root)
                    (roots.2 root) singleNonroot := by
  dsimp only
  have hfactorization :=
    definition514LabeledAssociatedTransport_fixedRoot_integral_factorization
      M Hprev layerWidth context ambientLabels ambientRealization componentLabels
        base localContext hclosure factor localSummable hwellDefined roots
          hresidual hsingle
  dsimp only at hfactorization
  rcases hfactorization with ⟨hintegrable, hintegral⟩
  refine ⟨hintegrable, ?_⟩
  rw [hintegral]
  rw [← definition514Residual_mul_prod_single_associatedIntegralEpsilonFactor_eq
    M Hprev d context.epsilon_pos]
  rw [Finset.prod_mul_distrib]
  ring

end

end Boltzmann.HardSphere
