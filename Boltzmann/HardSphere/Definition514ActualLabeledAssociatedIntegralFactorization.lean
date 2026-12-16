module

public import Boltzmann.HardSphere.Definition514ComponentIntegralFactorization
public import Boltzmann.HardSphere.Definition514FixedRootComponentLocality

/-!
# Fixed-root factorization of the actual labeled associated integral

The actual associated-integral transport changes the ambient nonroot integral
to the genuine residual/single product carrier.  The fixed-root
component-locality theorem proves that every component operator there reads
only its own root and nonroot blocks. At this Fubini step, the
component-integral-factorization module therefore separates the real integral
using exactly the individual component `L1` hypotheses; the structural
closure, local summability and well-definedness inputs are inherited from the
preceding flow construction.

This is an exact integral factorization for one fixed compatible family of
actual prescribed component flows and the inherited outside-`Hprev` input.
It is not the arbitrary-input Penrose operator-composition identity (5.59),
and hence is not claimed as equation (5.60) or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
  MeasureTheory Classical
open scoped NNReal BigOperators ENNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ}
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

/-- The local associated transport evaluated on one component's own fixed
root/nonroot assembly. -/
def definition514ComponentAssociatedTransportFixedRootFactor
    (part : Option (Definition514SingleRoot M Hprev))
    (root : MoleculeRootConfiguration d
      (definition514ComponentPart M Hprev part).data)
    (nonroot : MoleculeNonrootConfiguration d
      (definition514ComponentPart M Hprev part).data) : ℝ :=
  associatedTransportOperator
    (definition514ComponentCertifiedPrescribedFlow M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        (fun p => hclosure p base) part)
    (reducesByLabeledAssociatedTopologicalReductionCertificate d
      (definition514ComponentPart M Hprev part).data epsilon layerWidth
        (componentLabels part))
    layerWidth
    (definition514InheritedComponentInputMultiplier M Hprev d part
      (componentLabels part) factor)
    (localSummable part)
    (assembleMoleculeConfiguration (componentLabels part) (root, nonroot))

private abbrev c592Residual :=
  canonicalComponentRestrictionLabeledMolecule M.1
    (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev c592NormalizedSingle
    (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

/-- The actual associated-integral transport's joint component-coordinate
integrand is literally a residual factor times the finite product of the
single-component factors. -/
theorem definition514LabeledAssociatedTransport_componentProduct_eq_separated
    (roots : MoleculeRootConfiguration d (c592Residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeRootConfiguration d
          (c592NormalizedSingle M Hprev root).data))
    (nonroots : MoleculeNonrootConfiguration d (c592Residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d
          (c592NormalizedSingle M Hprev root).data)) :
    let originalRoot :=
      definition514RootConfigurationMeasurableEquiv M Hprev d roots
    let e := definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
      M Hprev d
    (∏ part,
      associatedTransportOperator
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part))
        layerWidth
        (definition514InheritedComponentInputMultiplier M Hprev d part
          (componentLabels part) factor)
        (localSummable part)
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels
          (assembleMoleculeConfiguration ambientLabels
            (originalRoot, e nonroots)) part)) =
      definition514ComponentAssociatedTransportFixedRootFactor M Hprev
        layerWidth context ambientLabels ambientRealization componentLabels
          base localContext hclosure factor localSummable none roots.1 nonroots.1 *
        ∏ root : Definition514SingleRoot M Hprev,
          definition514ComponentAssociatedTransportFixedRootFactor M Hprev
            layerWidth context ambientLabels ambientRealization componentLabels
              base localContext hclosure factor localSummable (some root)
                (roots.2 root) (nonroots.2 root) := by
  dsimp only
  have hconfiguration :=
    definition514ComponentConfigurationFamilyEquiv_assemble_componentCoordinates
      M Hprev ambientLabels componentLabels roots nonroots
  apply Eq.trans (Finset.prod_congr rfl fun part _ =>
    congrArg
      (fun z => associatedTransportOperator
        (definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part))
        layerWidth
        (definition514InheritedComponentInputMultiplier M Hprev d part
          (componentLabels part) factor)
        (localSummable part) z)
      (congrFun hconfiguration part))
  rw [Fintype.prod_option]
  rfl

variable
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)

/-- Exact real fixed-root factorization of the ambient labeled associated
transport into the residual integral and all single-component integrals.
The individual `L1` hypotheses imply ambient integrability. -/
theorem definition514LabeledAssociatedTransport_fixedRoot_integral_factorization
    (roots : MoleculeRootConfiguration d (c592Residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeRootConfiguration d
          (c592NormalizedSingle M Hprev root).data))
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
    (∫ nonroots, ambientOperator
      (assembleMoleculeConfiguration ambientLabels (originalRoot, nonroots))) =
      (∫ residualNonroot,
        definition514ComponentAssociatedTransportFixedRootFactor M Hprev
          layerWidth context ambientLabels ambientRealization componentLabels
            base localContext hclosure factor localSummable none roots.1
              residualNonroot) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∫ singleNonroot,
            definition514ComponentAssociatedTransportFixedRootFactor M Hprev
              layerWidth context ambientLabels ambientRealization componentLabels
                base localContext hclosure factor localSummable (some root)
                  (roots.2 root) singleNonroot := by
  dsimp only
  let residualFactor :=
    definition514ComponentAssociatedTransportFixedRootFactor M Hprev
      layerWidth context ambientLabels ambientRealization componentLabels
        base localContext hclosure factor localSummable none roots.1
  let singleFactor := fun root : Definition514SingleRoot M Hprev =>
    definition514ComponentAssociatedTransportFixedRootFactor M Hprev
      layerWidth context ambientLabels ambientRealization componentLabels
        base localContext hclosure factor localSummable (some root) (roots.2 root)
  have hseparated :=
    definition514_component_integrable_and_integral_factorization M Hprev d
      residualFactor singleFactor hresidual hsingle
  dsimp only at hseparated
  rcases hseparated with ⟨hjoint, _, hjointIntegral, _⟩
  have hchange :=
    definition514LabeledAssociatedTransport_fixedRoot_componentIntegral
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext hclosure hwellDefined factor
          localSummable
          (definition514RootConfigurationMeasurableEquiv M Hprev d roots)
  dsimp only at hchange
  rcases hchange with ⟨hintegrableIff, hintegral⟩
  have hpoint :
      (fun nonroots =>
        ∏ part,
          associatedTransportOperator
            (definition514ComponentCertifiedPrescribedFlow M Hprev context
              ambientLabels ambientRealization componentLabels base localContext
                (fun p => hclosure p base) part)
            (reducesByLabeledAssociatedTopologicalReductionCertificate d
              (definition514ComponentPart M Hprev part).data epsilon layerWidth
                (componentLabels part))
            layerWidth
            (definition514InheritedComponentInputMultiplier M Hprev d part
              (componentLabels part) factor)
            (localSummable part)
            (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
              componentLabels
              (assembleMoleculeConfiguration ambientLabels
                (definition514RootConfigurationMeasurableEquiv M Hprev d roots,
                  definition514ComponentNonrootConfigurationMeasurableEquiv
                    M Hprev d nonroots)) part)) =
        (fun nonroots => residualFactor nonroots.1 *
          ∏ root : Definition514SingleRoot M Hprev,
            singleFactor root (nonroots.2 root)) := by
    funext nonroots
    exact definition514LabeledAssociatedTransport_componentProduct_eq_separated
      M Hprev layerWidth context ambientLabels ambientRealization componentLabels
        base localContext hclosure factor localSummable roots nonroots
  rw [hpoint] at hintegrableIff hintegral
  refine ⟨hintegrableIff.mp hjoint, ?_⟩
  exact hintegral.symm.trans hjointIntegral

end

end Boltzmann.HardSphere
