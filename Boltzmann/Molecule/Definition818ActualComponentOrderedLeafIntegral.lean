module

public import Boltzmann.Molecule.Definition818ActualComponentLeafKernel
public import Boltzmann.Molecule.Definition818FiniteOrderedJointIntegral

/-!
# Exact ordered integral over every actual component of a leaf

Formalization of Definition 8.16 and equation (8.7), printed page74.
An enumeration of ALL actual complete components turns the independently
constructed leaf product into iterated integration of the SAME joint Q.
Each component retains its own normalization and inherited fixed tuple.
Sigma-finiteness is proved from the original measurable finite profiles;
it is not a new hypothesis on the factor measures. Empty-edge components
remain in the actual component carrier.

This is within one ordinary-profile leaf. Across tree leaves the existing
dependent free-before-fixed composition must be retained, as in Definition818ActualComponentRefinedCutTree.
No native singular identity, physical Q limit or global closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentOrderedLeafIntegral

open Classical MeasureTheory ProbabilityTheory
open ActualComponentProfileDensity ActualComponentLeafKernel
open FixedProfileFluxKernel FiniteOrderedJointIntegral
open scoped ENNReal

noncomputable section

private theorem sigmaFinite_normalizedProfileMeasure
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    SigmaFinite (ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) •
      fixedProfileFluxKernel presentations epsilon profiles fixed) := by
  letI : SigmaFinite (fixedProfileFluxKernel presentations epsilon profiles fixed) := by
    rw [fixedProfileFluxKernel, Kernel.withDensity_apply _
      (measurable_fixedProfileFluxDensity presentations epsilon profiles measurableProfiles)]
    change SigmaFinite ((definition73RealAssociatedLebesgueVolume d M).withDensity
      (fixedProfileFluxDensity presentations epsilon profiles fixed))
    exact SigmaFinite.withDensity_of_ne_top'
      (fixedProfileFluxDensity_ne_top presentations epsilon profiles finiteProfiles fixed)
  rw [← withDensity_const]
  exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

variable (data : MoleculeData) (wellFormed : data.WellFormed) (d : ℕ)

local notation "Part" => fun component : data.incidence.MoleculeComponent =>
  MoleculeData.incidence (componentRestrictionData data wellFormed (singleton component))

/-- Every exact enumeration of the leaf's actual complete components gives
the printed ordered composition, with the SAME full Q and fixed tuple.
The factor laws are the existing component profile kernels, each with its
own printed epsilon factor, not supplied arbitrary measures. -/
theorem lintegral_componentLeafKernel_eq_ordered
    {n : ℕ} (order : data.incidence.MoleculeComponent ≃ Fin n)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    (∫⁻ input, Q input ∂componentLeafKernel data wellFormed d presentations positive
      profiles measurableProfiles finiteProfiles fixed) =
      orderedLIntegral order
        (fun component =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part component) epsilon) •
            fixedProfileFluxKernel
              (componentPresentations data wellFormed presentations component) epsilon
              (componentProfiles data wellFormed profiles component)
              (fixedRestriction data wellFormed d fixed component))
        (fun inputs => Q ((ActualComponentProductCoordinates.associatedMeasurableEquiv
          data wellFormed d).symm inputs)) := by
  let measures := fun component : data.incidence.MoleculeComponent =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part component) epsilon) •
      fixedProfileFluxKernel
        (componentPresentations data wellFormed presentations component) epsilon
        (componentProfiles data wellFormed profiles component)
        (fixedRestriction data wellFormed d fixed component)
  letI : ∀ component, SigmaFinite (measures component) := fun component =>
    sigmaFinite_normalizedProfileMeasure
      (componentPresentations data wellFormed presentations component) epsilon
      (componentProfiles data wellFormed profiles component)
      (fun atom => measurableProfiles _)
      (fun atom point => finiteProfiles _ point)
      (fixedRestriction data wellFormed d fixed component)
  rw [lintegral_componentLeafKernel]
  exact lintegral_pi_eq_ordered order measures _
    (measurableQ.comp (ActualComponentProductCoordinates.associatedMeasurableEquiv
      data wellFormed d).symm.measurable)

end

end Boltzmann.Molecule.ActualComponentOrderedLeafIntegral
