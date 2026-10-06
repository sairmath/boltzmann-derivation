module

public import Boltzmann.HardSphere.ExactAssociatedTransportAutomaticSummability
public import Boltzmann.HardSphere.ExactAssociatedTransportAECongruence

/-!
# Automatic AE congruence for the exact supported associated operators

Locked source: arXiv:2408.07818v3, Definition 3.22, equations (3.8)/(3.10),
Remark 3.24 and Appendix A, printed pages 32--33 and 187.
Actual atom-count bounded collision words now give finite supported
fibers. Hence the existing bare/labeled associated operators accept
EVERY real density without a supplied summability proof.

The actual supported null-image theorem supplies ONE output AE set
before all densities. Both unsigned and signed operators use the original
molecule indicator, duration, actual selected flow and overlap-atom sign.
The summability arguments below are theorems, not new fields or premises.

This is not AE congruence of the different raw PAPER transport, nor a
measurability, integrability or L1-preservation theorem. It does not remove
the molecule indicator or assert that every selected trajectory reduces
to this fixed molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

/-- For the existing actual bare reduction predicate, AE-equivalent
multipliers give both associated-operator equalities simultaneously for
all real densities. Every required supported-series proof is derived. -/
theorem exactAssociatedTransportOperators_mul_ae_eq_forall
    {d : ℕ} {data : MoleculeData} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth)
    (first second : Configuration d data.incidence.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    let reducesToM := reducesByAssociatedTopologicalReductionCertificate d data epsilon tau
    let summable : ∀ f, AssociatedTransportSummable flow reducesToM tau f :=
      associatedTransportSummable_of_associatedReductionCertificate flow tau
    ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      ∀ density : Configuration d data.incidence.lineCount → ℝ,
        absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) (summable _) output =
          absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) (summable _) output ∧
        associatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) (summable _) output =
          associatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) (summable _) output := by
  filter_upwards
    [associatedTransportOperators_mul_ae_eq_forall_of_associatedReductionCertificate
      hd he flow tau first second equal] with output congruent
  intro density
  exact congruent density
    (associatedTransportSummable_of_associatedReductionCertificate flow tau
      (fun input => first input * density input))
    (associatedTransportSummable_of_associatedReductionCertificate flow tau
      (fun input => second input * density input))

/-- The SAME automatic conclusion for the original label-compatible
reduction predicate. Its stored labels and reduction are retained; no
bare-to-labeled equivalence is assumed. -/
theorem labeledExactAssociatedTransportOperators_mul_ae_eq_forall
    {d : ℕ} {data : MoleculeData} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling data.incidence)
    (first second : Configuration d data.incidence.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    let reducesToM :=
      reducesByLabeledAssociatedTopologicalReductionCertificate d data epsilon tau labels
    let summable : ∀ f, AssociatedTransportSummable flow reducesToM tau f :=
      associatedTransportSummable_of_labeledAssociatedReductionCertificate flow tau labels
    ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      ∀ density : Configuration d data.incidence.lineCount → ℝ,
        absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) (summable _) output =
          absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) (summable _) output ∧
        associatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) (summable _) output =
          associatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) (summable _) output := by
  filter_upwards
    [associatedTransportOperators_mul_ae_eq_forall_of_labeledAssociatedReductionCertificate
      hd he flow tau labels first second equal] with output congruent
  intro density
  exact congruent density
    (associatedTransportSummable_of_labeledAssociatedReductionCertificate flow tau labels
      (fun input => first input * density input))
    (associatedTransportSummable_of_labeledAssociatedReductionCertificate flow tau labels
      (fun input => second input * density input))

end

end Boltzmann.Molecule
