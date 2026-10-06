module

public import Boltzmann.HardSphere.ActualReductionSupportedFlowNullImage

/-!
# AE congruence of the exact certificate-supported associated transports

Locked source: arXiv:2408.07818v3, Definitions 3.15 and 3.22,
equations (3.8) and (3.10), Remark 3.24 and Appendix A. The existing
unsigned and signed associated operators sum over the SAME actual
modified-flow fibers at the unchanged associated duration, after
multiplication by the exact existing molecule-reduction indicator.

For the actual bare or label-compatible associated-reduction predicate,
the flow image of the input disagreement set ON that support is null.
Outside this one output null set, each genuine preimage either has equal
multiplier values or has zero molecule indicator. Fiberwise congruence
therefore applies simultaneously to EVERY density and both individual
supported-series summability proofs. No uncountable intersection over
densities, integrability, universal raw summability, or L1 integral law
is assumed. The literal overlap-atom sign remains unchanged.

The predicate-soundness helper is private. Both public statements fix an
existing actual certificate predicate, and its implication to an actual
associated reduction is derived, not exposed as an extra hypothesis.
The labeled statement only forgets the stored label agreement; it does
not identify bare and labeled support. These results do not apply to an
arbitrary `TopologicallyReducesToM`, remove the molecule indicator, or
assert AE congruence of the distinct raw PAPER Penrose operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem associatedTransportOperators_mul_ae_eq_forall_of_actual_soundness
    {d : ℕ} {data : MoleculeData} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth) (reducesToM : TopologicallyReducesToM d data)
    (sound : ∀ input, reducesToM (flow.trajectory input) →
      Nonempty (AssociatedTopologicalReduction data epsilon (flow.trajectory input) tau.1))
    (first second : Configuration d data.incidence.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      ∀ (density : Configuration d data.incidence.lineCount → ℝ)
        (firstSummable : AssociatedTransportSummable flow reducesToM tau
          (fun input => first input * density input))
        (secondSummable : AssociatedTransportSummable flow reducesToM tau
          (fun input => second input * density input)),
        absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) firstSummable output =
          absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) secondSummable output ∧
        associatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) firstSummable output =
          associatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) secondSummable output := by
  have badNull : volume {input | first input ≠ second input} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [equal] with input agrees
    exact fun different => different agrees
  have imageNull :=
    modifiedFlowMap_image_inter_actualAssociatedReductionSupport_volume_eq_zero
      (data := data) hd he flow.dynamics.realization tau.1
      (associatedTransportTime data tau.1) (show
        associatedTransportTime data tau.1 ∈ associatedReductionTimeWindow data tau.1
          from ⟨bot_le, le_rfl⟩) badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output avoids
  intro density firstSummable secondSummable
  have unsigned :
      absoluteAssociatedTransportOperator flow reducesToM tau
          (fun input => first input * density input) firstSummable output =
        absoluteAssociatedTransportOperator flow reducesToM tau
          (fun input => second input * density input) secondSummable output := by
    simp only [absoluteAssociatedTransportOperator_eq_tsum]
    apply tsum_congr
    intro input
    by_cases supported : reducesToM (flow.trajectory input.1)
    · have agrees : first input.1 = second input.1 := by
        by_contra different
        exact avoids ⟨input.1, ⟨different, sound input.1 supported⟩, input.2⟩
      rw [agrees]
    · have indicatorZero :=
        (moleculeReductionIndicator_eq_zero_iff flow reducesToM input.1).mpr supported
      simp only [indicatorZero, zero_mul]
  refine ⟨unsigned, ?_⟩
  exact congrArg (fun value : ℝ => overlapAtomSign data * value) unsigned

/-- With the existing ACTUAL bare associated-reduction predicate, one
output AE set works for every density and both supported-series proofs,
simultaneously for the unchanged unsigned and signed associated operators.
No integral-preservation law or universal raw summability is required. -/
theorem associatedTransportOperators_mul_ae_eq_forall_of_associatedReductionCertificate
    {d : ℕ} {data : MoleculeData} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth)
    (first second : Configuration d data.incidence.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    let reducesToM := reducesByAssociatedTopologicalReductionCertificate d data epsilon tau
    ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      ∀ (density : Configuration d data.incidence.lineCount → ℝ)
        (firstSummable : AssociatedTransportSummable flow reducesToM tau
          (fun input => first input * density input))
        (secondSummable : AssociatedTransportSummable flow reducesToM tau
          (fun input => second input * density input)),
        absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) firstSummable output =
          absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) secondSummable output ∧
        associatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) firstSummable output =
          associatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) secondSummable output := by
  exact associatedTransportOperators_mul_ae_eq_forall_of_actual_soundness hd he flow tau
    (reducesByAssociatedTopologicalReductionCertificate d data epsilon tau)
    (fun _ witness => witness) first second equal

/-- The SAME assertion for the exact existing label-compatible certificate.
Its stored actual reduction proves the needed support implication; no
bare-to-labeled converse or alignment assumption is added. The labels,
source, selected flow, duration, indicator and sign remain literal. -/
theorem associatedTransportOperators_mul_ae_eq_forall_of_labeledAssociatedReductionCertificate
    {d : ℕ} {data : MoleculeData} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling data.incidence)
    (first second : Configuration d data.incidence.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    let reducesToM :=
      reducesByLabeledAssociatedTopologicalReductionCertificate d data epsilon tau labels
    ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      ∀ (density : Configuration d data.incidence.lineCount → ℝ)
        (firstSummable : AssociatedTransportSummable flow reducesToM tau
          (fun input => first input * density input))
        (secondSummable : AssociatedTransportSummable flow reducesToM tau
          (fun input => second input * density input)),
        absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) firstSummable output =
          absoluteAssociatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) secondSummable output ∧
        associatedTransportOperator flow reducesToM tau
            (fun input => first input * density input) firstSummable output =
          associatedTransportOperator flow reducesToM tau
            (fun input => second input * density input) secondSummable output := by
  refine associatedTransportOperators_mul_ae_eq_forall_of_actual_soundness hd he flow tau
    (reducesByLabeledAssociatedTopologicalReductionCertificate d data epsilon tau labels)
    ?_ first second equal
  rintro input ⟨labeled⟩
  exact ⟨labeled.reduction⟩

end

end Boltzmann.Molecule
