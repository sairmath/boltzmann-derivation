module

public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage
public import Boltzmann.Molecule.LabeledAssociatedTopologicalReduction
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Forward null images on the SAME flow's actual associated-reduction support

Locked source: arXiv:2408.07818v3, Definitions 3.15 and 3.22,
Remark 3.24 and Appendix A, printed pages 29--33 and 187. Fix a supplied
modified-dynamics realization on the original normalized physical carrier.
The selected trajectory of each input is its existing certificate trajectory,
whose initial value is proved equal to that very input by `certificate.initial`.

Restrict an arbitrary physical initial null set to those inputs for which
this SAME selected trajectory has an ACTUAL associated topological reduction
to the fixed source molecule. The image under this SAME modified flow at a
fixed query in the original closed window is null, by the genuine physical
relational-image theorem. No integral-preservation law, measurable flow or
reduction selector, regularity, strict time-domain condition, or finite-word
premise is assumed. Actual query-time collisions remain incoming.

The final two wrappers retain the existing bare and label-compatible
associated-reduction predicates literally. The labeled result only uses the
stored reduction in the actual labeled certificate; it asserts no converse
from bare support to an arbitrarily supplied labeling. These are supported
forward-null statements, not coverage of the complete selected flow, an
arbitrary `TopologicallyReducesToM` assertion, or a raw-operator AE theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Set Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The SAME modified flow sends the null inputs on its actual associated
reduction support to a null output set, at a fixed closed-window query. -/
theorem modifiedFlowMap_image_inter_actualAssociatedReductionSupport_volume_eq_zero
    {data : MoleculeData} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon}
    (dynamics : ModifiedDynamicsRealization epsilon Pro)
    (tau query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    {exceptional : Set (Configuration d data.incidence.lineCount)}
    (hexceptional : volume exceptional = 0) :
    volume (modifiedFlowMap dynamics query ''
      (exceptional ∩ {initial | Nonempty (AssociatedTopologicalReduction data epsilon
        (dynamics.certificate initial).trajectory tau)})) = 0 := by
  apply measure_mono_null (t :=
    {output : Configuration d data.incidence.lineCount |
      ∃ (gamma : RawTrajectory d data.incidence.lineCount)
        (_r : AssociatedTopologicalReduction data epsilon gamma tau),
        gamma 0 ∈ exceptional ∧ output = gamma query}) ?_
    (volume_associatedReduction_physicalQuery_image_eq_zero
      hd he tau query queryIn exceptional hexceptional)
  rintro output ⟨initial, ⟨initialExceptional, ⟨reduction⟩⟩, outputEq⟩
  refine ⟨(dynamics.certificate initial).trajectory, reduction, ?_, outputEq.symm⟩
  rw [(dynamics.certificate initial).initial]
  exact initialExceptional

/-- The same supported forward-null theorem in the literal existing bare
associated-reduction predicate, retaining its positive layer-width carrier. -/
theorem modifiedFlowMap_image_inter_associatedReductionPredicate_volume_eq_zero
    {data : MoleculeData} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon}
    (dynamics : ModifiedDynamicsRealization epsilon Pro)
    (tau : PositiveLayerWidth) (query : ℝ≥0)
    (queryIn : query ∈ associatedReductionTimeWindow data tau.1)
    {exceptional : Set (Configuration d data.incidence.lineCount)}
    (hexceptional : volume exceptional = 0) :
    volume (modifiedFlowMap dynamics query ''
      (exceptional ∩ {initial |
        reducesByAssociatedTopologicalReductionCertificate d data epsilon tau
          (dynamics.certificate initial).trajectory})) = 0 :=
  modifiedFlowMap_image_inter_actualAssociatedReductionSupport_volume_eq_zero
    hd he dynamics tau.1 query queryIn hexceptional

/-- The exact existing label-compatible predicate refines actual support,
so its null inputs have a null image under the SAME selected flow as well. -/
theorem modifiedFlowMap_image_inter_labeledAssociatedReductionPredicate_volume_eq_zero
    {data : MoleculeData} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon}
    (dynamics : ModifiedDynamicsRealization epsilon Pro)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling data.incidence)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau.1)
    {exceptional : Set (Configuration d data.incidence.lineCount)}
    (hexceptional : volume exceptional = 0) :
    volume (modifiedFlowMap dynamics query ''
      (exceptional ∩ {initial |
        reducesByLabeledAssociatedTopologicalReductionCertificate d data epsilon tau labels
          (dynamics.certificate initial).trajectory})) = 0 := by
  apply measure_mono_null (t := modifiedFlowMap dynamics query ''
    (exceptional ∩ {initial | Nonempty (AssociatedTopologicalReduction data epsilon
      (dynamics.certificate initial).trajectory tau.1)})) ?_
    (modifiedFlowMap_image_inter_actualAssociatedReductionSupport_volume_eq_zero
      hd he dynamics tau.1 query queryIn hexceptional)
  rintro output ⟨initial, ⟨initialExceptional, ⟨labeled⟩⟩, outputEq⟩
  exact ⟨initial, ⟨initialExceptional, ⟨labeled.reduction⟩⟩, outputEq⟩

end

end Boltzmann.HardSphere
