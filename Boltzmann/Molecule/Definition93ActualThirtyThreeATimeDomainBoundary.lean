module

public import Boltzmann.Molecule.Definition93ActualThirtyThreeATimeInjectivity
public import Boltzmann.Molecule.Definition73UnwindowedTimeDomainBoundary

/-!
# Null boundary of the original whole33A strict time domain



Locked arXiv:2408.07818v3, Definition7.3 and Remark7.4, printed64--65,
and Proposition9.3(1), printed78--79. The original UNWINDOWED scheduled
regular joint source avoids the boundary of the literal domain (7.5).
Layer endpoints use original fixed-time avoidance; parent ties use actual
whole33A time injectivity and original parent acyclicity. The whole state
frontier follows by continuity of its actual time projection.

No restriction to D is used in either nullity input. This is boundary
nullity for the genuine regular source, not a physical Delta identity,
an arbitrary prescribed-fiber theorem, or a profile-convergence theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeATimeDomainBoundary

open Classical MeasureTheory Set

noncomputable section

/-- The actual original joint source gives zero mass to the full preimage
of the boundary of the strict time domain, before restriction to D. -/
theorem original_time_frontier_preimage_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      (Prod.snd ⁻¹' frontier (definition73RealAssociatedTimeDomain data.layers tau)) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards
    [UnwindowedTimeDomainBoundary.ae_scheduledRegularJointMeasure_avoids_atomTimes
      schedule wellFormed.linePathWellFormed presentations epsilon
      (definition75AtomLayerLowerTime data.layers tau),
    UnwindowedTimeDomainBoundary.ae_scheduledRegularJointMeasure_avoids_atomTimes
      schedule wellFormed.linePathWellFormed presentations epsilon
      (definition75AtomLayerUpperTime data.layers tau),
    ActualThirtyThreeATimeInjectivity.ae_original_time_injective data wellFormed
      regular shape seven presentations schedule hd he] with state lower upper injective
  intro boundary
  have alternatives := UnwindowedTimeDomainBoundary.frontier_realAssociatedTimeDomain_subset
    data.layers tau boundary
  rcases alternatives with ⟨atom, endpoint | endpoint⟩ | ⟨parent, child, relation, equal⟩
  · exact lower atom endpoint
  · exact upper atom endpoint
  · exact wellFormed.parentAcyclic.parent_ne relation (injective equal).symm

/-- The actual raw-state domain itself is a continuity set of the original
unwindowed joint measure. All original phase coordinates are retained. -/
theorem original_raw_time_domain_frontier_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      (frontier (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain data.layers tau)) = 0 := by
  apply measure_mono_null (continuous_snd.frontier_preimage_subset _)
  exact original_time_frontier_preimage_eq_zero data wellFormed regular shape seven
    presentations schedule tau hd he

end

end Boltzmann.Molecule.ActualThirtyThreeATimeDomainBoundary
