module

public import Boltzmann.Molecule.FiniteTailResidualTransport
public import Boltzmann.Molecule.ActualUnionStepTransport

/-!
# Actual original-union residual transport on every measurable strict event

Locked source: Proposition 7.5 and Proposition 8.14 / Remark 8.15,
printed pp.64--67 and 72--74. The exact original complementary coordinates,
fixed bottom tuple, causal decoder and literal reduced residual are retained.
The union is that of the two original consumed masks, not of the selections.



The actual scheduled step laws apply to successive exact image events.
Their proved causal rows and radial weights discharge every hypothesis of
the reverse finite transport theorem. The scalar-one native schedule chart
then returns that identity to the original complementary phase/time volume.
The product density is the full original radial Jacobian at the SAME decoded
outputs, reindexed once; it is not replaced by an epsilon-normal flux.

The event may couple all coordinates. All dimensions, real epsilon, masks,
original fixed/empty ends and empty schedules remain included. No source,
contact, diagonal, local transport, injectivity, causality or Jacobian law
is supplied by the caller. No density division, ambient AE restriction,
printed-flux cancellation or profile-limit conclusion is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionResidualTransport

open Classical MeasureTheory Set
open ActualUnionResidualImage UnionScheduleCoordinates
open ActualUnionResidualRows ActualUnionStepTransport FiniteTailResidualTransport
open WeightedResidualEventComposition ActualUnionSourcePrefixRecovery
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private instance block_standardBorel (mask : Finset Bool) :
    StandardBorelSpace (CompressedOutput d mask) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  change StandardBorelSpace ((Remaining mask → PhasePoint d) × ℝ)
  infer_instance

/-- The actual reduced residual transports its complete radial Jacobian
on any measurable subevent of the original strict stratum. All local laws,
causality, injectivity and exact-image measurability are derived. -/
theorem map_reducedResidual_radialJacobian_event
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (firstSelection secondSelection : Finset M.Atom)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M)
    (event : Set (UnionResidual hpath presentations firstSelection secondSelection d))
    (measurableEvent : MeasurableSet event)
    (strict : event ⊆ strictStratum schedule hpath presentations firstSelection secondSelection bottom) :
    Measure.map (reducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom)
        (((volume : Measure (UnionResidual hpath presentations firstSelection secondSelection d)).restrict event).withDensity (fun coordinates =>
            definition73FixedBottomRadialJacobianProduct hpath presentations bottom
              (decodedOutputs schedule hpath presentations firstSelection secondSelection bottom coordinates))) =
      volume.restrict
        (reducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom '' event) := by
  let E : Fin M.atomCount → Type := fun i =>
    CompressedOutput d (unionBranchesAtIndex schedule hpath presentations firstSelection secondSelection i)
  let chart := scheduleMeasurableEquiv schedule hpath presentations firstSelection secondSelection d
  let F : (∀ i, E i) → (∀ i, E i) :=
    scheduledReducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom
  let weights : Fin M.atomCount → (∀ i, E i) → ℝ≥0∞ := fun i blocks =>
    scheduledRadialWeight schedule hpath presentations firstSelection secondSelection bottom blocks i
  let W : (∀ i, E i) → ℝ≥0∞ := fun blocks => ∏ i : Fin M.atomCount, weights i blocks
  let J : UnionResidual hpath presentations firstSelection secondSelection d → ℝ≥0∞ := fun coordinates =>
    definition73FixedBottomRadialJacobianProduct hpath presentations bottom
      (decodedOutputs schedule hpath presentations firstSelection secondSelection bottom coordinates)
  have measurableF : Measurable F :=
    (measurable_scheduledReducedResidual schedule hpath presentations firstSelection secondSelection epsilon).comp
      (f := fun blocks : ∀ i, E i => (bottom, blocks))
      (measurable_const.prodMk measurable_id)
  have measurableWeights : ∀ i, Measurable (weights i) := by
    intro i
    exact (measurable_scheduledRadialWeight schedule hpath presentations firstSelection secondSelection i).comp
      (f := fun blocks : ∀ i, E i => (bottom, blocks))
      (measurable_const.prodMk measurable_id)
  have causal : ∀ (first second : ∀ i, E i) (i : Fin M.atomCount),
      (∀ j : Fin M.atomCount, j.val ≤ i.val → first j = second j) → F first i = F second i := by
    intro first second i agree
    exact scheduledReducedResidual_eq_of_agree_through
      schedule hpath presentations firstSelection secondSelection epsilon bottom first second i agree
  have weightPrefix : ∀ (i : Fin M.atomCount) (first second : ∀ j, E j),
      (∀ j : Fin M.atomCount, j.val ≤ i.val → first j = second j) →
        weights i first = weights i second := by
    intro i first second agree
    exact scheduledRadialWeight_eq_of_agree_through
      schedule hpath presentations firstSelection secondSelection bottom first second i agree
  have measurableScheduled : MeasurableSet (chart '' event) :=
    chart.measurableSet_image.mpr measurableEvent
  have strictScheduled : ∀ blocks ∈ chart '' event,
      chart.symm blocks ∈ strictStratum schedule hpath presentations firstSelection secondSelection bottom := by
    rintro _ ⟨coordinates, member, rfl⟩
    rw [chart.symm_apply_apply]
    exact strict member
  have injectiveF : Set.InjOn F (chart '' event) := by
    intro first firstEvent second secondEvent equal
    apply chart.symm.injective
    apply injOn_reducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom
      (strictScheduled first firstEvent) (strictScheduled second secondEvent)
    exact chart.injective equal
  have scheduledLaw : Measure.map F
      (((volume : Measure (∀ i, E i)).restrict (chart '' event)).withDensity W) =
        volume.restrict (F '' (chart '' event)) :=
    (measurable_images_and_map_full_weight (volume : Measure (∀ i, E i)) F
      (chart '' event) measurableScheduled causal measurableF injectiveF weights
      measurableWeights weightPrefix (fun i =>
        map_scheduledStep_tailResidual_image schedule hpath presentations firstSelection secondSelection epsilon bottom
          i (chart '' event) measurableScheduled strictScheduled)).2
  have density : (fun blocks : ∀ i, E i => J (chart.symm blocks)) = W := by
    funext blocks
    exact radialJacobianProduct_eq_prod_scheduledRadialWeight
      schedule hpath presentations firstSelection secondSelection bottom blocks
  have originalDensity : J = fun coordinates => W (chart coordinates) := by
    funext coordinates
    have same := congrFun density (chart coordinates)
    simpa only [chart.symm_apply_apply] using same
  have measurableW : Measurable W :=
    Finset.measurable_prod _ (fun i _ => measurableWeights i)
  have measurableJ : Measurable J := by
    rw [originalDensity]
    exact measurableW.comp chart.measurable
  have preserving : MeasurePreserving chart
      (volume : Measure (UnionResidual hpath presentations firstSelection secondSelection d))
      (volume : Measure (∀ i, E i)) :=
    measurePreserving_scheduleMeasurableEquiv schedule hpath presentations firstSelection secondSelection d
  have forward : Measure.map chart
      (((volume : Measure (UnionResidual hpath presentations firstSelection secondSelection d)).restrict event).withDensity J) =
      ((volume : Measure (∀ i, E i)).restrict (chart '' event)).withDensity W := by
    have law := map_equiv_restrict_withDensity
      (volume : Measure (UnionResidual hpath presentations firstSelection secondSelection d))
      (volume : Measure (∀ i, E i)) chart preserving event J measurableJ
    rw [density] at law
    exact law
  have backward : Measure.map chart.symm
      ((volume : Measure (∀ i, E i)).restrict (F '' (chart '' event))) =
      volume.restrict (chart.symm '' (F '' (chart '' event))) := by
    have law := chart.symm.restrict_map (volume : Measure (∀ i, E i))
      (chart.symm '' (F '' (chart '' event)))
    rw [chart.symm.injective.preimage_image,
      (MeasurePreserving.symm chart preserving).map_eq] at law
    exact law.symm
  have conjugate : (fun coordinates => chart.symm (F (chart coordinates))) =
      reducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom := by
    funext coordinates
    change chart.symm (chart (reducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom
      (chart.symm (chart coordinates)))) = _
    simp only [chart.symm_apply_apply]
  change Measure.map (reducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom)
    (((volume : Measure (UnionResidual hpath presentations firstSelection secondSelection d)).restrict event).withDensity J) = _
  calc
    _ = Measure.map chart.symm (Measure.map F (Measure.map chart
        (((volume : Measure (UnionResidual hpath presentations firstSelection secondSelection d)).restrict event).withDensity J))) := by
      rw [Measure.map_map measurableF chart.measurable,
        Measure.map_map chart.symm.measurable (measurableF.comp chart.measurable)]
      change Measure.map (reducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom) _ =
        Measure.map (fun coordinates => chart.symm (F (chart coordinates))) _
      rw [conjugate]
    _ = Measure.map chart.symm
        ((volume : Measure (∀ i, E i)).restrict (F '' (chart '' event))) := by
      rw [forward, scheduledLaw]
    _ = volume.restrict (chart.symm '' (F '' (chart '' event))) := backward
    _ = _ := by
      rw [Set.image_image, Set.image_image]
      change volume.restrict ((fun coordinates => chart.symm (F (chart coordinates))) '' event) = _
      rw [conjugate]

end

end Boltzmann.Molecule.ActualUnionResidualTransport
