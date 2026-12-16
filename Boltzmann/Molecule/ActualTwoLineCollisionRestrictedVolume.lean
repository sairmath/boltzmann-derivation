module

public import Boltzmann.Molecule.ActualCollisionRestrictedVolume
public import Boltzmann.Molecule.Definition73TwoLinePhaseCoordinates

/-!
# Genuine two-line collision branches preserve restricted all-line volume

Locked source: arXiv:2408.07818v3, Remark 3.24(1), Proposition 4.5(4),
Definition 7.3 and Appendix A, printed pages 33, 35, 64 and 187.
The actual state-dependent pair collision is lifted to two ordered DISTINCT
original lines. The definition is the literal double coordinate update.
Its exact chart equation retains the entire original complementary carrier.

The genuine pair restricted-volume identity is transported through the
existing ordinary pair/complement chart. Only REFERENCE volume factors;
no actual input measure or exceptional set is assumed independent.
The outgoing domain is explicitly the reverse-velocity preimage of the
original pair contact domain. No equality with the incoming domain is used.

These are actual local branch maps and volume formulas. A finite-word
composition, chronological branch partition and coverage by a selected
physical trajectory remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- Actual strict contact of the selected ordered original line pair. -/
def definition73ActualTwoLineCollisionDomain {M : RawIncidence} {d : ℕ}
    (epsilon : ℝ) (first second : M.Line) :
    Set (Definition73LinePhaseConfiguration d M) :=
  {phases | (phases first, phases second) ∈
    definition73StrictIncomingContactDomain epsilon}

/-- The literal update by the genuine state-dependent pair collision.
All other original line values remain unchanged. -/
def definition73ActualTwoLineCollisionMap {M : RawIncidence} {d : ℕ}
    (epsilon : ℝ) (first second : M.Line)
    (phases : Definition73LinePhaseConfiguration d M) :
    Definition73LinePhaseConfiguration d M :=
  let output := definition73ActualCollisionMap epsilon (phases first, phases second)
  Function.update (Function.update phases first output.1) second output.2

/-- The actual full-line contact domain is measurable, with no chosen
trajectory or independent contact-time parameter. -/
theorem measurableSet_definition73ActualTwoLineCollisionDomain
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ) (first second : M.Line) :
    MeasurableSet (definition73ActualTwoLineCollisionDomain (d := d) epsilon first second) :=
  (measurableSet_definition73StrictIncomingContactDomain epsilon).preimage
    ((measurable_pi_apply first).prodMk (measurable_pi_apply second))

/-- The original pair/complement chart reads the exact active update and
keeps every complementary coordinate, including an empty complement. -/
theorem definition73ActualTwoLineCollisionMap_chart
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73TwoLinePhaseMeasurableEquiv first second hne
        (definition73ActualTwoLineCollisionMap epsilon first second phases) =
      (definition73ActualCollisionMap epsilon
        (definition73TwoLinePhaseMeasurableEquiv first second hne phases).1,
        (definition73TwoLinePhaseMeasurableEquiv first second hne phases).2) := by
  unfold definition73ActualTwoLineCollisionMap
  rw [definition73TwoLinePhaseMeasurableEquiv_update,
    definition73TwoLinePhaseMeasurableEquiv_apply]

/-- Explicit conjugation bridge for the implementation double update. -/
theorem definition73ActualTwoLineCollisionMap_eq_chart
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualTwoLineCollisionMap epsilon first second phases =
      (definition73TwoLinePhaseMeasurableEquiv first second hne).symm
        (Prod.map (definition73ActualCollisionMap epsilon) id
          (definition73TwoLinePhaseMeasurableEquiv first second hne phases)) := by
  apply (definition73TwoLinePhaseMeasurableEquiv first second hne).injective
  rw [definition73ActualTwoLineCollisionMap_chart,
    MeasurableEquiv.apply_symm_apply]
  rfl

/-- Joint measurability holds on the entire original line configuration,
not merely after fixing complementary coordinates. -/
theorem measurable_definition73ActualTwoLineCollisionMap
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second : M.Line) (hne : first ≠ second) :
    Measurable (definition73ActualTwoLineCollisionMap (d := d) epsilon first second) := by
  have formula : definition73ActualTwoLineCollisionMap (d := d) epsilon first second =
      (definition73TwoLinePhaseMeasurableEquiv first second hne).symm ∘
        Prod.map (definition73ActualCollisionMap epsilon) id ∘
          definition73TwoLinePhaseMeasurableEquiv first second hne :=
    funext (definition73ActualTwoLineCollisionMap_eq_chart epsilon first second hne)
  rw [formula]
  exact (definition73TwoLinePhaseMeasurableEquiv first second hne).symm.measurable.comp
    (((measurable_definition73ActualCollisionMap epsilon).comp measurable_fst).prodMk
      measurable_snd |>.comp
        (definition73TwoLinePhaseMeasurableEquiv first second hne).measurable)

/-- The genuine whole-configuration update is injective on its actual
contact domain because both the active pair and FULL complement are read. -/
theorem definition73ActualTwoLineCollisionMap_injOn
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (first second : M.Line) (hne : first ≠ second) :
    Set.InjOn (definition73ActualTwoLineCollisionMap (d := d) epsilon first second)
      (definition73ActualTwoLineCollisionDomain epsilon first second) := by
  intro initial initialMem other otherMem equal
  have chartEqual := congrArg
    (definition73TwoLinePhaseMeasurableEquiv first second hne) equal
  rw [definition73ActualTwoLineCollisionMap_chart,
    definition73ActualTwoLineCollisionMap_chart] at chartEqual
  apply (definition73TwoLinePhaseMeasurableEquiv first second hne).injective
  apply Prod.ext
  · apply definition73ActualCollisionMap_injOn he
    · simpa only [definition73TwoLinePhaseMeasurableEquiv_apply,
        definition73ActualTwoLineCollisionDomain, Set.mem_ofPred_eq] using initialMem
    · simpa only [definition73TwoLinePhaseMeasurableEquiv_apply,
        definition73ActualTwoLineCollisionDomain, Set.mem_ofPred_eq] using otherMem
    · exact congrArg Prod.fst chartEqual
  · have complementEqual := congrArg Prod.snd chartEqual
    exact complementEqual

/-- Actual C-contact preserves the FULL original ordinary phase volume
between its literal incoming and outgoing pair-contact domains. The target
uses velocity reversal of the pair, not an assumed invariant source domain. -/
theorem measurePreserving_definition73ActualTwoLineCollisionMap_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (first second : M.Line) (hne : first ≠ second) :
    MeasurePreserving (definition73ActualTwoLineCollisionMap (d := d) epsilon first second)
      (volume.restrict (definition73ActualTwoLineCollisionDomain epsilon first second))
      (volume.restrict {phases | definition73PhasePairTimeReversal
        (phases first, phases second) ∈ definition73StrictIncomingContactDomain epsilon}) := by
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) first second hne
  let complement : Measure
      ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d) := volume
  let domain := definition73StrictIncomingContactDomain (d := d) epsilon
  let target := definition73PhasePairTimeReversal ⁻¹' domain
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
    infer_instance
  letI : SigmaFinite complement := by
    dsimp only [complement]
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have domainMeasurable : MeasurableSet domain :=
    measurableSet_definition73StrictIncomingContactDomain epsilon
  have targetMeasurable : MeasurableSet target :=
    domainMeasurable.preimage
      (measurePreserving_definition73PhasePairTimeReversal (d := d)).measurable
  have reference : MeasurePreserving chart
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod complement) :=
    measurePreserving_definition73TwoLinePhaseMeasurableEquiv first second hne
  have active := (measurePreserving_definition73ActualCollisionMap_restrict hd he).prod
    (MeasurePreserving.id complement)
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ] at active
  have incoming := reference.restrict_preimage (domainMeasurable.prod MeasurableSet.univ)
  have outgoing := reference.restrict_preimage (targetMeasurable.prod MeasurableSet.univ)
  have sourceSet : chart ⁻¹' (domain ×ˢ Set.univ) =
      definition73ActualTwoLineCollisionDomain (d := d) epsilon first second := by
    ext phases
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
      chart, domain, definition73TwoLinePhaseMeasurableEquiv_apply,
      definition73ActualTwoLineCollisionDomain, Set.mem_ofPred_eq]
  have targetSet : chart ⁻¹' (target ×ˢ Set.univ) =
      {phases | definition73PhasePairTimeReversal (phases first, phases second) ∈ domain} := by
    ext phases
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
      chart, definition73TwoLinePhaseMeasurableEquiv_apply, target, Set.mem_ofPred_eq]
  rw [sourceSet] at incoming
  rw [targetSet] at outgoing
  have composed := (outgoing.symm chart).comp (active.comp incoming)
  apply composed.congr (measurable_definition73ActualTwoLineCollisionMap epsilon first second hne)
  exact Filter.Eventually.of_forall fun phases =>
    (definition73ActualTwoLineCollisionMap_eq_chart epsilon first second hne phases).symm

end

end Boltzmann.Molecule
