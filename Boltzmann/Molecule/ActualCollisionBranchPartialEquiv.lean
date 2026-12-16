module

public import Boltzmann.Molecule.ActualTwoLineCollisionRestrictedVolume
public import Boltzmann.Molecule.FiniteCollisionReachabilityNullImage
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Actual single-contact partial equivalences on the original line carrier

Locked source: arXiv:2408.07818v3, equation (1.14), Remark 3.24(1),
Definition 7.3 and Appendix A, printed pages 6, 33, 64 and 187.
The forward map is the existing genuine state-dependent two-line collision,
with the entire complementary line configuration unchanged. Its inverse
is velocity reversal, actual collision, and velocity reversal again.
The target is the literal reversed-pair contact domain, not the source.

The original existential-time collision relation is proved equivalent to
membership in one of these actual branches followed by its literal map.
No contact time, normal, map, or inverse is supplied as a new hypothesis.
This is a single branch; no chronological word, chosen physical-flow cover,
or complete prescribed-flow integral formula is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

private theorem reversal_mem_domain_iff {M : RawIncidence} {d : ℕ}
    (epsilon : ℝ) (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73TwoLinePhaseTimeReversal first second hne phases ∈
        definition73ActualTwoLineCollisionDomain epsilon first second ↔
      definition73PhasePairTimeReversal (phases first, phases second) ∈
        definition73StrictIncomingContactDomain epsilon := by
  change (definition73TwoLinePhaseTimeReversal first second hne phases first,
    definition73TwoLinePhaseTimeReversal first second hne phases second) ∈
      definition73StrictIncomingContactDomain epsilon ↔ _
  rw [definition73TwoLinePhaseTimeReversal_pair]

private theorem reversed_collision_spec {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon)
    (first second : M.Line) (hne : first ≠ second)
    {phases : Definition73LinePhaseConfiguration d M}
    (member : phases ∈ definition73ActualTwoLineCollisionDomain epsilon first second) :
    definition73TwoLinePhaseTimeReversal first second hne
        (definition73ActualTwoLineCollisionMap epsilon first second phases) ∈
      definition73ActualTwoLineCollisionDomain epsilon first second ∧
    definition73TwoLinePhaseTimeReversal first second hne
      (definition73ActualTwoLineCollisionMap epsilon first second
        (definition73TwoLinePhaseTimeReversal first second hne
          (definition73ActualTwoLineCollisionMap epsilon first second phases))) = phases := by
  have pairSpec := definition73TimeReversedActualCollisionMap_spec he member
  constructor
  · apply (reversal_mem_domain_iff epsilon first second hne _).mpr
    have reader := congrArg Prod.fst
      (definition73ActualTwoLineCollisionMap_chart epsilon first second hne phases)
    simp only [definition73TwoLinePhaseMeasurableEquiv_apply] at reader
    rw [reader]
    exact pairSpec.1
  · apply (definition73TwoLinePhaseMeasurableEquiv first second hne).injective
    rw [definition73TwoLinePhaseTimeReversal_chart,
      definition73ActualTwoLineCollisionMap_chart,
      definition73TwoLinePhaseTimeReversal_chart,
      definition73ActualTwoLineCollisionMap_chart]
    apply Prod.ext
    · simpa only [definition73TwoLinePhaseMeasurableEquiv_apply,
        definition73TimeReversedActualCollisionMap] using pairSpec.2.2
    · rfl

/-- The genuine actual contact branch on the ENTIRE original line carrier.
Its inverse reverses only the same active pair, preserving all complements. -/
def definition73ActualCollisionBranch {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon)
    (first second : M.Line) (hne : first ≠ second) :
    PartialEquiv (Definition73LinePhaseConfiguration d M)
      (Definition73LinePhaseConfiguration d M) where
  toFun := definition73ActualTwoLineCollisionMap epsilon first second
  invFun := fun phases => definition73TwoLinePhaseTimeReversal first second hne
    (definition73ActualTwoLineCollisionMap epsilon first second
      (definition73TwoLinePhaseTimeReversal first second hne phases))
  source := definition73ActualTwoLineCollisionDomain epsilon first second
  target := {phases | definition73PhasePairTimeReversal (phases first, phases second) ∈
    definition73StrictIncomingContactDomain epsilon}
  map_source' := by
    intro phases member
    exact (reversal_mem_domain_iff epsilon first second hne _).mp
      (reversed_collision_spec he first second hne member).1
  map_target' := by
    intro phases member
    exact (reversed_collision_spec he first second hne
      ((reversal_mem_domain_iff epsilon first second hne phases).mpr member)).1
  left_inv' := fun {_} member => (reversed_collision_spec he first second hne member).2
  right_inv' := by
    intro phases member
    have inverse := (reversed_collision_spec he first second hne
      ((reversal_mem_domain_iff epsilon first second hne phases).mpr member)).2
    simpa only [definition73TwoLinePhaseTimeReversal_involutive] using
      congrArg (definition73TwoLinePhaseTimeReversal first second hne) inverse

/-- The branch source is exactly the original actual two-line contact set. -/
theorem definition73ActualCollisionBranch_source {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (first second : M.Line) (hne : first ≠ second) :
    (definition73ActualCollisionBranch (d := d) he first second hne).source =
      definition73ActualTwoLineCollisionDomain epsilon first second := rfl

/-- The branch target uses the actual reversed pair and unchanged complement. -/
theorem definition73ActualCollisionBranch_target {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (first second : M.Line) (hne : first ≠ second) :
    (definition73ActualCollisionBranch (d := d) he first second hne).target =
      {phases | definition73PhasePairTimeReversal (phases first, phases second) ∈
        definition73StrictIncomingContactDomain epsilon} := rfl

/-- The branch forward map is literally the existing actual double update. -/
theorem definition73ActualCollisionBranch_apply {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionBranch he first second hne phases =
      definition73ActualTwoLineCollisionMap epsilon first second phases := rfl

/-- Exact inverse formula, not an assertion that collision alone is involutive. -/
theorem definition73ActualCollisionBranch_symm_apply {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    (definition73ActualCollisionBranch he first second hne).symm phases =
      definition73TwoLinePhaseTimeReversal first second hne
        (definition73ActualTwoLineCollisionMap epsilon first second
          (definition73TwoLinePhaseTimeReversal first second hne phases)) := rfl

/-- The total forward function is jointly measurable on all original lines. -/
theorem measurable_definition73ActualCollisionBranch {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (first second : M.Line) (hne : first ≠ second) :
    Measurable (definition73ActualCollisionBranch (d := d) he first second hne) :=
  measurable_definition73ActualTwoLineCollisionMap epsilon first second hne

/-- The literal total inverse is jointly measurable as well. -/
theorem measurable_definition73ActualCollisionBranch_symm {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (first second : M.Line) (hne : first ≠ second) :
    Measurable (definition73ActualCollisionBranch (d := d) he first second hne).symm := by
  have reverse := (measurePreserving_definition73TwoLinePhaseTimeReversal
    (d := d) first second hne).measurable
  exact reverse.comp
    ((measurable_definition73ActualTwoLineCollisionMap epsilon first second hne).comp reverse)

/-- No separate source-measurability premise is needed. -/
theorem measurableSet_definition73ActualCollisionBranch_source {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (first second : M.Line) (hne : first ≠ second) :
    MeasurableSet (definition73ActualCollisionBranch (d := d) he first second hne).source :=
  measurableSet_definition73ActualTwoLineCollisionDomain epsilon first second

/-- The actual target is a measurable preimage, not an assumed measurable image. -/
theorem measurableSet_definition73ActualCollisionBranch_target {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (first second : M.Line) (hne : first ≠ second) :
    MeasurableSet (definition73ActualCollisionBranch (d := d) he first second hne).target :=
  (measurableSet_definition73StrictIncomingContactDomain epsilon).preimage
    ((measurePreserving_definition73PhasePairTimeReversal (d := d)).measurable.comp
      ((measurable_pi_apply first).prodMk (measurable_pi_apply second)))

/-- The actual branch preserves restricted FULL configuration volume between
its exact source and target; this is not merely preservation of null sets. -/
theorem measurePreserving_definition73ActualCollisionBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (first second : M.Line) (hne : first ≠ second) :
    MeasurePreserving (definition73ActualCollisionBranch (d := d) he first second hne)
      (volume.restrict (definition73ActualCollisionBranch he first second hne).source)
      (volume.restrict (definition73ActualCollisionBranch he first second hne).target) :=
  measurePreserving_definition73ActualTwoLineCollisionMap_restrict hd he first second hne

/-- Exact bridge to the original existential-time relation. Both directions
use the genuine selected contact, not a substituted collision or carrier. -/
theorem definition73ActualCollisionStep_iff_exists_branch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (phases updated : Definition73LinePhaseConfiguration d M) :
    Definition73ActualCollisionStep epsilon phases updated ↔
      ∃ (first second : M.Line) (hne : first ≠ second),
        phases ∈ (definition73ActualCollisionBranch he first second hne).source ∧
        updated = definition73ActualCollisionBranch he first second hne phases := by
  constructor
  · rintro ⟨first, second, hne, time, incoming, contact, update⟩
    refine ⟨first, second, hne, ⟨time, incoming, contact⟩, ?_⟩
    change updated = definition73ActualTwoLineCollisionMap epsilon first second phases
    unfold definition73ActualTwoLineCollisionMap
    rw [definition73ActualCollisionMap_eq_serialOutput epsilon
      (phases first, phases second) incoming contact]
    exact update
  · rintro ⟨first, second, hne, member, update⟩
    obtain ⟨incoming, contact⟩ := definition73ActualCollisionContactTime_spec epsilon member
    exact ⟨first, second, hne,
      definition73ActualCollisionContactTime epsilon (phases first, phases second),
      incoming, contact, update⟩

end

end Boltzmann.Molecule
