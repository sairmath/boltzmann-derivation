module

public import Boltzmann.Molecule.Definition73AssembledGeneralAdmissibility
public import Boltzmann.Molecule.Definition73AssembledOverlap
public import Boltzmann.Molecule.Definition73AssembledLocalDomain

/-!
# Actual associated events for complete regular C/O data

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.9, Definition 3.22,
Remark 3.24, Definition 7.3 and Remark 7.4(1), printed pages 27--28,
32--33 and 64--67. A complete regular state in the original whole real
domain D constructs the existing associated atom/event correspondence
for its actual inverse-clock assembled trajectory, without a C-only
assumption or a supplied event correspondence.

Each original collision atom maps directly to its genuine collision at
the literal shifted time. The proved C-atom discontinuity range gives
surjectivity onto actual collision occurrences. Injectivity comes from
the explicitly injective original time tuple. An overlap atom maps to
its genuine overlap at its shifted time and actual unordered pair of
normalized bottom-line labels. This map is injective by its time reader;
overlap surjectivity is neither needed nor asserted.

The original domain supplies every actual nonnegative local event time
and the exact closed layer-window membership; no time is clamped. The
phase coordinates undergo the same inverse clock change as the times.
All original labels, empty lines and atom carriers remain. No positivity
of the lowest layer or dimension lower bound is required for this event
construction. Complete REGULAR data still require strict incoming contact;
arbitrary physical grazing overlaps are not declared regular.

This is not a maximal-ov-segment/piece equivalence, a full associated
reduction, prescribed governing dynamics, a physical-indicator identity,
the printed minus input-weight bridge or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}
variable (hpath : data.incidence.LinePathWellFormed)
variable (labels : NormalizedLineLabeling data.incidence)
variable (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
variable (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
variable (hinjective : Function.Injective state.2)

/-- The actual collision bijection and unordered-overlap embedding for
general complete regular data, with their original atom-time readers. -/
def definition73AssembledGeneralAssociatedAtomEvents :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    AssociatedAtomEventCorrespondence data epsilon
      (hpath.definition73AssembledTrajectory labels shifted.1 shifted.2) tau.1 := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  let gamma := hpath.definition73AssembledTrajectory labels shifted.1 shifted.2
  have window (atom : data.incidence.Atom) :
      0 ≤ shifted.2 atom ∧ shifted.2 atom ≤ (associatedTransportTime data tau.1 : ℝ) := by
    have bounds := definition73AllEdgeClockOrigin_symm_time_mem_localWindows
      data tau state hD atom
    exact ⟨bounds.2.1.le, bounds.2.2.le⟩
  have regular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have ordered : ∀ parent child, data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child parentRelation
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (hD.2 parent child parentRelation) origin
  have injective : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  let eventTime : data.incidence.Atom → ℝ≥0 :=
    fun atom ↦ ⟨shifted.2 atom, (window atom).1⟩
  let collisionMap : data.incidence.CollisionAtom →
      CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau.1) := by
    intro atom
    refine ⟨eventTime atom.1, ⟨bot_le, (window atom.1).2⟩, ?_⟩
    exact ⟨labels (data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations atom.1).bottomFirst)),
      labels (data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations atom.1).bottomSecond)),
      definition73ContactNormal epsilon
        (shifted.2 atom.1, (presentations atom.1).incomingPhasePair shifted.1),
      hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
        labels hepsilon shifted injective ordered (presentations atom.1) atom.2
        (regular atom.1) (window atom.1).1⟩
  have collisionBijective : Function.Bijective collisionMap := by
    constructor
    · intro first second equal
      apply Subtype.ext
      apply injective
      exact congrArg (fun event : CollisionOccurrenceOn epsilon gamma
        (associatedTransportTime data tau.1) ↦ (event.time : ℝ)) equal
    · intro event
      obtain ⟨first, second, normal, collision⟩ := event.collisionAt
      have jump : event.time ∈ velocityDiscontinuityTimes gamma :=
        ⟨first, collision.discontinuities.first⟩
      rw [hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
        labels presentations hepsilon shifted regular ordered injective] at jump
      obtain ⟨atom, equal⟩ := jump
      change shifted.2 atom.1 = (event.time : ℝ) at equal
      refine ⟨atom, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact equal
  let overlapMap : data.incidence.OverlapAtom →
      OverlapOccurrenceOn epsilon gamma (associatedTransportTime data tau.1) := by
    intro atom
    let first := labels (data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations atom.1).bottomFirst))
    let second := labels (data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations atom.1).bottomSecond))
    refine ⟨(eventTime atom.1, Sym2.mk first second),
      ⟨bot_le, (window atom.1).2⟩, ?_⟩
    exact ⟨first, second, definition73ContactNormal epsilon
        (shifted.2 atom.1, (presentations atom.1).incomingPhasePair shifted.1), rfl,
      hpath.overlapAtPair_definition73AssembledTrajectory_of_injectiveTimes
        labels hepsilon shifted injective ordered (presentations atom.1) atom.2
        (regular atom.1) (window atom.1).1⟩
  have overlapInjective : Function.Injective overlapMap := by
    intro first second equal
    apply Subtype.ext
    apply injective
    exact congrArg (fun event : OverlapOccurrenceOn epsilon gamma
      (associatedTransportTime data tau.1) ↦ (event.time : ℝ)) equal
  exact
    { eventTime := eventTime
      collisionEquiv := Equiv.ofBijective collisionMap collisionBijective
      overlapEmbedding := ⟨overlapMap, overlapInjective⟩
      collision_time := fun _ ↦ rfl
      overlap_time := fun _ ↦ rfl }

/-- Every actual nonnegative event time has the original real time minus
the exact local-clock origin as its value, for either atom kind. -/
theorem definition73AssembledGeneralAssociatedAtomEvents_eventTime
    (atom : data.incidence.Atom) :
    ((hpath.definition73AssembledGeneralAssociatedAtomEvents labels presentations tau
      hepsilon state hregular hD hinjective).eventTime atom : ℝ) =
      state.2 atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) := rfl

/-- The actual general event correspondence satisfies the original
associated local layer windows without an additional window hypothesis. -/
theorem definition73AssembledGeneralAssociatedAtomEvents_layer_time
    (atom : data.incidence.Atom) :
    (hpath.definition73AssembledGeneralAssociatedAtomEvents labels presentations tau
      hepsilon state hregular hD hinjective).eventTime atom ∈
      associatedLayerTimeWindow data tau.1 (data.layers.atomLayer atom) := by
  have bounds := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows
    data tau state hD atom).1
  change state.2 atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) ∈
    Set.Ioo _ _ at bounds
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · apply NNReal.coe_le_coe.mp
    rw [definition73AssembledGeneralAssociatedAtomEvents_eventTime]
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using bounds.1.le
  · apply NNReal.coe_le_coe.mp
    rw [definition73AssembledGeneralAssociatedAtomEvents_eventTime]
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using bounds.2.le

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
