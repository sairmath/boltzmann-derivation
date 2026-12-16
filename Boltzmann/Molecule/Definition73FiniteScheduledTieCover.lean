module

public import Boltzmann.Molecule.Definition73FirstTieScheduledPrefix
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Finite actual-schedule coverage of the whole-domain tie event

Locked source: arXiv:2408.07818v3, equation (7.5), Definition 7.3
and Remark 7.4(3), printed pages 64--65. The original real domain
contains strict parent order but does not impose injectivity of atom times.
Every noninjective time tuple in that domain has a genuine chronological
schedule with adjacent tied atoms. The set of all actual schedules is
finite: its only data field is an equivalence of the original finite atom
carrier; the precedence law is a proposition.

Consequently the whole-domain tie event is exactly a finite union of
literal adjacent-schedule tie events on the SAME original all-edge/time
state space. No single chosen schedule is assumed chronological for every
state, no times are perturbed, and no original line or edge is removed.
The final measure theorem is explicitly conditional on nullity of each
adjacent event; it does not prove that analytic premise or global nullity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- There are finitely many actual precedence-respecting schedules, without
choosing one schedule for all original time tuples. -/
theorem finite_definition73AtomLinearization : Finite M.Definition73AtomLinearization := by
  apply Finite.of_injective (fun schedule : M.Definition73AtomLinearization ↦ schedule.atomAt)
  intro first second equal
  cases first
  cases second
  cases equal
  rfl

/-- A literal adjacent-time equality in the original WHOLE real domain.
Nonadjacent index pairs give the empty set; no new time sector is imposed. -/
def definition73ScheduledAdjacentTieStateSet
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (schedule : M.Definition73AtomLinearization) (first second : Fin M.atomCount) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
    first.val + 1 = second.val ∧ state.2 (schedule.atomAt first) = state.2 (schedule.atomAt second)}

/-- Each individual event uses the actual measurable original atom-time readers. -/
theorem measurableSet_definition73ScheduledAdjacentTieStateSet
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (schedule : M.Definition73AtomLinearization) (first second : Fin M.atomCount) :
    MeasurableSet (definition73ScheduledAdjacentTieStateSet (d := d)
      layers tau schedule first second) := by
  unfold definition73ScheduledAdjacentTieStateSet
  exact ((measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage
    measurable_snd).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)))

/-- Exact finite-schedule cover, retaining original all-edge states and the
whole domain rather than replacing it by an assumed injective sector. -/
theorem definition73WholeDomainTieStateSet_eq_iUnion_scheduledAdjacent
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        ¬ Function.Injective state.2} =
      ⋃ schedule : M.Definition73AtomLinearization,
        ⋃ first : Fin M.atomCount, ⋃ second : Fin M.atomCount,
          definition73ScheduledAdjacentTieStateSet layers tau schedule first second := by
  ext state
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hD, notInjective⟩
    obtain ⟨schedule, _, first, second, adjacent, tied, _, _⟩ :=
      RawIncidence.exists_definition73FirstTieScheduledPrefix_of_mem_realAssociatedTimeDomain
        hD notInjective
    exact ⟨schedule, first, second, hD, adjacent, tied⟩
  · rintro ⟨schedule, first, second, hD, adjacent, tied⟩
    refine ⟨hD, ?_⟩
    intro injective
    have same := congrArg Fin.val (schedule.atomAt.injective (injective tied))
    omega

/-- A measure-level reduction to finitely many actual adjacent events.
Their nullity is an EXPLICIT premise, not an established analytic fact here. -/
theorem definition73WholeDomainTieStateSet_null_of_scheduledAdjacent_null
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (measure : Measure (Definition73AllEdgeRealAssociatedVariables d M))
    (adjacentNull : ∀ (schedule : M.Definition73AtomLinearization)
      (first second : Fin M.atomCount),
      measure (definition73ScheduledAdjacentTieStateSet layers tau schedule first second) = 0) :
    measure {state | state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ¬ Function.Injective state.2} = 0 := by
  letI : Finite M.Definition73AtomLinearization := finite_definition73AtomLinearization
  rw [definition73WholeDomainTieStateSet_eq_iUnion_scheduledAdjacent]
  exact measure_iUnion_null fun schedule ↦ measure_iUnion_null fun first ↦
    measure_iUnion_null fun second ↦ adjacentNull schedule first second

end

end Boltzmann.Molecule
