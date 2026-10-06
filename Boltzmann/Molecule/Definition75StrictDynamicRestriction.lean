module

public import Boltzmann.Molecule.Definition75DynamicScheduledRestriction

/-!
# Proposition 7.5: literal strict restriction of the dynamic construction

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, particularly (7.5), (7.12) and (7.13).
The existing strict layered chronological domain is contained in the
existing closed schedule-time domain. Consequently restricting both the
actual dynamic closed-window kernel and the actual unwindowed compatible
kernel to the strict domain gives exactly the same measure.

This is an additional literal restriction, not an almost-everywhere
replacement of closed windows by strict ones. Endpoint or simultaneous-time
mass may be removed by the restriction; no claim that such mass vanishes
is used or proved here. The fixed-state carrier and all supplied parameters
remain unchanged. No physical indicator or full Proposition 7.5 assertion
is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set RawIncidence

noncomputable section

variable {M : RawIncidence}

/-- The actual strict layered chronological domain satisfies every closed
layer band, the initial lower bound and every adjacent schedule inequality.
The empty and singleton atom carriers are included without a chosen index. -/
theorem definition75LayeredChronologicalTimeDomain_subset_closedSchedule
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ) :
    definition75LayeredChronologicalTimeDomain layers tau schedule tMin ⊆
      definition75ClosedScheduleTimeDomain schedule layers tau tMin := by
  intro times htimes
  refine ⟨?_, ?_, ?_⟩
  · intro index
    exact ⟨(htimes.1.1 (schedule.atomAt index)).1.le,
      (htimes.1.1 (schedule.atomAt index)).2.le⟩
  · intro index _
    exact (htimes.2.1 (schedule.atomAt index)).le
  · intro index previous hprevious
    exact (htimes.2.2 previous index
      (definition75ScheduledPreviousIndex_lt hprevious)).le

namespace RawIncidence

/-- After imposing the exact strict source time domain, the dynamic closed
construction and the unwindowed compatible construction coincide. No
endpoint-null assertion, extra finiteness or fullness premise is required. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_restrict_layeredChronological
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed) (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    (definition75DynamicLowerScheduledFixedStateKernel presentations hpath
      schedule layers tau tMin epsilon zFixed state).restrict
        (Prod.snd ⁻¹' definition75LayeredChronologicalTimeDomain layers tau schedule tMin :
          Set (Definition73FixedPhaseTimeState d M zFixed)) =
      (definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed state).restrict
        (Prod.snd ⁻¹' definition75LayeredChronologicalTimeDomain layers tau schedule tMin :
          Set (Definition73FixedPhaseTimeState d M zFixed)) := by
  rw [definition75DynamicLowerScheduledFixedStateKernel_apply_eq_restrict_closedTimeDomain]
  exact Measure.restrict_restrict_of_subset
    (Set.preimage_mono
      (definition75LayeredChronologicalTimeDomain_subset_closedSchedule
        schedule layers tau tMin))

end RawIncidence

end

end Boltzmann.Molecule
