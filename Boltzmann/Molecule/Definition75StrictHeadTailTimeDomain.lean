module

public import Boltzmann.Molecule.Definition75SmallestAtomTimeBridge

/-!
# Proposition 7.5: the strict original-source head/tail time domain

Locked source: arXiv:2408.07818v3, equations (7.5), (7.12), and the
smallest-atom induction in Proposition 7.5, printed pages 64--67.

For either original C/O kind, the exact source atom-time chart separates
the removed head time from the actual retained target atom times. Strict
layered chronology is equivalent to the strict original head window and
the strict inherited target domain with lower bound equal to that head
time. The proof retains the original source layers and uses the actual
retained-atom equivalence, inherited schedule order, and layer transport.

The head precedes every retained atom because its schedule index is zero.
No extra layer-compatibility hypothesis is assumed. The target may have no
atoms, in which case all tail inequalities are vacuous while the head's
strict external lower bound remains. These are pointwise and measurable-set
identities, with no closed-endpoint replacement, null-set assertion,
ambient-volume identification, or singular-kernel recursion claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- A private atom-indexed reading of the existing strict schedule sector. -/
private theorem chronologicalTimeSector_iff_before
    {M : RawIncidence} (schedule : M.Definition73AtomLinearization)
    (tMin : ℝ) (times : Definition73RealAtomTimes M) :
    times ∈ definition75ChronologicalTimeSector schedule tMin ↔
      (∀ atom, tMin < times atom) ∧
        ∀ first second, schedule.Before first second → times first < times second := by
  constructor
  · intro htimes
    refine ⟨htimes.1, ?_⟩
    intro first second hbefore
    simpa only [RawIncidence.Definition73AtomLinearization.atomAt_indexOf] using
      htimes.2 (schedule.indexOf first) (schedule.indexOf second) hbefore
  · rintro ⟨hMin, hbefore⟩
    refine ⟨hMin, ?_⟩
    intro first second hindex
    apply hbefore
    change schedule.indexOf (schedule.atomAt first) <
      schedule.indexOf (schedule.atomAt second)
    simpa only [RawIncidence.Definition73AtomLinearization.indexOf_atomAt] using hindex

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The original atom carrier is exactly the removed head or a retained
target preimage. No numerical enumeration replaces the actual identities. -/
private theorem sourceAtom_eq_head_or_retained (atom : source.incidence.Atom) :
    atom = input.currentAtom ∨
      ∃ target : input.deletionTarget.incidence.Atom,
        (input.retainedAtomEquiv.symm target).1 = atom := by
  by_cases hhead : atom = input.currentAtom
  · exact Or.inl hhead
  · exact Or.inr ⟨input.retainedAtomEquiv ⟨atom, hhead⟩,
      congrArg Subtype.val (input.retainedAtomEquiv.symm_apply_apply ⟨atom, hhead⟩)⟩

/-- Every actual retained atom follows the original head in the supplied
schedule, including when source and target atoms share the same layer. -/
private theorem currentAtom_before_retained
    (atom : input.deletionTarget.incidence.Atom) :
    input.schedule.Before input.currentAtom (input.retainedAtomEquiv.symm atom).1 := by
  change (input.schedule.indexOf input.currentAtom).1 <
    (input.schedule.indexOf (input.retainedAtomEquiv.symm atom).1).1
  have hzero : (input.schedule.indexOf input.currentAtom).1 = 0 := by
    change (input.schedule.indexOf (input.schedule.atomAt input.index)).1 = 0
    simpa only [RawIncidence.Definition73AtomLinearization.indexOf_atomAt] using
      input.index_zero
  rw [hzero, ← input.inheritedTargetSchedule_indexOf_add_one atom]
  omega

/-- Strict chronology splits into the external head lower bound and the
actual inherited target chronology starting strictly after the head time. -/
private theorem sourceChronologicalTimeSector_iff_head_target
    (tMin : ℝ) (times : Definition73RealAtomTimes source.incidence) :
    times ∈ definition75ChronologicalTimeSector input.schedule tMin ↔
      tMin < times input.currentAtom ∧
        (input.realAtomTimesHeadTailMeasurableEquiv times).2 ∈
          definition75ChronologicalTimeSector input.inheritedTargetSchedule
            (times input.currentAtom) := by
  simp only [chronologicalTimeSector_iff_before]
  constructor
  · rintro ⟨hMin, hbefore⟩
    refine ⟨hMin input.currentAtom, ?_, ?_⟩
    · intro atom
      rw [input.realAtomTimesHeadTailMeasurableEquiv_snd]
      exact hbefore _ _ (input.currentAtom_before_retained atom)
    · intro first second htarget
      rw [input.realAtomTimesHeadTailMeasurableEquiv_snd,
        input.realAtomTimesHeadTailMeasurableEquiv_snd]
      exact hbefore _ _ ((input.inheritedTargetSchedule_before_iff first second).mp htarget)
  · rintro ⟨hhead, htailMin, htailBefore⟩
    refine ⟨?_, ?_⟩
    · intro atom
      rcases input.sourceAtom_eq_head_or_retained atom with rfl | ⟨target, rfl⟩
      · exact hhead
      · apply lt_trans hhead
        simpa only [input.realAtomTimesHeadTailMeasurableEquiv_snd] using htailMin target
    · intro first second hbefore
      rcases input.sourceAtom_eq_head_or_retained first with rfl | ⟨first, rfl⟩
      · rcases input.sourceAtom_eq_head_or_retained second with rfl | ⟨second, rfl⟩
        · exact False.elim (input.schedule.before_irrefl input.currentAtom hbefore)
        · simpa only [input.realAtomTimesHeadTailMeasurableEquiv_snd] using htailMin second
      · rcases input.sourceAtom_eq_head_or_retained second with rfl | ⟨second, rfl⟩
        · exact False.elim
            (input.schedule.before_asymm (input.currentAtom_before_retained first) hbefore)
        · have htarget :=
            (input.inheritedTargetSchedule_before_iff first second).mpr hbefore
          simpa only [input.realAtomTimesHeadTailMeasurableEquiv_snd] using
            htailBefore first second htarget

/-- The strict head window on the original molecule followed by the actual
target strict layered chronological domain at lower endpoint `headTime`. -/
def headTailStrictTimeDomain (tau : PositiveLayerWidth) (tMin : ℝ) :
    Set (ℝ × Definition73RealAtomTimes input.deletionTarget.incidence) :=
  {pair |
    pair.1 ∈ definition75StrictInductionTimeWindow source.layers tau
        input.currentAtom tMin ∧
      pair.2 ∈ definition75LayeredChronologicalTimeDomain input.deletionTarget.layers
        tau input.inheritedTargetSchedule pair.1}

/-- Genuine pointwise head/tail equivalence for the original C/O source.
All strict layer bounds, schedule inequalities, and the external head lower
bound are retained. The target lower endpoint is the actual head time. -/
theorem mem_layeredChronologicalTimeDomain_iff_headTail
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (times : Definition73RealAtomTimes source.incidence) :
    times ∈ definition75LayeredChronologicalTimeDomain source.layers tau
        input.schedule tMin ↔
      input.realAtomTimesHeadTailMeasurableEquiv times ∈
        input.headTailStrictTimeDomain tau tMin := by
  change times ∈ definition75LayeredChronologicalTimeDomain source.layers tau
      input.schedule tMin ↔
    (input.realAtomTimesHeadTailMeasurableEquiv times).1 ∈
        definition75StrictInductionTimeWindow source.layers tau input.currentAtom tMin ∧
      (input.realAtomTimesHeadTailMeasurableEquiv times).2 ∈
        definition75LayeredChronologicalTimeDomain input.deletionTarget.layers
          tau input.inheritedTargetSchedule
            (input.realAtomTimesHeadTailMeasurableEquiv times).1
  rw [input.realAtomTimesHeadTailMeasurableEquiv_fst]
  constructor
  · intro hsource
    obtain ⟨hbands, hchronological⟩ :=
      mem_definition75LayeredChronologicalTimeDomain_iff_layerBounds.mp hsource
    obtain ⟨hheadMin, htailChronological⟩ :=
      (input.sourceChronologicalTimeSector_iff_head_target tMin times).mp hchronological
    refine ⟨⟨hbands input.currentAtom, hheadMin⟩,
      mem_definition75LayeredChronologicalTimeDomain_iff_layerBounds.mpr
        ⟨?_, htailChronological⟩⟩
    intro atom
    simp only [input.deletionTarget_atomLayer_val atom,
      input.realAtomTimesHeadTailMeasurableEquiv_snd]
    exact hbands (input.retainedAtomEquiv.symm atom).1
  · rintro ⟨hhead, htail⟩
    obtain ⟨htailBands, htailChronological⟩ :=
      mem_definition75LayeredChronologicalTimeDomain_iff_layerBounds.mp htail
    apply mem_definition75LayeredChronologicalTimeDomain_iff_layerBounds.mpr
    refine ⟨?_, (input.sourceChronologicalTimeSector_iff_head_target tMin times).mpr
      ⟨hhead.2, htailChronological⟩⟩
    intro atom
    rcases input.sourceAtom_eq_head_or_retained atom with rfl | ⟨target, rfl⟩
    · exact hhead.1
    · have hband := htailBands target
      simp only [input.deletionTarget_atomLayer_val target,
        input.realAtomTimesHeadTailMeasurableEquiv_snd] at hband
      exact hband

/-- Set-level restriction bridge through the actual original-source time
chart. This is exact, not an almost-everywhere endpoint replacement. -/
theorem realAtomTimesHeadTailMeasurableEquiv_preimage_strictDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    input.realAtomTimesHeadTailMeasurableEquiv ⁻¹'
        input.headTailStrictTimeDomain tau tMin =
      definition75LayeredChronologicalTimeDomain source.layers tau input.schedule tMin := by
  ext times
  exact (input.mem_layeredChronologicalTimeDomain_iff_headTail tau tMin times).symm

/-- The head-dependent strict target domain is measurable through the exact
inverse time chart; no measure or support assumption is supplied. -/
theorem measurableSet_headTailStrictTimeDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurableSet (input.headTailStrictTimeDomain tau tMin) := by
  have heq : input.headTailStrictTimeDomain tau tMin =
      input.realAtomTimesHeadTailMeasurableEquiv.symm ⁻¹'
        definition75LayeredChronologicalTimeDomain source.layers tau input.schedule tMin := by
    ext pair
    have h := input.mem_layeredChronologicalTimeDomain_iff_headTail tau tMin
      (input.realAtomTimesHeadTailMeasurableEquiv.symm pair)
    simpa only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply] using h.symm
  rw [heq]
  exact (measurableSet_definition75LayeredChronologicalTimeDomain source.layers
    tau input.schedule tMin).preimage input.realAtomTimesHeadTailMeasurableEquiv.symm.measurable

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
