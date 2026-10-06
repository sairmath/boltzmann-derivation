module

public import Boltzmann.Molecule.Definition75HeadRemovalGateNaturality
public import Boltzmann.Molecule.Definition75SmallestAtomTimeBridge

/-!
# Actual real-time prefixes under canonical smallest-atom removal

Locked source: arXiv:2408.07818v3, COMPLETE Definition 3.17 including
Footnote 6 and Proposition 7.5 proof part 3, printed pages 30 and 65--67.
The literal original atom times and their existing head/tail measurable
equivalence determine both completed finite sets. Once the head time is
strictly below an absolute real cutoff, the original strict prefix is
exactly the removed head together with the inverse image of the target
strict prefix under the actual retained-atom equivalence. The existing
head-removal theorem then intertwines the existing gates on these actual
time filters, with the canonical physical particle-count relabeling.

No time-domain, clock injectivity, regular-state, selected-set compatibility,
trajectory or oracle assumption is added. The source's existing removal
input still includes its well-formedness, fullness and zero schedule index.
Empty target atom carriers and arbitrary real clocks remain allowed.

For a Definition-7.3 assembled reduction, completedBefore at nonnegative
query uses the original clock cutoff ((ellLo : Real) - 1) * tau + query;
equivalently one may apply this theorem to the inverse-clock atom times.
The strict head-before-cutoff assumption cannot be replaced by equality:
the head is not completed at its own event time. This file does not identify
a raw mixed C/O gate with the mixed physical prescription, which instead
uses the all-O-deleted C-molecule. It proves no prescribed continuation,
history-oracle acceptance, or physical-indicator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition75SmallestAtomRemovalInput

open Classical Boltzmann.HardSphere

noncomputable section

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The actual original strict clock prefix is the removed head plus the
literal decoded target strict clock prefix, with no supplied completed set. -/
theorem realTimePrefix_eq_insert_image_tail
    (times : Definition73RealAtomTimes source.incidence)
    (cutoff : ℝ) (hhead : times input.currentAtom < cutoff) :
    Finset.univ.filter (fun atom : source.incidence.Atom => times atom < cutoff) =
      insert input.currentAtom
        ((Finset.univ.filter (fun atom : input.deletionTarget.incidence.Atom =>
            (input.realAtomTimesHeadTailMeasurableEquiv times).2 atom < cutoff)).image
          fun atom => (input.retainedAtomEquiv.symm atom).1) := by
  classical
  ext atom
  constructor
  · intro member
    have before : times atom < cutoff := (Finset.mem_filter.mp member).2
    by_cases equal : atom = input.currentAtom
    · exact Finset.mem_insert.mpr (Or.inl equal)
    · let retained : {current : source.incidence.Atom // current ≠ input.currentAtom} :=
        ⟨atom, equal⟩
      apply Finset.mem_insert.mpr
      apply Or.inr
      refine Finset.mem_image.mpr ⟨input.retainedAtomEquiv retained, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [input.realAtomTimesHeadTailMeasurableEquiv_snd]
        simpa only [Equiv.symm_apply_apply] using before
      · exact congrArg Subtype.val (input.retainedAtomEquiv.symm_apply_apply retained)
  · intro member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp member with equal | member
    · simpa only [equal] using hhead
    · obtain ⟨targetAtom, targetMember, decoded⟩ := Finset.mem_image.mp member
      have before := (Finset.mem_filter.mp targetMember).2
      rw [input.realAtomTimesHeadTailMeasurableEquiv_snd] at before
      simpa only [decoded] using before

/-- The existing gates agree on their independently computed literal
strict time prefixes once the removed head lies strictly in the past. -/
theorem moleculePrescribedGate_realTimePrefix_after_head_iff
    (labels : NormalizedLineLabeling source.incidence)
    (times : Definition73RealAtomTimes source.incidence)
    (cutoff : ℝ) (hhead : times input.currentAtom < cutoff)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    MoleculePrescribedGate source labels
        (Finset.univ.filter (fun atom : source.incidence.Atom => times atom < cutoff)) pair ↔
      MoleculePrescribedGate input.deletionTarget
        (input.deletion.definition73TransportNormalizedLineLabeling labels)
        (Finset.univ.filter (fun atom : input.deletionTarget.incidence.Atom =>
          (input.realAtomTimesHeadTailMeasurableEquiv times).2 atom < cutoff))
        (mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair) := by
  rw [input.realTimePrefix_eq_insert_image_tail times cutoff hhead]
  exact input.moleculePrescribedGate_after_head_iff labels _ pair

end

end Boltzmann.Molecule.Definition75SmallestAtomRemovalInput
