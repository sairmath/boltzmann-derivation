module

public import Boltzmann.Molecule.ActualODeletionRetainedContact
public import Boltzmann.Molecule.ReducedPrefixDirac
public import Boltzmann.Molecule.ReducedPrefixZero

/-!
# Exact inputs for the one-deletion reduced-source comparison

The ordered copy condition at the actual removed O atom is equivalent to
its two certified serial strand copies, for any genuine presentation.
This connects C2139's complete deletion locus to the actual reduced-prefix
local kernels without an orientation or input-alignment premise.

The complete source-measure equality below uses BOTH proved reduced-prefix
branches: exact unit Dirac mass at a complete reduced state, and zero when
no such state exists. It matches the genuine target kernel on the SAME
bottom input through the literal complete zero expansion. Both schedules
and presentation families are arbitrary genuine choices; no pairing or
alignment premise is introduced. The selected radial/flux law is still
deferred and must be restored by the existing clock-block identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualODeletionReducedSource

open Classical MeasureTheory ProbabilityTheory
open ActualODeletionZeroExpansion ActualODeletionRetainedContact ReducedPrefixDirac
open ReducedPrefixZero ReducedOverlapPrefix
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem serialAt_of_pair {M : RawIncidence} {atom : M.Atom}
    {lower upper : M.Port} (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨upper,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

private theorem serial_copy_of_pair_copy {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (copies : presentation.outgoingPhasePair phases = presentation.incomingPhasePair phases)
    {lower upper : M.Edge} (serial : M.SerialAt atom lower upper) :
    phases lower = phases upper := by
  obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
    (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1
  have member := (M.mem_bottomPortsAt atom port).mpr ⟨atomEq, sideEq⟩
  rcases presentation.bottom_exhaustive port member with first | second
  · have lowerEq : lower = M.portEdge presentation.bottomFirst := by rw [← edgeEq, first]
    have edges := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lowerEq]) serial
      (serialAt_of_pair presentation.first_serial)
    rw [edges.1, edges.2]
    exact congrArg Prod.fst copies.symm
  · have lowerEq : lower = M.portEdge presentation.bottomSecond := by rw [← edgeEq, second]
    have edges := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lowerEq]) serial
      (serialAt_of_pair presentation.second_serial)
    rw [edges.1, edges.2]
    exact congrArg Prod.snd copies.symm

/-- The actual two strand equations and a genuine ordered presentation are
equivalent, with no extra choice/alignment or regular-contact assumption. -/
theorem pairCopies_iff_siteCopies {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (presentation : source.incidence.Definition73AtomBranchPresentation deletion.site.atom)
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence) :
    presentation.outgoingPhasePair phases = presentation.incomingPhasePair phases ↔
      phases deletion.site.first.lower = phases deletion.site.first.upper ∧
      phases deletion.site.second.lower = phases deletion.site.second.upper := by
  constructor
  · intro copies
    exact ⟨serial_copy_of_pair_copy deletion.sourceWellFormed.linePathWellFormed
      presentation phases copies deletion.site.first.serial,
      serial_copy_of_pair_copy deletion.sourceWellFormed.linePathWellFormed
        presentation phases copies deletion.site.second.serial⟩
  · rintro ⟨firstCopy, secondCopy⟩
    have serialCopy {lower upper : source.incidence.Edge}
        (serial : source.incidence.SerialAt deletion.site.atom lower upper) :
        phases lower = phases upper := by
      rcases (deletion.site.bottom_edges lower).mp serial.1 with first | second
      · have edges := source.incidence.serialAt_edges_eq_of_same_atom_line
          deletion.sourceWellFormed.linePathWellFormed
          (line := source.incidence.lineOfEdge lower) rfl (by rw [first])
          serial deletion.site.first.serial
        rw [edges.1, edges.2]
        exact firstCopy
      · have edges := source.incidence.serialAt_edges_eq_of_same_atom_line
          deletion.sourceWellFormed.linePathWellFormed
          (line := source.incidence.lineOfEdge lower) rfl (by rw [second])
          serial deletion.site.second.serial
        rw [edges.1, edges.2]
        exact secondCopy
    exact Prod.ext (serialCopy (serialAt_of_pair presentation.first_serial)).symm
      (serialCopy (serialAt_of_pair presentation.second_serial)).symm

/-- The independently constructed one-selected-O reduced source is EXACTLY
the genuine deleted-molecule source, retaining the whole original state by
zero expansion. No source, mass, support or schedule-alignment premise. -/
theorem map_reducedPrefixKernel_eq_target
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    (reducedPrefixKernel schedule deletion.sourceWellFormed.linePathWellFormed presentations
        {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount le_rfl bottom).map
        (fun history => (definition73AtomOutputHistoryMeasurableEquiv
          deletion.sourceWellFormed.linePathWellFormed presentations).symm
            (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)) =
      (targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon
        (deletion.definition73BottomPhaseMeasurableEquiv d bottom)).map (zeroExpansion deletion) := by
  by_cases extension : ∃ state : Definition73AllEdgeRealAssociatedVariables d target.incidence,
      definition73BottomEndPhaseRestriction state.1 =
        deletion.definition73BottomPhaseMeasurableEquiv d bottom ∧
      ∀ atom, state ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, bottomRead, regular⟩ := extension
    have expandedBottom :
        definition73BottomEndPhaseRestriction (zeroExpansion deletion state).1 = bottom := by
      funext edge
      change (zeroExpansion deletion state).1 edge.val = bottom edge
      rw [zeroExpansion_bottom]
      have readback := congrFun bottomRead (deletion.bottomEndEquiv edge)
      change state.1 (deletion.bottomEndEquiv edge).val = _ at readback
      rw [readback]
      exact MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : target.incidence.BottomEnd => PhasePoint d)
        deletion.bottomEndEquiv bottom edge
    obtain ⟨firstCopy, secondCopy, zeroClock⟩ := zeroExpansion_copies_zeroClock deletion state
    have pairCopy := (pairCopies_iff_siteCopies deletion (presentations deletion.site.atom)
      (zeroExpansion deletion state).1).mpr ⟨firstCopy, secondCopy⟩
    have copies : ∀ index ∈ ({schedule.indexOf deletion.site.atom} :
        Finset (Fin source.incidence.atomCount)),
        (presentations (schedule.atomAt index)).outgoingPhasePair (zeroExpansion deletion state).1 =
          (presentations (schedule.atomAt index)).incomingPhasePair (zeroExpansion deletion state).1 ∧
        (zeroExpansion deletion state).2 (schedule.atomAt index) = 0 := by
      intro index member
      obtain rfl := Finset.mem_singleton.mp member
      exact Eq.mpr (congrArg (fun atom : source.incidence.Atom =>
        (presentations atom).outgoingPhasePair (zeroExpansion deletion state).1 =
          (presentations atom).incomingPhasePair (zeroExpansion deletion state).1 ∧
        (zeroExpansion deletion state).2 atom = 0)
        (schedule.atomAt_indexOf deletion.site.atom)) ⟨pairCopy, zeroClock⟩
    have contacts : ∀ index, index ∉ ({schedule.indexOf deletion.site.atom} :
        Finset (Fin source.incidence.atomCount)) → zeroExpansion deletion state ∈
        (presentations (schedule.atomAt index)).definition73RegularContactStateSet epsilon := by
      intro index absent
      have retained : schedule.atomAt index ≠ deletion.site.atom := by
        intro same
        apply absent
        apply Finset.mem_singleton.mpr
        simpa only [schedule.indexOf_atomAt] using congrArg schedule.indexOf same
      have contact := (zeroExpansion_mem_regularContact_iff deletion presentations
        targetPresentations epsilon state
        (deletion.atomEquiv ⟨schedule.atomAt index, retained⟩)).mpr (regular _)
      have same : (deletion.atomEquiv.symm
          (deletion.atomEquiv ⟨schedule.atomAt index, retained⟩)).val = schedule.atomAt index :=
        congrArg (fun atom : RetainedODeletionAtom deletion.site => atom.val)
          (deletion.atomEquiv.symm_apply_apply ⟨schedule.atomAt index, retained⟩)
      exact Eq.mp (congrArg (fun atom : source.incidence.Atom =>
        zeroExpansion deletion state ∈
          (presentations atom).definition73RegularContactStateSet epsilon) same) contact
    rw [map_reducedPrefixKernel_eq_dirac_of_complete_reduced_state schedule
      deletion.sourceWellFormed.linePathWellFormed presentations
      {schedule.indexOf deletion.site.atom} epsilon bottom (zeroExpansion deletion state)
      expandedBottom copies contacts,
      targetSchedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon _
        state bottomRead regular,
      Measure.map_dirac' (measurable_zeroExpansion deletion)]
  · have absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d source.incidence,
        definition73BottomEndPhaseRestriction state.1 = bottom ∧
        (∀ index ∈ ({schedule.indexOf deletion.site.atom} : Finset (Fin source.incidence.atomCount)),
          (presentations (schedule.atomAt index)).outgoingPhasePair state.1 =
            (presentations (schedule.atomAt index)).incomingPhasePair state.1 ∧
          state.2 (schedule.atomAt index) = 0) ∧
        (∀ index, index ∉ ({schedule.indexOf deletion.site.atom} : Finset (Fin source.incidence.atomCount)) →
          state ∈ (presentations (schedule.atomAt index)).definition73RegularContactStateSet epsilon) := by
      rintro ⟨state, bottomRead, copies, regular⟩
      have selected := copies (schedule.indexOf deletion.site.atom) (Finset.mem_singleton_self _)
      have localCopy : (presentations deletion.site.atom).outgoingPhasePair state.1 =
          (presentations deletion.site.atom).incomingPhasePair state.1 ∧
          state.2 deletion.site.atom = 0 := by
        exact Eq.mp (congrArg (fun atom : source.incidence.Atom =>
          (presentations atom).outgoingPhasePair state.1 =
            (presentations atom).incomingPhasePair state.1 ∧ state.2 atom = 0)
          (schedule.atomAt_indexOf deletion.site.atom)) selected
      obtain ⟨firstCopy, secondCopy⟩ :=
        (pairCopies_iff_siteCopies deletion (presentations deletion.site.atom) state.1).mp localCopy.1
      apply extension
      apply (exists_reducedContact_iff_target deletion presentations targetPresentations epsilon bottom).mp
      refine ⟨state, bottomRead, firstCopy, secondCopy, localCopy.2, ?_⟩
      intro atom retained
      have indexAbsent : schedule.indexOf atom ∉
          ({schedule.indexOf deletion.site.atom} : Finset (Fin source.incidence.atomCount)) := by
        intro member
        apply retained
        have equal := congrArg schedule.atomAt (Finset.mem_singleton.mp member)
        simpa only [schedule.atomAt_indexOf] using equal
      have contact := regular (schedule.indexOf atom) indexAbsent
      exact Eq.mp (congrArg (fun a : source.incidence.Atom =>
        state ∈ (presentations a).definition73RegularContactStateSet epsilon)
        (schedule.atomAt_indexOf atom)) contact
    rw [reducedPrefixKernel_eq_zero_of_no_complete_reduced_state schedule
      deletion.sourceWellFormed.linePathWellFormed presentations
      {schedule.indexOf deletion.site.atom} epsilon bottom absent,
      targetSchedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon _ extension,
      Measure.map_zero, Measure.map_zero]

end

end Boltzmann.Molecule.ActualODeletionReducedSource
