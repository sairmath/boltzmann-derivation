module

public import Boltzmann.Molecule.ActualODeletionZeroExpansion

/-!
# Exact retained-contact locus for one actual reference-clock O deletion

Definition 8.12(1), printed pp.71--72, retains all four ports of every
surviving atom. Literal zero expansion therefore preserves and reflects
each retained regular-contact equation, with arbitrary genuine branch
presentations. The deleted atom is required only to copy its two actual
strands and carry reference clock zero, NOT to have contact at that clock.

The complete existence equivalence below serves the zero/Dirac proof of
the independently defined reduced-prefix source equality. It is a pointwise
locus correspondence, not that measure equality: actual fixed mass and
support for the reduced prefix must still be proved from its local kernels.
Every original bottom, fixed end, and isolated empty edge is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualODeletionRetainedContact

open Classical Set ActualODeletionZeroExpansion
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- A retained atom's actual contact condition is exactly the target one;
neither orientation agreement nor regularity of the removed atom is supplied. -/
theorem zeroExpansion_mem_regularContact_iff
    (deletion : ODeletion source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (atom : target.incidence.Atom) :
    zeroExpansion deletion state ∈
        (sourcePresentations (deletion.atomEquiv.symm atom).val).definition73RegularContactStateSet
          epsilon ↔
      state ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon := by
  let presentation := targetPresentations atom
  let pullback := deletion.pullbackDefinition73AtomBranchPresentation presentation
  rw [definition73RegularContactStateSet_eq_of_presentation
    deletion.sourceWellFormed.linePathWellFormed
    (sourcePresentations (deletion.atomEquiv.symm atom).val) pullback epsilon]
  have portReader (port : target.incidence.Port) :
      (zeroExpansion deletion state).1
          (source.incidence.portEdge (deletion.portEquiv.symm port).val) =
        state.1 (target.incidence.portEdge port) := by
    change state.1 (deletion.edgeMap
      (source.incidence.portEdge (deletion.portEquiv.symm port).val)) = _
    have edgeMap := deletion.portEdge_map (deletion.portEquiv.symm port)
    simp only [Equiv.apply_symm_apply] at edgeMap
    rw [← edgeMap]
  have incoming : pullback.incomingPhasePair (zeroExpansion deletion state).1 =
      presentation.incomingPhasePair state.1 :=
    Prod.ext (portReader presentation.bottomFirst) (portReader presentation.bottomSecond)
  have outgoing : pullback.outgoingPhasePair (zeroExpansion deletion state).1 =
      presentation.outgoingPhasePair state.1 :=
    Prod.ext (portReader presentation.topFirst) (portReader presentation.topSecond)
  have time : (zeroExpansion deletion state).2 (deletion.atomEquiv.symm atom).val =
      state.2 atom := by
    change (if h : (deletion.atomEquiv.symm atom).val = deletion.site.atom then 0
      else state.2 (deletion.atomEquiv ⟨(deletion.atomEquiv.symm atom).val, h⟩)) = _
    rw [dite_eq_right (deletion.atomEquiv.symm atom).property]
    change state.2 (deletion.atomEquiv (deletion.atomEquiv.symm atom)) = _
    rw [Equiv.apply_symm_apply]
  have kind : source.incidence.atomKind (deletion.atomEquiv.symm atom).val =
      target.incidence.atomKind atom := by
    simpa only [Equiv.apply_symm_apply] using
      (deletion.atomKind_map (deletion.atomEquiv.symm atom)).symm
  simp only [definition73RegularContactStateSet, mem_ofPred_eq, incoming, outgoing, time, kind]
  rfl

/-- The literal expansion supplies exactly the two deleted copies and the
reference clock; it makes no incoming-contact assertion at that clock. -/
theorem zeroExpansion_copies_zeroClock (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    (zeroExpansion deletion state).1 deletion.site.first.lower =
        (zeroExpansion deletion state).1 deletion.site.first.upper ∧
      (zeroExpansion deletion state).1 deletion.site.second.lower =
        (zeroExpansion deletion state).1 deletion.site.second.upper ∧
      (zeroExpansion deletion state).2 deletion.site.atom = 0 := by
  change state.1 (deletion.edgeMap deletion.site.first.lower) =
      state.1 (deletion.edgeMap deletion.site.first.upper) ∧
    state.1 (deletion.edgeMap deletion.site.second.lower) =
      state.1 (deletion.edgeMap deletion.site.second.upper) ∧ _
  simp only [deletion.edgeMap_first_lower, deletion.edgeMap_first_upper,
    deletion.edgeMap_second_lower, deletion.edgeMap_second_upper, true_and]
  simp [zeroExpansion]

private theorem bottom_zeroExpansion_iff (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73BottomEndPhaseRestriction (zeroExpansion deletion state).1 = bottom ↔
      definition73BottomEndPhaseRestriction state.1 =
        deletion.definition73BottomPhaseMeasurableEquiv d bottom := by
  constructor
  · intro equality
    funext edge
    obtain ⟨original, rfl⟩ := deletion.bottomEndEquiv.surjective edge
    have readback := congrFun equality original
    change (zeroExpansion deletion state).1 original.val = bottom original at readback
    rw [zeroExpansion_bottom] at readback
    change state.1 (deletion.bottomEndEquiv original).val = _
    rw [readback]
    exact (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : target.incidence.BottomEnd => PhasePoint d)
      deletion.bottomEndEquiv bottom original).symm
  · intro equality
    funext edge
    change (zeroExpansion deletion state).1 edge.val = bottom edge
    rw [zeroExpansion_bottom]
    have readback := congrFun equality (deletion.bottomEndEquiv edge)
    change state.1 (deletion.bottomEndEquiv edge).val = _ at readback
    rw [readback]
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : target.incidence.BottomEnd => PhasePoint d)
      deletion.bottomEndEquiv bottom edge

/-- Complete reduced source extensions exist exactly when genuine target
regular extensions exist, on the SAME original bottom tuple. This retains
arbitrary presentations and every complete phase/clock coordinate. -/
theorem exists_reducedContact_iff_target
    (deletion : ODeletion source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    (∃ state : Definition73AllEdgeRealAssociatedVariables d source.incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
      state.1 deletion.site.first.lower = state.1 deletion.site.first.upper ∧
      state.1 deletion.site.second.lower = state.1 deletion.site.second.upper ∧
      state.2 deletion.site.atom = 0 ∧
      ∀ atom, atom ≠ deletion.site.atom →
        state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) ↔
    ∃ state : Definition73AllEdgeRealAssociatedVariables d target.incidence,
      definition73BottomEndPhaseRestriction state.1 =
        deletion.definition73BottomPhaseMeasurableEquiv d bottom ∧
      ∀ atom, state ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon := by
  constructor
  · rintro ⟨state, bottomEq, firstCopy, secondCopy, zeroClock, regular⟩
    let reduced := deletion.definition73RealAssociatedStateTransport state
    have expansion : zeroExpansion deletion reduced = state :=
      zeroExpansion_stateTransport_of_copies deletion state firstCopy secondCopy zeroClock
    refine ⟨reduced, (bottom_zeroExpansion_iff deletion reduced bottom).mp ?_, ?_⟩
    · rw [expansion]
      exact bottomEq
    · intro atom
      apply (zeroExpansion_mem_regularContact_iff deletion sourcePresentations
        targetPresentations epsilon reduced atom).mp
      rw [expansion]
      exact regular _ (deletion.atomEquiv.symm atom).property
  · rintro ⟨state, bottomEq, regular⟩
    obtain ⟨firstCopy, secondCopy, zeroClock⟩ := zeroExpansion_copies_zeroClock deletion state
    refine ⟨zeroExpansion deletion state,
      (bottom_zeroExpansion_iff deletion state bottom).mpr bottomEq,
      firstCopy, secondCopy, zeroClock, ?_⟩
    intro atom retained
    have contact := (zeroExpansion_mem_regularContact_iff deletion sourcePresentations
      targetPresentations epsilon state (deletion.atomEquiv ⟨atom, retained⟩)).mpr (regular _)
    have same : (deletion.atomEquiv.symm (deletion.atomEquiv ⟨atom, retained⟩)).val = atom :=
      congrArg (fun a : RetainedODeletionAtom deletion.site => a.val)
        (deletion.atomEquiv.symm_apply_apply ⟨atom, retained⟩)
    exact Eq.mp (congrArg (fun a : source.incidence.Atom =>
      zeroExpansion deletion state ∈
        (sourcePresentations a).definition73RegularContactStateSet epsilon) same) contact

end

end Boltzmann.Molecule.ActualODeletionRetainedContact
