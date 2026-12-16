module

public import Boltzmann.Molecule.Section14RootSegmentRecoveryGeometry
public import Boltzmann.Molecule.Section14RootSegmentAnchors

/-!
# Recover the original contact state from the actual root-segment split

The target native top tuple is the old tuple along the original-line
projection. Its actual contact equations force the free and fixed copies
of every split bond to agree. Reading the free copy then recovers all
original phases, contacts, top values and unchanged real atom times.
This is the reverse implication needed in the zero-fiber case of the
native backward operator comparison, not a new kernel or measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration BackwardRawTopReadback
noncomputable section
variable {M : RawIncidence} (root : FixedTopEdge M)

private theorem top_phase_of_boundary {N : RawIncidence} {d : ℕ}
    (path : N.LinePathWellFormed) (state : Definition73AllEdgeRealAssociatedVariables d N)
    (top : Definition73LinePhaseConfiguration d N) (boundary : originalTopReader path state = top)
    (edge : N.TopEnd) : state.1 edge.val = top (N.lineOfEdge edge.val) := by
  have value := congrFun boundary (N.lineOfEdge edge.val)
  simpa only [originalTopReader, path.lineEnds.topEndOf_lineOfEdge] using value

/-- Read the new free copy of a split bond and the retained copy of every
other edge; every original atom time is literally unchanged. -/
def stateRecover {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d (incidence root)) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge => if split : SplitAt root edge then
      state.1 (edgeNaming root (.inr (⟨edge, split⟩, .bottom)))
    else state.1 (edgeNaming root (.inl ⟨edge, split⟩)), state.2)

private theorem copy_recover {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (incidence root))
    (copies : ∀ edge : SplitBond root,
      state.1 (edgeNaming root (.inr (edge, .bottom))) =
        state.1 (edgeNaming root (.inr (edge, .top)))) :
    stateCopy root (stateRecover root state) = state := by
  apply Prod.ext
  · funext edge
    obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
    · change (stateRecover root state).1
        (originalEdge root ((edgeNaming root).symm (edgeNaming root (.inl original)))) = _
      rw [Equiv.symm_apply_apply]
      exact dite_eq_right original.property
    · change (stateRecover root state).1
        (originalEdge root ((edgeNaming root).symm (edgeNaming root (.inr (original, side))))) = _
      rw [Equiv.symm_apply_apply]
      change (if split : SplitAt root original.val then
        state.1 (edgeNaming root (.inr (⟨original.val, split⟩, .bottom)))
        else state.1 (edgeNaming root (.inl ⟨original.val, split⟩))) = _
      rw [dite_eq_left original.property]
      cases side with
      | bottom => rfl
      | top => exact copies original
  · rfl

/-- Every actual target contact state with the native projected top tuple
recovers an original contact state with the original top tuple, and copying
it back recovers the complete target state pointwise. -/
theorem recover_contact_top {d : ℕ} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M)
    (state : Definition73AllEdgeRealAssociatedVariables d (incidence root))
    (boundary : originalTopReader (incidence_linePathWellFormed root path acyclic) state =
      topInput root top)
    (regular : ∀ atom : (incidence root).Atom,
      state ∈ (presentations root original atom).definition73RegularContactStateSet epsilon) :
    stateCopy root (stateRecover root state) = state ∧
      (originalTopReader path (stateRecover root state) = top) ∧
      ∀ atom : M.Atom, stateRecover root state ∈
        (original atom).definition73RegularContactStateSet epsilon := by
  let targetPath := incidence_linePathWellFormed root path acyclic
  have copies : ∀ edge : SplitBond root,
      state.1 (edgeNaming root (.inr (edge, .bottom))) =
        state.1 (edgeNaming root (.inr (edge, .top))) := by
    intro edge
    obtain ⟨upper, serial, oldLine⟩ := split_bottom_oSerial_top root path edge
    have bottom := targetPath.definition73EdgePhase_eq_of_regular_oSerialNext
      (presentations root original) epsilon state regular serial
    have upperValue := top_phase_of_boundary targetPath state _ boundary upper
    have topValue := top_phase_of_boundary targetPath state _ boundary
      ⟨edgeNaming root (.inr (edge, .top)), split_top_isTopEnd root path edge⟩
    change state.1 upper.val = top (lineOriginal root ((incidence root).lineOfEdge upper.val)) at upperValue
    change state.1 (edgeNaming root (.inr (edge, .top))) =
      top (lineOriginal root ((incidence root).lineOfEdge (edgeNaming root (.inr (edge, .top))))) at topValue
    rw [oldLine] at upperValue
    rw [lineOriginal_named] at topValue
    change state.1 (edgeNaming root (.inr (edge, .top))) = top (M.lineOfEdge edge.val) at topValue
    rw [← M.lineOfEdge_eq_of_sameMaximalOvSegment edge.property.2] at topValue
    exact bottom.trans (upperValue.trans topValue.symm)
  have recovered := copy_recover root state copies
  refine ⟨recovered, ?_, ?_⟩
  · funext line
    let edge := path.lineEnds.topEndOf line
    have copied := congrArg (fun value : Definition73AllEdgeRealAssociatedVariables d (incidence root) =>
      value.1 (topEndCopy root edge).val) recovered
    change phaseCopy root (stateRecover root state).1 (topEndCopy root edge).val = _ at copied
    have read := top_phase_of_boundary targetPath state _ boundary (topEndCopy root edge)
    change state.1 (topEndCopy root edge).val =
      top (lineOriginal root ((incidence root).lineOfEdge (edgeNaming root (.inl _)))) at read
    rw [lineOriginal_named] at read
    have originalCopy : phaseCopy root (stateRecover root state).1 (topEndCopy root edge).val =
        (stateRecover root state).1 edge.val := by
      change (stateRecover root state).1 (originalEdge root ((edgeNaming root).symm
        (edgeNaming root (.inl _)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    change (stateRecover root state).1 edge.val = top line
    rw [← originalCopy, copied, read]
    exact congrArg top (path.lineEnds.lineOfEdge_topEndOf line)
  · intro atom
    have contact := regular atom
    rw [← recovered] at contact
    have pairs := presentation_phasePairs root (original atom) (stateRecover root state).1
    simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
      Set.mem_ofPred_eq, presentations, stateCopy] at contact
    rw [pairs.1, pairs.2] at contact
    exact contact

/-- Copying an original contact state supplies exactly the native projected
top tuple on every actual target line, including newly split and empty lines. -/
theorem stateCopy_originalTop {d : ℕ} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (original atom).definition73RegularContactStateSet epsilon) :
    originalTopReader (incidence_linePathWellFormed root path acyclic) (stateCopy root state) =
      topInput root (originalTopReader path state) := by
  have topValue (edge : (incidence root).TopEnd) :
      phaseCopy root state.1 edge.val =
        originalTopReader path state (lineOriginal root ((incidence root).lineOfEdge edge.val)) := by
    rcases topEnd_classification root edge with ⟨old, copied⟩ | ⟨old, copied⟩
    · rw [← copied]
      change phaseCopy root state.1 (edgeNaming root (.inl _)) =
        originalTopReader path state (lineOriginal root ((incidence root).lineOfEdge
          (edgeNaming root (.inl _))))
      rw [phaseCopy, Equiv.symm_apply_apply, lineOriginal_named]
      exact top_phase_of_boundary path state _ rfl old
    · rw [copied]
      rw [phaseCopy, Equiv.symm_apply_apply, lineOriginal_named]
      change state.1 old.val = originalTopReader path state (M.lineOfEdge old.val)
      rw [← M.lineOfEdge_eq_of_sameMaximalOvSegment old.property.2]
      exact (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
        original epsilon state regular old.property.2).symm.trans
          (top_phase_of_boundary path state _ rfl root.val)
  funext line
  have value := topValue ((incidence_linePathWellFormed root path acyclic).lineEnds.topEndOf line)
  rw [(incidence_linePathWellFormed root path acyclic).lineEnds.lineOfEdge_topEndOf] at value
  exact value

end
end Boltzmann.Molecule.Section14RootSegment
