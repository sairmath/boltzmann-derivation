module

public import Boltzmann.Molecule.Section14RootSegmentPhases
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# The original fixed root supplies every new fixed parameter in Point 4

On the original regular-contact support, each edge in the root ov-segment
has the original root phase. Hence every fixed end of the actual split
reads that same original phase. This is then proved on EACH actual retained
fixed-top source fiber using its own contact and readback theorems, with
no restriction of an unrelated almost-everywhere statement. The output
contact equations are also literal consequences of the same-port map.
These support/anchor statements do not by themselves equate the kernels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration FixedTopContactSupport
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

private theorem fixed_original_same
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (edge : Definition73FixedEdge (incidence root)) :
    M.SameMaximalOvSegment root.1.1 (originalEdge root ((edgeNaming root).symm edge.val)) := by
  rcases edge with ⟨edge, fixed⟩
  have form : (raw root).edgeForm edge = .nonemptyEnd .fixed :=
    ((incidence root).mem_fixedEndEdges edge).mp fixed
  obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
  · rw [raw_edgeForm_named] at form
    rw [Equiv.symm_apply_apply]
    change M.SameMaximalOvSegment root.1.1 original.val
    rw [uniqueFixed original.val form]
    exact M.sameMaximalOvSegment_refl _
  · rw [Equiv.symm_apply_apply]
    exact original.property.2

/-- Every copied fixed parameter equals the root on original contact states. -/
theorem fixed_phaseCopy_eq_root {d : ℕ} (path : M.LinePathWellFormed)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (original atom).definition73RegularContactStateSet epsilon)
    (edge : Definition73FixedEdge (incidence root)) :
    phaseCopy root state.1 edge.val = state.1 root.1.1 :=
  (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment original epsilon state regular
    (fixed_original_same root uniqueFixed edge)).symm

/-- The actual target retains all original ordered contact equations. -/
theorem stateCopy_regularContact {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (original atom).definition73RegularContactStateSet epsilon) :
    ∀ atom : (incidence root).Atom, stateCopy root state ∈
      (presentations root original atom).definition73RegularContactStateSet epsilon := by
  intro atom
  have pairs := presentation_phasePairs root (original atom) state.1
  have contact := regular atom
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq] at contact ⊢
  simp only [presentations, stateCopy]
  rw [pairs.1, pairs.2]
  exact contact

/-- Every supplied original fixed-root fiber supplies ALL new fixed values
and all target contact equations simultaneously; no new measure is defined. -/
theorem ae_retained_fixedCopies {d : ℕ} (originalSchedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d M) :
    ∀ᵐ state ∂retainedFixedTopKernel originalSchedule path original epsilon fixed,
      (∀ edge : Definition73FixedEdge (incidence root),
        (stateCopy root state).1 edge.val = fixed root) ∧
      (∀ atom : (incidence root).Atom, stateCopy root state ∈
        (presentations root original atom).definition73RegularContactStateSet epsilon) := by
  filter_upwards [retainedFixedTopKernel_ae_contact originalSchedule path original positive fixed,
    retainedFixedTopKernel_ae_readback originalSchedule path original epsilon fixed] with state contact readback
  refine ⟨?_, stateCopy_regularContact root original epsilon state contact⟩
  intro edge
  exact (fixed_phaseCopy_eq_root root path uniqueFixed original epsilon state contact edge).trans
    (congrFun readback root)

end
end Boltzmann.Molecule.Section14RootSegment
