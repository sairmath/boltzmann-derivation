module

public import Boltzmann.Molecule.Definition73AssembledAdmissibility
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Exact collision occurrences of the assembled regular C-trajectory

Locked source: arXiv:2408.07818v3, Definition 3.8(2), Remark 7.4(1),
and Proposition 7.5, printed pages 28 and 64--67.
The actual closed-window collision-occurrence carrier is equivalent to
the original atoms whose real event times lie in that closed window.
The source admissibility and exact discontinuity-set theorems supply
both directions of event existence; no correspondence is assumed.

The occurrence stores its nonnegative time, not an ordered collision
witness. Injectivity of the original real atom-time function proves that
its atom is unique. The inverse keeps that time literally unchanged.
Negative atom times are excluded rather than clamped, and time zero and
the horizon endpoint are retained, including when the horizon is zero.
Empty atom carriers and empty particle lines are not removed.

This is the event-carrier part of a future topological reduction, not a
maximal-piece correspondence, layer-band proof, prescribed governing
rule, physical-indicator equality, or Proposition 7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
variable (presentations : M.Definition73AtomBranchPresentationFamily)
variable {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d M)
variable (hC : M.IsCMolecule)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
variable (hinjective : Function.Injective state.2) (horizon : ℝ≥0)

/-- The exact actual occurrence-to-atom bijection, restricted only by the
original real event time belonging to the specified closed horizon. -/
def definition73AssembledCollisionOccurrenceEquiv :
    CollisionOccurrenceOn epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon ≃
      {atom : M.Atom // 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ)} := by
  have htimes :
      collisionTimes epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) =
        (fun query : ℝ≥0 ↦ (query : ℝ)) ⁻¹' Set.range state.2 := by
    rw [(hpath.admissibleTrajectory_definition73AssembledTrajectory_of_injectiveTimes
      labels presentations hepsilon state hC hregular horder hinjective).collisionTimes_eq]
    exact hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_eq_of_injectiveTimes
      labels presentations hepsilon state hC hregular horder hinjective
  have hexists (event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon) :
      ∃ atom : M.Atom, state.2 atom = (event.time : ℝ) := by
    have hevent : event.time ∈ collisionTimes epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) := event.collisionAt
    rw [htimes] at hevent
    exact hevent
  let atomFor := fun event ↦ Classical.choose (hexists event)
  have atomFor_time : ∀ event, state.2 (atomFor event) = (event.time : ℝ) :=
    fun event ↦ Classical.choose_spec (hexists event)
  refine
    { toFun := fun event ↦ ⟨atomFor event, ?_, ?_⟩
      invFun := fun atom ↦ ⟨⟨state.2 atom.1, atom.2.1⟩, ⟨bot_le, atom.2.2⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [atomFor_time]
    exact event.time.2
  · rw [atomFor_time]
    exact event.time_mem_window.2
  · change (⟨state.2 atom.1, atom.2.1⟩ : ℝ≥0) ∈ collisionTimes epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2)
    rw [htimes]
    exact ⟨atom.1, rfl⟩
  · intro event
    apply Subtype.ext
    apply Subtype.ext
    exact atomFor_time event
  · intro atom
    apply Subtype.ext
    apply hinjective
    exact atomFor_time _

/-- The inverse occurrence has the original atom time as an actual
nonnegative time, without any truncation or new endpoint convention. -/
theorem definition73AssembledCollisionOccurrenceEquiv_symm_time
    (atom : {atom : M.Atom // 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ)}) :
    ((hpath.definition73AssembledCollisionOccurrenceEquiv labels presentations
      hepsilon state hC hregular horder hinjective horizon).symm atom).time =
      (⟨state.2 atom.1, atom.2.1⟩ : ℝ≥0) := rfl

/-- The selected original atom has exactly the actual collision's real
time; uniqueness comes from the explicit event-time injectivity. -/
theorem definition73AssembledCollisionOccurrenceEquiv_time
    (event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon) :
    state.2 ((hpath.definition73AssembledCollisionOccurrenceEquiv labels presentations
      hepsilon state hC hregular horder hinjective horizon) event).1 =
      (event.time : ℝ) := by
  let equivalence := hpath.definition73AssembledCollisionOccurrenceEquiv labels presentations
    hepsilon state hC hregular horder hinjective horizon
  exact congrArg (fun occurrence : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon ↦
        (occurrence.time : ℝ))
    (equivalence.symm_apply_apply event)

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
