module

public import Boltzmann.Molecule.Cutting.Prop132CrowdedRun

/-!
# Definition 13.1(1)--(2): original-threshold preprocessing and cleanup

Use exactly A = 32*upsilon(d)^(-2), then perform the prescribed degree-two
cleanup on the same terminal state. The original runs concatenate at their
proved common state; cleanup contributes no Four. The final partition is
canonical and its full-upper count is no larger than the source count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem cutSteps_singletons (S : Finset M.Atom) (actions : List (M.Edge × M.Atom)) :
    ∀ sa ∈ M.proposition132CrowdedCutSteps S actions, ∃ n : M.Atom, sa.2 = {n} := by
  induction actions generalizing S with
  | nil => simp [proposition132CrowdedCutSteps]
  | cons action tail ih =>
      intro sa member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨action.2, rfl⟩
      · exact ih (S \ {action.2}) sa member

/-- One original execution of the first two operations in full 2CONNUP,
including both actual traces, the same chronological elementary run, the
canonical output and the unchanged exact threshold on every intact segment. -/
theorem p132_preprocessing_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U) (d : ℕ) :
    ∃ (actions : List (M.Edge × M.Atom)) (cuts : List M.Atom)
        (R Q P : M.proposition1217Run) (W V : M.proposition1217UD),
      M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections U)
        (32 * ((upsilon d)⁻¹) ^ 2) U.state actions W.state ∧
      R.start = U.state ∧ R.remaining = W.state ∧
      R.steps = M.proposition132CrowdedCutSteps U.state actions ∧
      M.Section15MaintrDegreeTwoRun W.state W.state cuts V.state ∧
      Q.start = W.state ∧ Q.remaining = V.state ∧ Q.fourCount = 0 ∧
      (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2) ∧
      P.start = U.state ∧ P.remaining = V.state ∧ P.steps = R.steps ++ Q.steps ∧
      P.fourCount = R.fourCount ∧ P.fourCount ≤ actions.length ∧
      actions.length ≤ (M.proposition132LowerTwoConnections U).card ∧
      (∀ sa ∈ P.steps, ∃ n : M.Atom, sa.2 = {n}) ∧
      V.state ⊆ U.state ∧ V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1217FullComponentNumber V ≤ M.proposition1217FullComponentNumber U ∧
      (∀ e : M.Edge, M.SegmentIntact V.state e →
        (((M.proposition132LowerTwoConnections U) ∩ M.segmentAtoms e).card : ℝ) <
          32 * ((upsilon d)⁻¹) ^ 2) := by
  classical
  have uPositive := upsilon_pos d
  have positive : (0 : ℝ) < 32 * ((upsilon d)⁻¹) ^ 2 := by positivity
  obtain ⟨actions, R, W, trace, rStart, rEnd, rSteps, wState, wUpper, wLower, inv,
      terminal, four, length⟩ :=
    p132_crowded_original_run_exists path acyclic regular top bottom noTwo U
      (proposition1218StageOneInvariant_of_canonical canonical) _ positive
  obtain ⟨cuts, V, cleanup, _vState, upper, lower, finalCanonical, _nodup, _cutLength⟩ :=
    proposition1218_stageOneCleanup_exists_canonical path acyclic regular top bottom W inv
  obtain ⟨Q, qStart, qEnd, _qLength, qFour, qTwo⟩ :=
    proposition1218_degreeTwoRun_to_run path acyclic regular top bottom W inv cleanup
  have middle : Q.start = R.remaining := qStart.trans rEnd.symm
  let P := R.appendRun Q middle
  have pFour : P.fourCount = R.fourCount := by
    rw [proposition1217Run.appendRun_fourCount, qFour, Nat.add_zero]
  have inside : V.state ⊆ W.state := cleanup.remaining_subset
  have wInside : W.state ⊆ U.state := by rw [wState]; exact Finset.sdiff_subset
  have restrict (X : Finset M.Atom) : (X ∩ W.state) ∩ V.state = X ∩ V.state := by
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, inside h.2⟩, h.2⟩⟩
  have vUpper : V.upper = U.upper ∩ V.state := by rw [upper, wUpper, restrict]
  have vLower : V.lower = U.lower ∩ V.state := by rw [lower, wLower, restrict]
  refine ⟨actions, cuts, R, Q, P, W, V, trace, rStart, rEnd, rSteps,
    cleanup, qStart, qEnd, qFour, qTwo, rStart,
    (R.appendRun_remaining Q middle).trans qEnd, rfl, pFour,
    pFour ▸ four, length, ?_, inside.trans wInside, vUpper, vLower, finalCanonical,
    proposition1217FullComponentNumber_mono_cut path regular top bottom U V
      (inside.trans wInside) vUpper,
    fun e intact => terminal e (intact.mono inside)⟩
  intro sa member
  rcases List.mem_append.mp member with first | second
  · exact cutSteps_singletons U.state actions sa (rSteps ▸ first)
  · obtain ⟨n, singleton, _⟩ := qTwo sa second
    exact ⟨n, singleton⟩

end Boltzmann.Molecule.RawIncidence
