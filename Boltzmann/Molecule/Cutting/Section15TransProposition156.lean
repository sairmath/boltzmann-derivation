module

public import Boltzmann.Molecule.Cutting.Section15TransCentralCount
public import Boltzmann.Molecule.Cutting.Section15TransFinalTerminal
public import Boltzmann.Molecule.Cutting.Section15TransExecution

/-!
# Proposition 15.6 counts on the full actual TRANSDN execution

Locked source: arXiv:2408.07818v3, printed page 182. The central replay,
free upper UP sweep and direct fixed-remainder DOWN sweep are the exact
existing actual executor. The final count is not a count of surrogate
pieces. All emitted and retained complete molecules keep their carrier.

Scope: the original incidence's `NoTwoOvSegments` remains an explicit
internal structural prerequisite; this file does not derive it from bare
paper admissibility, and does not classify it as a BFK/Alexander input.
No physical-goodness assertion or TRANSUP count assertion is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

private theorem result_transport_remainder {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).remainder = result.remainder := by
  subst T
  rfl

/-- The exact chosen central actual replay inherits no-two from its input,
by the already proved port/edge injections of every actual cut. -/
theorem Section15TransDnRun.actual_replay_remainder_noTwo
    (hC : M.IsCMolecule) {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    (M.section15TransDn_actual_replay hC run data wf map).remainder.incidence.NoTwoOvSegments := by
  unfold section15TransDn_actual_replay
  rw [result_transport_remainder]
  exact (M.section15CutMainActions_noTwo hC st.remaining data wf map _ noTwo).2

/-- A pointwise exclusion gives the literal count zero on the same list. -/
theorem section15ActualOutputCount_zero (P : RawIncidence → Prop) (outputs : List MoleculeData)
    (excluded : ∀ output ∈ outputs, ¬ P output.incidence) :
    section15ActualOutputCount P outputs = 0 := by
  unfold section15ActualOutputCount
  have empty : outputs.filter (fun output => decide (P output.incidence)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro output member
    obtain ⟨member, property⟩ := List.mem_filter.mp member
    exact excluded output member (of_decide_eq_true property)
  rw [empty]
  rfl

/-- Atomless residual molecules cannot contribute to any of the four
positive-atom shapes counted in Proposition 15.6. Their other data is not
discarded, nor are they declared elementary or physically good. -/
theorem section15Atomless_excludes_counted_shapes (M : RawIncidence)
    (atomless : M.atomCount = 0) :
    ¬ M.PieceIsFour Finset.univ Finset.univ ∧
    ¬ M.PieceIsThirtyThreeA Finset.univ Finset.univ ∧
    ¬ M.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
    ¬ M.PieceIsFortyFour Finset.univ Finset.univ := by
  have empty : (Finset.univ : Finset M.Atom).card = 0 := by
    simpa only [Finset.card_univ, Identity.card] using atomless
  have noFour : ¬ M.PieceIsFour Finset.univ Finset.univ := by
    intro shape
    have card := M.card_eq_one_of_pieceIsFour shape
    omega
  have noPair : ¬ M.PieceIsThirtyThree Finset.univ Finset.univ := by
    intro shape
    have card := M.card_eq_two_of_pieceIsThirtyThree shape
    omega
  refine ⟨noFour, fun shape => noPair shape.1, fun shape => noPair shape.1, ?_⟩
  intro shape
  have card := M.card_eq_two_of_pieceIsFortyFour shape
  omega

/-- Counting all retained complete pieces gives the same four/33A/33B/44
counts as the emitted output list. This does not erase the atomless inner
or final residuals and makes no empty-end or physical bad-count claim. -/
theorem Section15MacroSweepResult.retained_shape_counts
    (result : M.Section15MacroSweepResult ∅) :
    let retained := result.outputs ++ result.sweepRemainders ++ [result.remainder]
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) retained =
      section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) result.outputs ∧
    section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) retained =
      section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) result.outputs ∧
    section15ActualOutputCount (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) retained =
      section15ActualOutputCount (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) result.outputs ∧
    section15ActualOutputCount (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) retained =
      section15ActualOutputCount (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) result.outputs := by
  have atomless : ∀ output ∈ result.sweepRemainders ++ [result.remainder],
      output.incidence.atomCount = 0 := by
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact result.sweepRemaindersAtomless output member
    · have eq := List.mem_singleton.mp member
      subst output
      exact result.remainder_atomCount
  have excluded (output : MoleculeData) (member : output ∈ result.sweepRemainders ++ [result.remainder]) :=
    output.incidence.section15Atomless_excludes_counted_shapes (atomless output member)
  have four := section15ActualOutputCount_zero (fun R => R.PieceIsFour Finset.univ Finset.univ) _
    (fun output member => (excluded output member).1)
  have pairA := section15ActualOutputCount_zero (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) _
    (fun output member => (excluded output member).2.1)
  have pairB := section15ActualOutputCount_zero (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) _
    (fun output member => (excluded output member).2.2.1)
  have fortyFour := section15ActualOutputCount_zero (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) _
    (fun output member => (excluded output member).2.2.2)
  dsimp only
  rw [List.append_assoc]
  simp only [section15ActualOutputCount_append, four, pairA, pairB, fortyFour, Nat.add_zero, and_self]

/-- The printed counts, on actual complete outputs. A-type shape is not
identified here with the separate physical-good predicate. -/
structure Section15TransDnCounts (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (outputs : List MoleculeData) : Prop where
  elementary : ∀ output ∈ outputs,
    output.incidence.PieceIsElementary Finset.univ Finset.univ
  thirtyThreeB_eq_zero : section15ActualOutputCount
    (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) outputs = 0
  fortyFour_eq_zero : section15ActualOutputCount
    (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) outputs = 0
  four_eq_one : section15ActualOutputCount
    (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs = 1
  thirtyThreeA_lower_bound :
    ((M.section15XPlusZero orientation A).card : ℚ) / 2 -
      M.recollisionNumber orientation A - 1 ≤
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs : ℚ)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable

/-- All Proposition 15.6 TRANSDN counts hold on the full original actual
execution, conditional on the displayed no-two structural prerequisite.
The upper-component attachment is supplied by Proposition 15.4(1), not
assumed of the terminal outputs. -/
theorem section15TransDn_proposition156_of_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    {fin : data.incidence.Section15TransState}
    {steps : List (data.incidence.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransDnPrefixRun orientation A
      data.incidence.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    data.incidence.Section15TransDnCounts orientation A
      (data.section15TransDnExecutionFromPrefix wf allC w run exhausted).outputs := by
  let M := data.incidence
  let first := data.section15TransDn_initial_actual_replay wf allC run
  let upper := M.section15MacroSweeps allC fin.remaining first.remainder
    first.remainderWellFormed first.stateMap [(w.plus, .up)]
  let terminal := upper.finish allC .down
  have outputs : (data.section15TransDnExecutionFromPrefix wf allC w run exhausted).outputs =
      first.outputs ++ terminal.outputs := by
    unfold section15TransDnExecutionFromPrefix
    dsimp only
    erw [RawIncidence.Section15MacroSweepResult.finish_cast_outputs]
    rfl
  obtain ⟨central, four, pairs⟩ := data.section15TransDn_initial_actual_summary wf allC
    orientation full noTwo w nonempty connected run exhausted
  obtain ⟨anchor, invariant⟩ := run.fixedInvariant wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation
    (RawIncidence.section15Trans_initial_fixedInvariant w full)
  have terminalShapes := M.section15Trans_terminal_outputs wf.linePathWellFormed wf.parentAcyclic
    allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation wholeConnected w attached
    nonempty exhausted invariant.noTopPlus invariant.noBottomMinus
    first.remainder first.remainderWellFormed first.stateMap
    (run.actual_replay_remainder_noTwo allC data wf M.toyCutInitialStateMap noTwo)
  rw [outputs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro output member
    rcases List.mem_append.mp member with member | member
    · exact (central output member).1
    · exact (terminalShapes output member).1
  · apply RawIncidence.section15ActualOutputCount_zero
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (central output member).2.1
    · exact (terminalShapes output member).2.2.1
  · apply RawIncidence.section15ActualOutputCount_zero
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (central output member).2.2
    · exact (terminalShapes output member).2.2.2
  · rw [RawIncidence.section15ActualOutputCount_append, four,
      RawIncidence.section15ActualOutputCount_zero _ terminal.outputs
        (fun output member => (terminalShapes output member).2.1)]
  · rw [RawIncidence.section15ActualOutputCount_append, Nat.cast_add]
    exact le_trans pairs (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Normalization and terminating progress construct an actual complete
TRANSDN execution with all printed counts; no output list, endpoint count,
or terminal invariant is postulated. The no-two qualification is explicit. -/
theorem section15TransDn_exists_proposition156_of_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected) :
    ∃ steps fin,
      ∃ run : data.incidence.Section15TransDnPrefixRun orientation A
        data.incidence.section15InitialTransState steps fin,
      ∃ exhausted : A ∩ fin.remaining = ∅,
      steps.length ≤ 2 * data.incidence.atomCount + 1 ∧
      data.incidence.Section15TransDnCounts orientation A
        (data.section15TransDnExecutionFromPrefix wf allC
          (data.incidence.section15NormalizeTransversal w) run exhausted).outputs ∧
      (data.section15TransDnExecutionFromPrefix wf allC
        (data.incidence.section15NormalizeTransversal w) run exhausted).remainder.incidence.atomCount = 0 := by
  let normalized := data.incidence.section15NormalizeTransversal w
  obtain ⟨steps, fin, run, exhausted, length, _, _⟩ :=
    RawIncidence.section15TransDn_exists_complete_prefix wf.linePathWellFormed wf.parentAcyclic
      allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation normalized full
  exact ⟨steps, fin, run, exhausted, length,
    data.section15TransDn_proposition156_of_noTwo wf allC orientation full noTwo wholeConnected
      normalized (data.incidence.section15AttachedPlus_has_bond w) nonempty connected run exhausted,
    (data.section15TransDnExecutionFromPrefix wf allC normalized run exhausted).remainder_atomCount⟩

end
end Boltzmann.Molecule.MoleculeData
