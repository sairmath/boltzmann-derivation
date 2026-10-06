module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpRun

/-!
# Section 13.5: no exceptional shapes in the recorded UP outputs

Source: arXiv:2408.07818v3, Proposition 12.2(1), used by Stage 2 on
printed page 167. The single-step UP shape theorems are propagated along
the very trace replayed by `proposition1218UpCutSteps`. Empty phase
transitions are omitted; all surviving entries retain their actual state
and cut set. Thus the original tally has no `{33B}` or `{44}` outputs.

The hypotheses allow general C/O atoms. This proves only the UP finishing
part and does not assert a lower-layer 3COMPDN construction or its gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every actual output projected from this general UP trace excludes
both exceptional shapes. The evolving invariant and monotonicity condition
are derived at each step from those of the initial state. -/
theorem proposition1218_upCutSteps_noExceptional
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (trace : M.ToyUpRun st steps fin) :
    M.UpInvariant st → M.MonoProperty st →
      ∀ sa ∈ M.proposition1218UpCutSteps steps,
        ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
  classical
  induction trace with
  | nil st =>
      intro _ _ sa member
      simp only [proposition1218UpCutSteps, List.filter_nil, List.map_nil,
        List.not_mem_nil] at member
  | @cons st next fin A steps step tail ih =>
      intro inv mono sa member
      have later := ih (step.upInvariant inv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom step inv mono)
      by_cases empty : A = ∅
      · subst A
        rw [p1218_upCutSteps_cons_empty] at member
        exact later sa member
      · rw [p1218_upCutSteps_cons_nonempty st empty steps] at member
        rcases List.mem_cons.mp member with equal | member
        · subst sa
          have nonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
          exact ⟨M.upStep_not_pieceIsThirtyThreeB hpath hacyclic hreg htop hbottom
              hnoTwo step inv mono nonempty,
            M.upStep_not_pieceIsFortyFour hpath hacyclic hreg htop hbottom
              hnoTwo step inv mono nonempty⟩
        · exact later sa member

/-- Equality to the actual projected list transfers shape exclusion to
the original tally's own entries. -/
theorem proposition1218_upRun_tally_noExceptional
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (trace : M.ToyUpRun st steps fin) (inv : M.UpInvariant st)
    (mono : M.MonoProperty st) {T : M.proposition1217Tally}
    (recorded : T.steps = M.proposition1218UpCutSteps steps) :
    ∀ sa ∈ T.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
  rw [recorded]
  exact proposition1218_upCutSteps_noExceptional hpath hacyclic hreg htop hbottom
    hnoTwo trace inv mono

/-- The original `{33B}` and `{44}` counters vanish for the same replayed
tally, without replacing it by another UP execution. -/
theorem proposition1218_upRun_tally_exceptionalCounts_eq_zero
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (trace : M.ToyUpRun st steps fin) (inv : M.UpInvariant st)
    (mono : M.MonoProperty st) {T : M.proposition1217Tally}
    (recorded : T.steps = M.proposition1218UpCutSteps steps) :
    T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  have shapes := proposition1218_upRun_tally_noExceptional hpath hacyclic hreg htop
    hbottom hnoTwo trace inv mono recorded
  constructor
  · show List.countP _ T.steps = 0
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    exact (shapes sa member).1
  · show List.countP _ T.steps = 0
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    exact (shapes sa member).2

end Boltzmann.Molecule.RawIncidence
