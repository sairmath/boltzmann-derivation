module

public import Boltzmann.Molecule.Cutting.Prop1218UpperSingleNormalize
public import Boltzmann.Molecule.Cutting.Prop1218UpperPairNormalize

/-!
# One original MAINUD upper choice followed by lower repair

For a selected degree-three/four upper atom, the presence of a marked lower
neighbour decides exactly the original pair versus singleton branch. Each
branch is followed by the constructed priority-respecting finite repair.
The chronological trace retains the selected atom and the literal prefix;
all costs and endpoints refer to that same original Run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual (3)--(5) semantics at a given chosen upper atom. Focus selection
and upper cleanup are separate steps of MAINUD. This relation records only
source branch conditions and the chronological lower repair execution. -/
inductive proposition1218UpperLowerCycle (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD) (p : M.Atom) :
    List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | single {rest : List (Finset M.Atom × Finset M.Atom)} {T : Finset M.Atom}
      (member : p ∈ U.upper)
      (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
      (degree : M.degreeIn U.state p = 3 ∨ M.degreeIn U.state p = 4)
      (noMarked : ∀ q ∈ U.lower, M.degreeIn U.state q = 3 →
        ¬ M.proposition1218OvAdjacentIn U.state p q)
      (tail : M.proposition1218LowerLayerRepairTrace hbond (U.state \ {p}) U.lower
        rest T (U.lower ∩ T)) :
      proposition1218UpperLowerCycle M hbond U p ((U.state, {p}) :: rest) T
  | pair {q : M.Atom} {rest : List (Finset M.Atom × Finset M.Atom)} {T : Finset M.Atom}
      (member : p ∈ U.upper)
      (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
      (degree : M.degreeIn U.state p = 3 ∨ M.degreeIn U.state p = 4)
      (lower : q ∈ U.lower) (three : M.degreeIn U.state q = 3)
      (near : M.proposition1218OvAdjacentIn U.state p q)
      (tail : M.proposition1218LowerLayerRepairTrace hbond (U.state \ {p, q}) (U.lower \ {q})
        rest T (U.lower ∩ T)) :
      proposition1218UpperLowerCycle M hbond U p
        ((if M.degreeIn U.state p = 3 then [(U.state, {p, q})]
          else [(U.state, {q}), (U.state \ {q}, {p})]) ++ rest) T

/-- Select the actual legal branch and construct its entire finite Run.
The source selected upper degree bounds its Four count and its exceptional
lower cost. Exactly that upper atom disappears; terminal lower properness
and all intermediate lower degrees are produced by the same execution. -/
theorem p1218_upper_lower_cycle_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p : M.Atom} (hp : p ∈ U.upper)
    (degree : M.degreeIn U.state p = 3 ∨ M.degreeIn U.state p = 4) :
    ∃ P : M.proposition1217Run, P.start = U.state ∧
      M.proposition1218UpperLowerCycle hbond U p P.steps P.remaining ∧
      M.proposition1218StageThreeOvProper hbond P.remaining (U.lower ∩ P.remaining) ∧
      M.proposition1218LowerLayerNearProper hbond U.state P.remaining (U.lower ∩ P.remaining) ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount ≤ (if M.degreeIn U.state p = 4 then 1 else 0) ∧
      (∀ sa ∈ P.steps, ∀ q ∈ U.lower ∩ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      U.lower.card ≤ (U.lower ∩ P.remaining).card +
        3 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          (if M.degreeIn U.state p = 4 then 1 else 0) ∧
      P.remaining \ U.lower = U.upper \ {p} ∧
      U.upper ∩ P.remaining = U.upper \ {p} ∧
      (U.upper ∩ P.remaining).card < U.upper.card := by
  classical
  by_cases marked : ∃ q ∈ U.lower, M.degreeIn U.state q = 3 ∧
      M.proposition1218OvAdjacentIn U.state p q
  · obtain ⟨q, hq, three, near⟩ := marked
    obtain ⟨H, N, P, _, hSteps, _, _, tail, start, steps, remaining, terminal, state,
      shapes, four, _, _, degrees, cost, outside, upper, smaller⟩ :=
      p1218_upper_pair_normalize_exists path acyclic regular noTwo proper noReverse none
        hp hq near degree three
    refine ⟨P, start, ?_, terminal, state, ?_, ?_, degrees, cost, outside, upper, smaller⟩
    · rw [steps, hSteps, remaining]
      exact .pair hp proper degree hq three near tail
    · intro sa member
      exact (shapes sa member).elim Or.inl (fun pair => Or.inr (Or.inr pair))
    · rw [four]
      exact Nat.zero_le _
  · have noMarked : ∀ q ∈ U.lower, M.degreeIn U.state q = 3 →
        ¬ M.proposition1218OvAdjacentIn U.state p q := by
      intro q hq three near
      exact marked ⟨q, hq, three, near⟩
    obtain ⟨N, P, _, tail, start, steps, remaining, terminal, state, shapes,
      four, _, _, degrees, cost, outside, upper, smaller⟩ :=
      p1218_upper_single_normalize_exists path acyclic regular noTwo proper noReverse none hp degree noMarked
    refine ⟨P, start, ?_, terminal, state, shapes, four.le, degrees, ?_, outside, upper, smaller⟩
    · rw [steps, remaining]
      exact .single hp proper degree noMarked tail
    · exact cost.trans (Nat.le_add_right _ _)

end Boltzmann.Molecule.RawIncidence
