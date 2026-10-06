module

public import Boltzmann.Molecule.Cutting.Prop132UpperLoop
public import Boltzmann.Molecule.Cutting.Prop132LowerDown

/-!
# Complete original 2CONNUP after its crowded preprocessing

The fixed original connection labels drive the entire upper loop. The
actual remaining whole state lies inside the original lower layer, so the
original connecting-bond condition supplies a zero-Four DOWN completion.
The same final tally retains the whole upper prefix and all its 33A gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Complete Definition13.1(3)--(5) after any actual canonical preprocessing
remainder with its literal original lower carrier. No final count or
terminal execution is assumed; the original connection set stays fixed. -/
theorem p132_postprocessing_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (source current : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond current)
    (lower : current.lower = source.lower ∩ current.state)
    (connected : ∀ c : M.BondComponent source.lower,
      M.r106IsFullIn source.state (M.componentOfClass source.lower c) →
      (M.udIntactBondsBetween hbond source.state (M.componentOfClass source.lower c) source.upper).Nonempty) :
    ∃ (H L : M.proposition1217Run) (V : M.proposition1217UD)
        (fin : DownState M) (t p : ℕ) (T : M.proposition1217Tally),
      H.start = current.state ∧ H.remaining = V.state ∧
      M.proposition132UpperLoopTrace source current H.steps V ∧
      V.state ⊆ current.state ∧ V.upper = current.upper ∩ V.state ∧ V.lower = current.lower ∩ V.state ∧
      V.upper = ∅ ∧ M.proposition1217IsCanonicalUD hbond V ∧
      M.DownCountedRun (⟨V.state, ∅, ∅⟩ : DownState M) fin t 0 p ∧ fin.remaining = ∅ ∧
      L.start = V.state ∧ L.remaining = ∅ ∧ L.fourCount = 0 ∧
      T.start = current.state ∧ T.steps = H.steps ++ L.steps ∧
      T.steps.take H.steps.length = H.steps ∧ T.fourCount = H.fourCount ∧
      T.fourCount ≤ M.proposition1217FullComponentNumber current ∧
      H.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  obtain ⟨H, V, hStart, hEnd, trace, subset, upper, lowerFinal, empty, finalCanonical, hShapes, hFour⟩ :=
    p132_upper_loop_noExceptional path acyclic regular noTwo top bottom source current canonical lower
  have stateLower : V.state = V.lower := by
    simpa only [empty, Finset.empty_union] using V.union_eq.symm
  have inside : V.state ⊆ source.lower := by
    intro a member
    have memberLower : a ∈ V.lower := stateLower ▸ member
    rw [lowerFinal, lower] at memberLower
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp memberLower).1).1
  have noBottom : M.NoCBottomFixedEndIn V.state V.state := by
    rw [stateLower]
    simpa only [stateLower] using finalCanonical.2.2
  obtain ⟨fin, t, p, L, down, downEmpty, lStart, lEnd, lFour, lShapes⟩ :=
    p132_lower_down_exists path acyclic regular noTwo top bottom connected V.state inside noBottom
  have middle : L.start = H.remaining := lStart.trans hEnd.symm
  let R := H.appendRun L middle
  let T : M.proposition1217Tally :=
    { toproposition1217Run := R
      complete := (H.appendRun_remaining L middle).trans lEnd }
  have sameFour : T.fourCount = H.fourCount := by
    change (H.appendRun L middle).fourCount = H.fourCount
    rw [proposition1217Run.appendRun_fourCount, lFour, Nat.add_zero]
  have excluded : ∀ sa ∈ T.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member
    change sa ∈ H.steps ++ L.steps at member
    exact (List.mem_append.mp member).elim (hShapes sa) (lShapes sa)
  refine ⟨H, L, V, fin, t, p, T, hStart, hEnd, trace, subset, upper, lowerFinal,
    empty, finalCanonical, down, downEmpty, lStart, lEnd, lFour, hStart, rfl, ?_, sameFour,
    sameFour ▸ hFour, ?_, ?_, ?_⟩
  · change (H.steps ++ L.steps).take H.steps.length = H.steps
    simp
  · change List.countP _ H.steps ≤ List.countP _ (H.steps ++ L.steps)
    rw [List.countP_append]
    exact Nat.le_add_right _ _
  · change List.countP _ T.steps = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).1
  · change List.countP _ T.steps = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).2

end Boltzmann.Molecule.RawIncidence
