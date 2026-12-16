module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionPrefix
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionReselect
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionFinish

/-!
# One complete current upper region cycle in the fixed original hull

A newly selected current two-mark region is exhausted by actual phases.
Its same original Run is followed by the actual current single-three
component finishing in the fixed original hull. Whole-component confinement
keeps every cut in that hull. The first anchor deletion gives strict descent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A source cycle consists of a current selected two-mark region, its
complete repeated phases and cleanup, then current component finishing. -/
inductive proposition1218StageFiveRegionCycleTrace (M : RawIncidence)
    (S₀ H : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | mk {S A : Finset M.Atom} {a : M.Atom} {P Q : M.proposition1217Run}
      (subset : S ⊆ S₀) (member : a ∈ H ∩ S)
      (region : A ⊆ M.proposition1218StageTwoLowerComponent S S a)
      (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
      (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
      (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2)
      (pStart : P.start = S)
      (phases : M.proposition1218StageFiveRegionTrace S A S P.steps P.remaining)
      (exhausted : A ∩ P.remaining = ∅)
      (terminal : ∀ b ∈ P.remaining, M.degreeIn P.remaining b ≠ 2)
      (qStart : Q.start = P.remaining)
      (singles : M.proposition1218StageFiveSingleComponentsTrace S₀ H
        P.remaining Q.steps Q.remaining) :
      proposition1218StageFiveRegionCycleTrace M S₀ H S (P.steps ++ Q.steps) Q.remaining

/-- Execute a complete current region cycle without a supplied run. The
original hull stays fixed and all choices use the actual whole state. -/
theorem proposition1218_stageFive_region_cycle_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (S₀ X S : Finset M.Atom) (subset : S ⊆ S₀)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2)
    {a : M.Atom} {A : Finset M.Atom}
    (member : a ∈ M.proposition1218StageTwoComponentHull S₀ S₀ X ∩ S)
    (region : A ⊆ M.proposition1218StageTwoLowerComponent S S a)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2) :
    let H := M.proposition1218StageTwoComponentHull S₀ S₀ X
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining ⊆ S ∧ R.remaining.card < S.card ∧ A ∩ R.remaining = ∅ ∧
      M.proposition1218StageFiveRegionCycleTrace S₀ H S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ H) ∧ R.remaining \ H = S \ H ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ b ∈ R.remaining, M.degreeIn R.remaining b ≠ 2) ∧
      M.proposition1218StageTwoNoSingleComponents R.remaining R.remaining H ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let H := M.proposition1218StageTwoComponentHull S₀ S₀ X
  have inside : A ⊆ S := region.trans (p1218_lowerComponent_subset S S a)
  have nonempty : (A ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty := by
    apply Finset.card_pos.mp
    rw [marks]
    decide
  obtain ⟨P, pStart, phases, pSubset, pSmaller, exhausted, pNoTop, pTerminal,
    pShapes, _, _⟩ := proposition1218_stageFive_region_prefix_exists path acyclic regular top bottom
      noTwo inside noTop terminal connected closed nonempty
  obtain ⟨componentCuts, _, _⟩ := p1218_stageFive_regionTrace_component_local path
    region terminal phases Finset.sdiff_subset
  have inH : M.proposition1218StageTwoLowerComponent S S a ⊆ H :=
    p1218_stageFive_currentComponent_subset_hull subset (Finset.mem_inter.mp member).1
  obtain ⟨Q, qStart, qSubset, singles, qCuts, _, qNoTop, qTerminal, qNoSingle,
    qShapes, _, _⟩ := proposition1218_stageFive_single_components_exists path acyclic regular
      top bottom noTwo S₀ X P.remaining (pSubset.trans subset) pNoTop pTerminal
  let R := P.appendRun Q qStart
  have rest : R.remaining = Q.remaining := P.appendRun_remaining Q qStart
  have allCuts : ∀ sa ∈ R.steps, sa.2 ⊆ H := by
    intro sa entry
    change sa ∈ P.steps ++ Q.steps at entry
    rcases List.mem_append.mp entry with entry | entry
    · exact (componentCuts sa entry).trans inH
    · exact qCuts sa entry
  have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa entry
    change sa ∈ P.steps ++ Q.steps at entry
    rcases List.mem_append.mp entry with entry | entry
    · exact pShapes sa entry
    · exact qShapes sa entry
  refine ⟨R, pStart, ?_, ?_, ?_, ?_, allCuts, ?_, ?_, ?_, ?_, allShapes,
    p1218_phase_run_counts R allShapes⟩
  · rw [rest]
    exact qSubset.trans pSubset
  · rw [rest]
    exact lt_of_le_of_lt (Finset.card_le_card qSubset) pSmaller
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b kept
    have bad := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp kept).1, qSubset (rest ▸ (Finset.mem_inter.mp kept).2)⟩
    rw [exhausted] at bad
    exact Finset.notMem_empty b bad
  · rw [rest]
    exact .mk subset member region connected closed marks pStart phases exhausted pTerminal qStart singles
  · exact (p1218_remaining_outside H R.start R.steps allCuts).trans
      (congrArg (fun T => T \ H) pStart)
  · simpa only [rest] using qNoTop
  · simpa only [rest] using qTerminal
  · simpa only [rest] using qNoSingle

end Boltzmann.Molecule.RawIncidence
