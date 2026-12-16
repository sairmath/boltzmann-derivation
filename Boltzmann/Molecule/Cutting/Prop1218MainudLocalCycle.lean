module

public import Boltzmann.Molecule.Cutting.Prop1218MainudCleanupGeometry

/-!
# All actual degree branches of one MAINUD upper/lower cycle

The current upper MONO regions derive the selected degree internally.
A degree-two choice has no lower neighbour and gives the literal Two cut;
a degree-three/four choice runs the original upper branch and finite lower
repair. The same Run and algorithm trace carry all endpoint and cost facts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual local (3)--(5) execution, including its legitimate Two
singleton branch. Only source choices and actual lower traces are recorded. -/
inductive proposition1218MainudLocalCycle (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD) (p : M.Atom) :
    List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | two (member : p ∈ U.upper) (degree : M.degreeIn U.state p = 2)
      (noMarked : ∀ q ∈ U.lower, M.degreeIn U.state q = 3 →
        ¬ M.proposition1218OvAdjacentIn U.state p q) :
      proposition1218MainudLocalCycle M hbond U p [(U.state, {p})] (U.state \ {p})
  | repair {steps : List (Finset M.Atom × Finset M.Atom)} {T : Finset M.Atom}
      (cycle : M.proposition1218UpperLowerCycle hbond U p steps T) :
      proposition1218MainudLocalCycle M hbond U p steps T

/-- Actual MONO source geometry selects the degree branch and constructs
one finite original cycle. No selected-degree premise is needed. -/
theorem p1218_mainud_local_cycle_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state)
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    (proper : M.proposition1218StageThreeOvProper hbond current.state current.lower)
    (none : M.proposition1218SourceUpperTwoConnections current = ∅)
    {F : Finset M.Atom}
    (avoid : ∀ a ∈ F, a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    (noBottom : M.NoCBottomFixedEndIn current.state F)
    (noTop : M.NoCTopFixedEndIn current.state (current.upper \ F))
    {p : M.Atom} (hp : p ∈ current.upper) :
    ∃ P : M.proposition1217Run, P.start = current.state ∧
      M.proposition1218MainudLocalCycle hbond current p P.steps P.remaining ∧
      M.proposition1218StageThreeOvProper hbond P.remaining (current.lower ∩ P.remaining) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount ≤ (if M.degreeIn current.state p = 4 then 1 else 0) ∧
      (∀ sa ∈ P.steps, ∀ q ∈ current.lower ∩ sa.1,
        M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      current.lower.card ≤ (current.lower ∩ P.remaining).card +
        3 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          (if M.degreeIn current.state p = 4 then 1 else 0) ∧
      current.upper ∩ P.remaining = current.upper \ {p} ∧
      (current.upper ∩ P.remaining).card < current.upper.card := by
  classical
  have atLeast : 2 ≤ M.degreeIn current.state p := by
    by_cases inF : p ∈ F
    · exact M.opt1_two_le_degreeIn path acyclic regular top bottom
        (proposition1217_upper_subset_state current hp) inF noBottom
    · exact (p1218_noTop_carrier_degree_bounds path acyclic regular top bottom
        (Finset.sdiff_subset.trans (proposition1217_upper_subset_state current)) noTop
        (Finset.mem_sdiff.mpr ⟨hp, inF⟩)).1
  have sum := M.degreeIn_add_card_fixedPortsIn top bottom current.state p
  by_cases two : M.degreeIn current.state p = 2
  · obtain ⟨P, start, steps, remaining, shapes, four, count, _, lowerRemaining,
      terminal, upperRemaining, smaller⟩ := p1218_mainud_upper_two_run path acyclic regular noTwo
        top bottom source upper lower noReverse proper avoid noBottom noTop hp two
    refine ⟨P, start, ?_, ?_, ?_, ?_, ?_, ?_, upperRemaining, smaller⟩
    · rw [steps, remaining]
      apply proposition1218MainudLocalCycle.two hp two
      intro q hq _ near
      have bound := p1218_mainud_upper_lower_neighbour_degree_ge_three path acyclic regular noTwo
        top bottom source upper lower noReverse avoid noTop hp hq near
      omega
    · rwa [lowerRemaining]
    · intro sa member
      exact Or.inl (shapes sa member)
    · rw [four]
      exact Nat.zero_le _
    · intro sa member q alive
      rw [steps] at member
      have same := List.mem_singleton.mp member
      subst sa
      exact proper.2.1 q (Finset.mem_inter.mp alive).1
    · rw [lowerRemaining, count]
      omega
  · have degree : M.degreeIn current.state p = 3 ∨ M.degreeIn current.state p = 4 := by omega
    have currentNoReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b := by
      intro a ha b hb
      exact noReverse a (lower ha) b (upper hb)
    obtain ⟨P, start, trace, terminal, _, shapes, four, degrees, cost, _, upperRemaining, smaller⟩ :=
      p1218_upper_lower_cycle_exists path acyclic regular noTwo proper currentNoReverse none hp degree
    exact ⟨P, start, .repair trace, terminal, fun sa member => Or.inr (shapes sa member),
      four, degrees, cost, upperRemaining, smaller⟩

end Boltzmann.Molecule.RawIncidence
