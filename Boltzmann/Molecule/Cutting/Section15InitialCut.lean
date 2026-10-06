module

public import Boltzmann.Molecule.Cutting.Section15GrowthCutPhaseCounts

/-!
# The first atom and singleton saturation in Proposition 15.1 case (1)

Locked source: arXiv:2408.07818v3, printed pages 185--186. The source
initial tree starts at a lowest atom and then follows its recorded one-bond
growth. The same degree-three partner test applies at its first atom, but
the partner initially has degree four in the full working molecule, so the
first cut is necessarily a singleton {4}. No alternative first-pair rule is
inserted. Under the explicit NoTwo structural condition a singleton has
empty X closure, allowing the existing saturated-prefix phase theorem to
apply to the rest of the exact same insertion order.

This is a full-working-carrier result. It does not strengthen or close the
printed Proposition-15.1 statement, which does not assume fullness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A singleton cannot activate a second atom when distinct attaching
bonds must reach distinct actual endpoints. The explicit NoTwo input is
not inferred from fullness or all-C alone. -/
theorem section15InitialCut_singleton_XZero_empty (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (n : M.Atom) :
    M.section15XZero orientation {n} = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m member
  obtain ⟨outside, two⟩ := (M.mem_section15XZero orientation {n} m).mp member
  obtain ⟨a, aIn, b, bIn, different, _, _⟩ :=
    (M.section15TwoBondsTo_iff_two_distinct_adjacent orientation allC noTwo outside).mp two
  exact different ((Finset.mem_singleton.mp aIn).trans (Finset.mem_singleton.mp bIn).symm)

/-- Every actual closure stage of the initial singleton is empty. -/
theorem section15InitialCut_singleton_XStage_empty (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (n : M.Atom) (q : ℕ) :
    M.section15XStage orientation {n} q = ∅ := by
  induction q with
  | zero => exact M.section15InitialCut_singleton_XZero_empty orientation allC noTwo n
  | succ q ih =>
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m member
      obtain ⟨outside, old | new⟩ := (M.mem_section15XStage_succ orientation {n} q m).mp member
      · rw [ih] at old
        exact Finset.notMem_empty _ old
      · rw [ih, Finset.empty_union] at new
        have active := (M.mem_section15XZero orientation {n} m).mpr ⟨outside, new⟩
        rw [M.section15InitialCut_singleton_XZero_empty orientation allC noTwo n] at active
        exact Finset.notMem_empty _ active

/-- The literal X union, not a separately supplied closure, is empty. -/
theorem section15InitialCut_singleton_X_empty (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (n : M.Atom) :
    M.section15X orientation {n} = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m member
  obtain ⟨q, atStage⟩ := (M.mem_section15X orientation {n} m).mp member
  rw [M.section15InitialCut_singleton_XStage_empty orientation allC noTwo n q] at atStage
  exact Finset.notMem_empty _ atStage

/-- The printed pairing test cannot fire before the initial singleton:
fullness gives degree four at the actual live partner, not degree three. -/
theorem section15InitialCut_first_action
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (full : M.IsFull) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (n m : M.Atom) :
    M.section15GrowthCutAction m n Finset.univ = .upperSingle n := by
  have degree : M.degreeIn Finset.univ m = 4 :=
    (M.degreeIn_univ_eq_degree path acyclic m).trans
      ((M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full m)
  unfold section15GrowthCutAction
  rw [ite_eq_right (by rintro ⟨_, _, three⟩; omega)]

/-- Exact source order: the lowest atom first, then its recorded one-bond
additions, with no relabeling or independent replacement execution. -/
theorem section15InitialCut_trace_eq
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (full : M.IsFull) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (n m : M.Atom) (added : List M.Atom) :
    M.section15GrowthCutPhase m Finset.univ (n :: added) =
      ((Finset.univ, .upperSingle n) ::
          (M.section15GrowthCutPhase m (Finset.univ \ {n}) added).1,
        (M.section15GrowthCutPhase m (Finset.univ \ {n}) added).2) := by
  rw [section15GrowthCutPhase, M.section15InitialCut_first_action path acyclic full top bottom]
  rfl

/-- The initial singleton is literally of degree four in the current
original full state. This is a shape statement, not physical badness. -/
theorem section15InitialCut_first_four
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (n : M.Atom) :
    M.PieceIsFour Finset.univ {n} :=
  M.pieceIsFour_of_degreeIn_eq_four path (M.isRegular_of_isCMolecule allC)
    ((M.degreeIn_univ_eq_degree path acyclic n).trans
      ((M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full n))

/-- The exact original terminal set in the active initial-tree branch is
the complement of A1 and its distinguished activation atom. -/
theorem Section15OneBondGrowth.initialCut_exact_remaining
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation {n} added A)
    (active : m ∈ M.section15XZero orientation A) :
    (M.section15GrowthCutPhase m Finset.univ (n :: added)).2 = Finset.univ \ insert m A := by
  have closed : M.section15X orientation {n} ∪ {n} = {n} := by
    rw [M.section15InitialCut_singleton_X_empty orientation allC noTwo n, Finset.empty_union]
  have saturated : M.Section15OneBondGrowth orientation
      (M.section15X orientation {n} ∪ {n}) added A := closed.symm ▸ growth
  have remaining := saturated.cutPhase_exact_remaining path acyclic allC full top bottom noTwo active
  rw [closed] at remaining
  rw [M.section15InitialCut_trace_eq path acyclic full top bottom]
  exact remaining

end
end Boltzmann.Molecule.RawIncidence
