module

public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesCrossing
public import Boltzmann.Molecule.Section15ActivationEndpoints

/-!
# Source-identified scale cases on the actual Section 15 growth chain

Source: arXiv:2408.07818v3, pages177 and185–186, Proposition15.1 and
its Figure68 construction. The source two-distinct-target closure is used
literally; all-C and NoTwo explicitly justify its equality with the original
bond-preserving construction. No physical derivation of NoTwo is asserted.

The final wrapper starts at an actually lowest atom, constructs the actual
initial tree and full original chain, and locates an actual first-crossing
entry or proves that the chain has at least D entries. The gamma wrapper
uses the printed rank lower bound, not the size bound. This is only the
graph-case selection, not the cutting/splitting or good/bad conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- A first crossing with original indexed carriers, literal source closure,
actual ordered one-bond additions, and the unchanged /20 and /40 bounds. -/
def Section15FinalGrowthSourceCrossing (h : M.BondOrientationWellFormed)
    (d : ℕ) (A : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)) : Prop :=
  ∃ (i : ℕ) (hi : i < steps.length),
    section15FinalGrowthBase A steps i = steps[i].1 ∧
    section15FinalGrowthBase A steps (i + 1) = steps[i].2.1 ∧
    (∀ j ≤ i, M.recollisionNumber h (section15FinalGrowthBase A steps j) <
      (section15FinalScale d j : ℤ)) ∧
    steps[i].1.Nonempty ∧ M.Section15IsTransversal steps[i].1 ∧
    (M.bondSimpleGraph steps[i].1).Preconnected ∧
    M.section15SourceXZero steps[i].1 ≠ ∅ ∧
    M.Section15OneBondGrowth h (M.section15SourceX steps[i].1 ∪ steps[i].1)
      steps[i].2.2 steps[i].2.1 ∧
    M.recollisionNumber h steps[i].1 < (section15FinalScale d i : ℤ) ∧
    (section15FinalScale d (i + 1) : ℤ) ≤ M.recollisionNumber h steps[i].2.1 ∧
    M.recollisionNumber h steps[i].2.1 =
      M.recollisionNumber h (steps[i].1 ∪ M.section15SourceX steps[i].1) ∧
    M.recollisionNumber h steps[i].2.1 ≤ M.recollisionNumber h steps[i].1 +
      10 * ((M.section15SourceX steps[i].1).card : ℤ) ∧
    (section15FinalScale d (i + 1) : ℝ) / 20 ≤ (M.section15SourceX steps[i].1).card ∧
    ∃ w : M.Section15TransversalWitness steps[i].1,
      M.section15XPlus h steps[i].1 = M.section15SourceX steps[i].1 ∩ w.plus ∧
      M.section15XMinus h steps[i].1 = M.section15SourceX steps[i].1 ∩ w.minus ∧
      ((section15FinalScale d (i + 1) : ℝ) / 40 ≤ (M.section15XPlus h steps[i].1).card ∨
        (section15FinalScale d (i + 1) : ℝ) / 40 ≤ (M.section15XMinus h steps[i].1).card)

theorem Section15ClosureGrowth.long_or_source_crossing
    {h : M.BondOrientationWellFormed} (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    {A : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps Finset.univ)
    (nonempty : A.Nonempty) (connected : (M.bondSimpleGraph A).Preconnected)
    (transversal : M.Section15IsTransversal A)
    (initialRank : M.recollisionNumber h A = 0)
    (d : ℕ) (dimension : 2 ≤ d)
    (wholeRank : (section15FinalScale d (section15FinalD d - 1) : ℤ) ≤
      M.recollisionNumber h Finset.univ) :
    section15FinalD d ≤ steps.length ∨ M.Section15FinalGrowthSourceCrossing h d A steps := by
  rcases chain.long_or_first_crossing acyclic top bottom nonempty connected transversal
      initialRank d dimension wholeRank with long | crossing
  · exact Or.inl long
  right
  obtain ⟨i, hi, before, after, previous, small, large, rank, size, side⟩ := crossing
  have member := List.getElem_mem hi
  have spec := chain.entry_spec steps[i] member
  have geometry := chain.entry_geometry acyclic top bottom nonempty connected transversal steps[i] member
  have source := M.section15SourceX_eq h allC noTwo steps[i].1
  have sourceZero := M.section15SourceXZero_eq h allC noTwo steps[i].1
  obtain ⟨w⟩ := geometry.2.1
  have oriented := M.section15X_oriented_eq h top bottom w
  refine ⟨i, hi, before, after, previous, geometry.1, ⟨w⟩, geometry.2.2.1, ?_, ?_,
    small, large, ?_, ?_, ?_, w, ?_, ?_, side⟩
  · simpa only [sourceZero] using spec.1
  · simpa only [source] using spec.2.1
  · simpa only [source] using rank
  · simpa only [source] using geometry.2.2.2.2.2.2
  · simpa only [source] using size
  · simpa only [source] using oriented.1
  · simpa only [source] using oriented.2

/-- The entire original construction together with its actual scale case.
The initial atom and all additions are witnessed, not supplied conclusions. -/
def Section15FinalGrowthSourceConstruction (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (d : ℕ) : Prop :=
  ∃ (n : M.Atom) (added : List M.Atom) (A : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)),
    M.IsLowestIn Finset.univ n ∧ M.Section15OneBondGrowth h {n} added A ∧
    A.Nonempty ∧ M.Section15IsTransversal A ∧
    (M.bondSimpleGraph A).Preconnected ∧ M.recollisionNumber h A = 0 ∧
    M.Section15ClosureGrowth h A steps Finset.univ ∧
    added.length + steps.length + 1 ≤ M.atomCount ∧
    (section15FinalD d ≤ steps.length ∨ M.Section15FinalGrowthSourceCrossing h d A steps)

theorem section15FinalGrowth_exists_source_cases (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty)
    (d : ℕ) (dimension : 2 ≤ d)
    (wholeRank : (section15FinalScale d (section15FinalD d - 1) : ℤ) ≤
      M.recollisionNumber h Finset.univ) :
    M.Section15FinalGrowthSourceConstruction h d := by
  obtain ⟨n, added, A, steps, lowest, initial, ne, trans, conn, rank, chain, length⟩ :=
    M.section15_exists_initial_tree_and_growth_chain h acyclic top bottom connected nonempty
  exact ⟨n, added, A, steps, lowest, initial, ne, trans, conn, rank, chain, length,
    chain.long_or_source_crossing acyclic top bottom allC noTwo ne conn trans rank d dimension wholeRank⟩

/-- The printed rank window and chosen gamma imply the required whole-rank
threshold. The upper bound is retained as source qualification but is not
needed for this graph-case selection; no size-to-rank implication is used. -/
theorem section15FinalGrowth_source_cases_of_gamma (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty)
    (d gamma : ℕ) (dimension : 2 ≤ d)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < gamma)
    (rankWindow : (gamma : ℤ) < M.recollisionNumber h Finset.univ ∧
      M.recollisionNumber h Finset.univ ≤ 2 * (gamma : ℤ)) :
    M.Section15FinalGrowthSourceConstruction h d := by
  have positive : 1 ≤ section15FinalD d := by
    have base := section15FinalD_base_le d dimension
    omega
  have product : section15FinalScale d (section15FinalD d - 1) ≤
      section15FinalD d * section15FinalScale d (section15FinalD d - 1) := by
    nlinarith
  apply M.section15FinalGrowth_exists_source_cases h acyclic top bottom allC noTwo
    connected nonempty d dimension
  omega

end
end Boltzmann.Molecule.RawIncidence
