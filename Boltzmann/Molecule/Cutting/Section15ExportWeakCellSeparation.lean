module

public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodness
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreShapes
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSeparation

/-!
# Section 15 exports: the (9.23) gaps of the MAINTR `{33B}` pieces on the weak cell

Locked arXiv:2408.07818v3: Definition 15.9(2)–(4) and Proposition 15.10(2)
(printed pp. 184–185: after Definition 15.9(2) the set `A` "contains no weakly
degenerate atoms or atom pairs", so "all {33B} molecules are good"); the lower
gaps (9.23) of Proposition 9.3(2) (printed pp. 78–82).

Definition 9.4(3c) asks one pair of distinct edges for one atom of a `{33B}`
piece to have far velocities. The Section 9.2 per-leaf chain reads the full
(9.23) instead, `SeparatedAt`: the clock gap of the two atoms and the velocity
gap of every two distinct edges at each of the two atoms, all at least
`ε ^ υ`. On the Section 15 weak cell this full form holds for every piece in
the unmarked base `A \ marks`. Every unmarked atom has the velocity gap for
every pair of its ports (`section15WeakCell_unmarked_velocity`), and every
bond-adjacent pair with an unmarked atom has the clock gap
(`section15WeakCell_unmarked_time`). These are the source-level facts of the
Stage-4 provenance of (9.23).

* `section15WeakCell_separatedAt_of_thirtyThree` (probe (b) of the B6.5b
  study): `SeparatedAt` at the two atoms of any `{33}` piece, A or B, inside
  the unmarked base, at every point of the weak cell.
  `section15WeakCell_separatedAt` is the `{33B}` case.
* `Section15MaintrCoreRun.separatedAt`: the same at every `{33B}` refinement
  entry of a MAINTRUP core run whose start avoids the marks, from
  `Section15MaintrCoreRun.thirtyThreeB_unmarked`.
* `section15MaintrDnCoreRun_separatedAt`: the same for a MAINTRDN core run,
  read on the reversed-control refinement list with the original shapes, as in
  `section15MaintrDnCoreRun_original_refinement_shapes`.
* `MoleculeData.section15MaintrUpCore_entry_separatedAt` (probe (c)) and
  `MoleculeData.section15MaintrDnCore_entry_separatedAt`: the actual MAINTRUP
  and MAINTRDN cores after the literal preprocessing and componentwise
  SELECT2 prefix, with the physical weak marks. No goodness, reader or output
  premise occurs.

Nonclaims: everything here is stated on the original incidence and the
original weak cell. The transport to the actual cut outputs through their
composed readers is not treated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

open MixedFixedRootComposition.ThirtyThreeB

variable {M : RawIncidence}

/-- `ε ^ υ` is the threshold `initialLinkFarFactor` of the weak-cell tests. -/
theorem section15Export_farFactor_eq (d : ℕ) (epsilon : ℝ) :
    epsilon ^ RawIncidence.upsilon d = initialLinkFarFactor d epsilon :=
  rfl

/-- **The full (9.23) gaps of a `{33}` piece in the unmarked base**: at every
point of the weak cell, the two atoms of a `{33}` piece (A or B) inside
`A \ marks` have the clock gap, and each has the velocity gap of any two
distinct edges at it. -/
theorem section15WeakCell_separatedAt_of_thirtyThree
    (orientation : M.BondOrientationWellFormed) (path : M.LinePathWellFormed)
    (allC : M.IsCMolecule) {A : Finset M.Atom} {d : ℕ} {epsilon : ℝ}
    {profile : M.Section15WeakTest orientation A → Bool}
    {S B : Finset M.Atom} (shape : M.PieceIsThirtyThree S B)
    (inside : B ⊆ A \ M.section15WeakMarks orientation profile)
    {x y : M.Atom} (carrier : B = {x, y})
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (hz : z ∈ M.section15WeakCell orientation d epsilon profile) :
    SeparatedAt M d epsilon x y z := by
  obtain ⟨m, n, different, carrier', bond, _, _⟩ := shape
  have adjacent : M.BondAdjacent m n := M.section15_pieceBondBetween_bondAdjacent path allC bond
  have hx : x ∈ B := by rw [carrier]; exact Finset.mem_insert_self x {y}
  have hy : y ∈ B := by
    rw [carrier]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hxA := Finset.mem_sdiff.mp (inside hx)
  have hyA := Finset.mem_sdiff.mp (inside hy)
  have pair : ({x, y} : Finset M.Atom) = {m, n} := carrier.symm.trans carrier'
  have xmn : x = m ∨ x = n := by
    have mem : x ∈ ({m, n} : Finset M.Atom) := by
      rw [← pair]; exact Finset.mem_insert_self x {y}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have ymn : y = m ∨ y = n := by
    have mem : y ∈ ({m, n} : Finset M.Atom) := by
      rw [← pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have mxy : m = x ∨ m = y := by
    have mem : m ∈ ({x, y} : Finset M.Atom) := by
      rw [pair]; exact Finset.mem_insert_self m {n}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have nxy : n = x ∨ n = y := by
    have mem : n ∈ ({x, y} : Finset M.Atom) := by
      rw [pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have adjacentSymm : M.BondAdjacent n m := by
    rcases adjacent with h | h
    · exact Or.inr h
    · exact Or.inl h
  have xyAdjacent : M.BondAdjacent x y := by
    rcases xmn with rfl | rfl <;> rcases ymn with rfl | rfl
    · exact absurd (nxy.elim id id) different.symm
    · exact adjacent
    · exact adjacentSymm
    · exact absurd (mxy.elim id id) different
  refine ⟨?_, ?_⟩
  · rw [section15Export_farFactor_eq]
    exact (M.section15WeakCell_unmarked_time orientation hxA.1 hyA.1 hxA.2 xyAdjacent hz).le
  · intro atom which edge edge' distinct incident incident'
    obtain ⟨side, hside⟩ := incident
    obtain ⟨side', hside'⟩ := incident'
    obtain ⟨p, hp, -, hpe⟩ := (M.edgeAtAtomOnSide_iff atom side edge).mp hside
    obtain ⟨q, hq, -, hqe⟩ := (M.edgeAtAtomOnSide_iff atom side' edge').mp hside'
    have hatom : atom ∈ A ∧ atom ∉ M.section15WeakMarks orientation profile := by
      rcases which with rfl | rfl
      · exact hxA
      · exact hyA
    have gap := M.section15WeakCell_unmarked_velocity orientation hatom.1 hatom.2 hp hq
      (by rw [hpe, hqe]; exact distinct) hz
    rw [hpe, hqe, dist_eq_norm] at gap
    rw [section15Export_farFactor_eq]
    exact gap.le

/-- **The full (9.23) gaps of a `{33B}` piece in the unmarked base**, at every
point of the weak cell. -/
theorem section15WeakCell_separatedAt
    (orientation : M.BondOrientationWellFormed) (path : M.LinePathWellFormed)
    (allC : M.IsCMolecule) {A : Finset M.Atom} {d : ℕ} {epsilon : ℝ}
    {profile : M.Section15WeakTest orientation A → Bool}
    {S B : Finset M.Atom} (shape : M.PieceIsThirtyThreeB S B)
    (inside : B ⊆ A \ M.section15WeakMarks orientation profile)
    {x y : M.Atom} (carrier : B = {x, y})
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (hz : z ∈ M.section15WeakCell orientation d epsilon profile) :
    SeparatedAt M d epsilon x y z :=
  M.section15WeakCell_separatedAt_of_thirtyThree orientation path allC shape.1 inside carrier hz

/-- **The full (9.23) gaps at every `{33B}` refinement entry of a MAINTRUP
core run** whose start avoids the seed and the marks: every chronological
`{33B}` refinement lies in the unmarked base. -/
theorem Section15MaintrCoreRun.separatedAt
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15WeakTest orientation A → Bool)
    (unmarked : S ∩ A ⊆ A \ M.section15WeakMarks orientation profile) :
    ∀ entry ∈ section15MaintrCoreRefinements steps,
      M.PieceIsThirtyThreeB entry.1.remaining entry.2 →
      ∀ x y, entry.2 = {x, y} →
      ∀ z ∈ M.section15WeakCell orientation d epsilon profile,
        SeparatedAt M d epsilon x y z := by
  intro entry member shape x y carrier z hz
  exact M.section15WeakCell_separatedAt orientation path allC shape
    (run.thirtyThreeB_unmarked path acyclic allC noTwo top bottom orientation w seedGone noTop
      unmarked entry member shape) carrier hz

/-- **The full (9.23) gaps at every `{33B}` refinement entry of a MAINTRDN core
run**: the run is the reversed-control run, its refinement entries are read
with their original shapes (as in
`section15MaintrDnCoreRun_original_refinement_shapes`), and the weak cell is
the original one. -/
theorem section15MaintrDnCoreRun_separatedAt
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation)
      A S steps T)
    (seedGone : Disjoint S
      (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15WeakTest orientation A → Bool)
    (unmarked : S ∩ A ⊆ A \ M.section15WeakMarks orientation profile) :
    ∀ entry ∈ section15MaintrCoreRefinements (M := M.toyReverse) steps,
      M.PieceIsThirtyThreeB entry.1.remaining entry.2 →
      ∀ x y, entry.2 = {x, y} →
      ∀ z ∈ M.section15WeakCell orientation d epsilon profile,
        SeparatedAt M d epsilon x y z := by
  intro entry member shape x y carrier z hz
  have reversed : M.toyReverse.PieceIsThirtyThreeB entry.1.remaining entry.2 :=
    ⟨(M.toyReverse_pieceIsThirtyThree allC _ _).mpr shape.1,
      fun isA => shape.2 ((M.toyReverse_pieceIsThirtyThreeA allC _ _).mp isA)⟩
  have inside : entry.2 ⊆ A \ M.section15WeakMarks orientation profile :=
    run.thirtyThreeB_unmarked (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic)
      allC (M.toyReverse_noTwoOvSegments noTwo) (M.toyReverse_twoTopPorts bottom)
      (M.toyReverse_twoBottomPorts top) (M.toyReverse_bondOrientation orientation) w.toyReverse
      seedGone noTop unmarked entry member reversed
  exact M.section15WeakCell_separatedAt orientation path allC shape inside carrier hz

end

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

open RawIncidence MixedFixedRootComposition.ThirtyThreeB

noncomputable section
attribute [local instance] Classical.propDecidable

/-- **The full (9.23) gaps at every `{33B}` refinement entry of the actual
MAINTRUP core**, after the literal preprocessing and componentwise SELECT2
prefix with the physical weak marks, at every point of the same weak cell. -/
theorem section15MaintrUpCore_entry_separatedAt (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (d : ℕ) (epsilon : ℝ) (profile : data.incidence.Section15WeakTest orientation A → Bool) :
    let marks := data.incidence.section15WeakMarks orientation profile
    let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
    ∀ entry ∈ section15MaintrCoreRefinements
      (data.incidence.section15MaintrCoreExecution A (data.incidence.section15XPlus orientation A)
        state.remaining).1,
      data.incidence.PieceIsThirtyThreeB entry.1.remaining entry.2 →
      ∀ x y, entry.2 = {x, y} →
      ∀ z ∈ data.incidence.section15WeakCell orientation d epsilon profile,
        SeparatedAt data.incidence d epsilon x y z := by
  intro marks state entry member shape x y carrier z hz
  exact data.incidence.section15WeakCell_separatedAt orientation wf.linePathWellFormed allC shape
    (data.section15MaintrUpCore_thirtyThreeB_unmarked wf allC orientation w full noTwo marks
      entry member shape) carrier hz

/-- **The full (9.23) gaps at every `{33B}` refinement entry of the actual
MAINTRDN core**, after the literal preprocessing and componentwise prefix with
the physical weak marks, at every point of the same weak cell. The entries are
those of the reversed-control core execution, with their original shapes. -/
theorem section15MaintrDnCore_entry_separatedAt (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (d : ℕ) (epsilon : ℝ) (profile : data.incidence.Section15WeakTest orientation A → Bool) :
    let marks := data.incidence.section15WeakMarks orientation profile
    let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
    ∀ entry ∈ section15MaintrCoreRefinements (M := data.incidence.toyReverse)
      (data.incidence.toyReverse.section15MaintrCoreExecution A
        (data.incidence.section15XMinus orientation A) state.remaining).1,
      data.incidence.PieceIsThirtyThreeB entry.1.remaining entry.2 →
      ∀ x y, entry.2 = {x, y} →
      ∀ z ∈ data.incidence.section15WeakCell orientation d epsilon profile,
        SeparatedAt data.incidence d epsilon x y z := by
  intro marks state
  let M := data.incidence
  have run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation)
      A state.remaining
      (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A)
        state.remaining).1
      (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A)
        state.remaining).2 := by
    change M.toyReverse.Section15MaintrCoreRun A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) _ _ _
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse.section15MaintrCoreExecution_spec A (M.section15XMinus orientation A)
      state.remaining).1
  have seed : Disjoint state.remaining
      (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15Reverse_XPlusZero orientation A]
    exact data.section15MaintrDnCore_initial_seedGone wf allC orientation noTwo marks
  have noTop : M.toyReverse.NoCTopFixedEndIn state.remaining
      (state.remaining ∩
        M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse_noCTopFixedEndIn allC _ _).mpr
      (data.section15MaintrDnCore_initial_lower_noBottom wf allC orientation noTwo marks w full)
  exact M.section15MaintrDnCoreRun_separatedAt wf.linePathWellFormed wf.parentAcyclic allC noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w run seed noTop d epsilon
    profile (data.section15MaintrDnComponentStage_base_unmarked wf allC orientation noTwo marks)

end

end Boltzmann.Molecule.MoleculeData
