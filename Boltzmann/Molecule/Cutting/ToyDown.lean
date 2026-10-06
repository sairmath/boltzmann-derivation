module

public import Boltzmann.Molecule.Cutting.ToyDownTransport

/-!
# Definition 11.10 and Proposition 11.12 for DOWN

Locked source: arXiv:2408.07818v3, printed pages 108--110.
DOWN is the existing UP algorithm on the actual direction-reversed incidence
data.  It uses exactly the same atom identities, cuts and degree counts.
The preceding transport modules prove all required source hypotheses and
the equality of the actual elementary shapes on those original identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Definition 11.10's dual legal step, reusing the existing UP relation. -/
abbrev ToyDownStep (M : RawIncidence) := M.toyReverse.UpStep

/-- An actual recorded execution of Definition 11.10's dual algorithm. -/
abbrev ToyDownRun (M : RawIncidence) := M.toyReverse.ToyUpRun

/-- The focus used by DOWN consists of the surviving ancestors of its
anchor, including that anchor; every identity is still an original atom. -/
theorem toyDown_mem_focus (M : RawIncidence) (S : Finset M.Atom)
    (n a : M.Atom) : a ∈ M.toyReverse.descendantsIn S n ↔
      a ∈ S ∧ (a = n ∨ M.Precedes n a) := by
  rw [M.toyReverse.mem_descendantsIn, M.toyReverse_precedes]

/-- Definition 11.10(1) for DOWN: degree-two atoms have first priority
between phases. -/
theorem toyDown_degreeTwo_step (M : RawIncidence) (hC : M.IsCMolecule)
    {st : M.toyReverse.UpState} {n : M.Atom} (hfocus : st.focus = ∅)
    (hn : n ∈ st.remaining) (hdegree : M.degreeIn st.remaining n = 2) :
    M.ToyDownStep st {n} ⟨st.remaining.erase n, ∅, ∅⟩ := by
  exact UpStep.degTwo hfocus hn (by rwa [M.toyReverse_degreeIn hC])

/-- Definition 11.10(2) for DOWN chooses a highest remaining degree-three
atom and fixes its surviving ancestor set. -/
theorem toyDown_chooseDegreeThree_step (M : RawIncidence) (hC : M.IsCMolecule)
    {st : M.toyReverse.UpState} {n : M.Atom} (hfocus : st.focus = ∅)
    (hnoTwo : ∀ a ∈ st.remaining, M.degreeIn st.remaining a ≠ 2)
    (hhigh : M.IsHighestIn (st.remaining.filter fun a =>
      M.degreeIn st.remaining a = 3) n) :
    M.ToyDownStep st ∅
      ⟨st.remaining, M.toyReverse.descendantsIn st.remaining n, {n}⟩ := by
  apply UpStep.chooseDegThree hfocus
  · intro a ha
    simpa only [M.toyReverse_degreeIn hC] using hnoTwo a ha
  · simpa only [M.toyReverse_isLowestIn, M.toyReverse_degreeIn hC] using hhigh

/-- Definition 11.10 for DOWN terminates by the proved UP termination
theorem on the reversed parent order. -/
theorem toyDown_exists_complete_run (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) :
    ∃ (steps : List (M.toyReverse.UpState × Finset M.Atom))
      (fin : M.toyReverse.UpState),
      M.ToyDownRun M.toyReverse.initialUpState steps fin ∧ fin.remaining = ∅ :=
  M.toyReverse.toyUp_exists_complete_run (M.toyReverse_parentAcyclic hacyclic)

/-- Exact equality of recorded counts when the piece predicate is
transported across direction reversal. -/
theorem toyDown_count_congr (M : RawIncidence)
    (P Q : Finset M.Atom → Finset M.Atom → Prop)
    (hPQ : ∀ S A, P S A ↔ Q S A)
    (steps : List (M.toyReverse.UpState × Finset M.Atom)) :
    M.toyReverse.toyUpCount P steps = M.toyReverse.toyUpCount Q steps := by
  have hpq : P = Q := by
    funext S A
    exact propext (hPQ S A)
  rw [hpq]

/-- Proposition 11.12(1) for DOWN: fixed-end monotonicity with top and
bottom exchanged, and elementary pieces on the original incidence carrier. -/
theorem toyDown_mono_and_elementary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hnoBottom : M.NoCBottomFixedEndIn Finset.univ Finset.univ)
    {fin : M.toyReverse.UpState}
    {steps : List (M.toyReverse.UpState × Finset M.Atom)}
    (hrun : M.ToyDownRun M.toyReverse.initialUpState steps fin) :
    ∀ entry ∈ steps,
      (M.NoCTopFixedEndIn entry.1.remaining (entry.1.focus \ entry.1.anchor) ∧
        M.NoCBottomFixedEndIn entry.1.remaining
          (entry.1.remaining \ (entry.1.focus \ entry.1.anchor))) ∧
      (entry.2.Nonempty → M.PieceIsElementary entry.1.remaining entry.2) := by
  intro entry hentry
  have h := M.toyReverse.toyUp_mono_and_elementary (M.toyReverse_linePath hpath)
    (M.toyReverse_parentAcyclic hacyclic) hC (M.toyReverse_twoTopPorts hbottom)
    (M.toyReverse_twoBottomPorts htop) (M.toyReverse_noTwoOvSegments h104)
    (M.toyReverse_noCTopFixedEnd hnoBottom) hrun entry hentry
  refine ⟨?_, fun hne => (M.toyReverse_pieceIsElementary hC _ _).mp (h.2 hne)⟩
  exact ⟨(M.toyReverse_noCBottomFixedEndIn hC _ _).mp h.1.1,
    (M.toyReverse_noCTopFixedEndIn hC _ _).mp h.1.2⟩

/-- Proposition 11.12(2) for DOWN, counting the original elementary
predicates at the actual recorded pre-cut states. -/
theorem toyDown_four_count (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hnoBottom : M.NoCBottomFixedEndIn Finset.univ Finset.univ)
    {fin : M.toyReverse.UpState}
    {steps : List (M.toyReverse.UpState × Finset M.Atom)}
    (hrun : M.ToyDownRun M.toyReverse.initialUpState steps fin)
    (hfin : fin.remaining = ∅) :
    M.toyReverse.toyUpCount M.PieceIsFour steps ≤ 1 ∧
      (M.toyReverse.toyUpCount M.PieceIsFour steps = 1 ↔ M.IsFull) := by
  have h := M.toyReverse.toyUp_four_count (M.toyReverse_linePath hpath)
    (M.toyReverse_parentAcyclic hacyclic) hC (M.toyReverse_twoTopPorts hbottom)
    (M.toyReverse_twoBottomPorts htop) ((M.toyReverse_isOvConnected _).mpr hconn)
    hne (M.toyReverse_noCTopFixedEnd hnoBottom) hrun hfin
  rw [M.toyDown_count_congr _ _ (M.toyReverse_pieceIsFour hC)] at h
  exact h

/-- Proposition 11.12(3)'s exact zero-gain criterion for DOWN. -/
theorem toyDown_countThirtyThree_zero_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hnoBottom : M.NoCBottomFixedEndIn Finset.univ Finset.univ)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    {fin : M.toyReverse.UpState}
    {steps : List (M.toyReverse.UpState × Finset M.Atom)}
    (hrun : M.ToyDownRun M.toyReverse.initialUpState steps fin)
    (hfin : fin.remaining = ∅) :
    M.toyReverse.toyUpCount M.PieceIsThirtyThree steps = 0 ↔
      (M.bondSimpleGraph Finset.univ).IsTree ∧ M.toyInitialThreeAtoms.card ≤ 1 := by
  have h := M.toyReverse.toyUp_countThirtyThree_zero_iff
    (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic hacyclic) hC
    (M.toyReverse_twoTopPorts hbottom) (M.toyReverse_twoBottomPorts htop)
    (M.toyReverse_noTwoOvSegments h104) ((M.toyReverse_isOvConnected _).mpr hconn)
    hne (M.toyReverse_noCTopFixedEnd hnoBottom)
    (fun a => by simpa only [M.toyReverse_degreeIn hC] using hnoTwo a) hrun hfin
  rw [M.toyDown_count_congr _ _ (M.toyReverse_pieceIsThirtyThree hC),
    M.toyReverse_bondSimpleGraph, M.toyReverse_initialThreeAtoms hC] at h
  exact h

/-- Proposition 11.12(3): a cycle or two initial degree-three atoms forces
an actual `{33}` in the DOWN execution. -/
theorem toyDown_thirtyThree_pos_of_cycle_or_two_degreeThree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hnoBottom : M.NoCBottomFixedEndIn Finset.univ Finset.univ)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    {fin : M.toyReverse.UpState}
    {steps : List (M.toyReverse.UpState × Finset M.Atom)}
    (hrun : M.ToyDownRun M.toyReverse.initialUpState steps fin)
    (hfin : fin.remaining = ∅)
    (hgain : ¬ (M.bondSimpleGraph Finset.univ).IsAcyclic ∨
      2 ≤ M.toyInitialThreeAtoms.card) :
    1 ≤ M.toyReverse.toyUpCount M.PieceIsThirtyThree steps := by
  by_contra hnot
  have hzero : M.toyReverse.toyUpCount M.PieceIsThirtyThree steps = 0 := by omega
  obtain ⟨htree, hcard⟩ := (M.toyDown_countThirtyThree_zero_iff hpath hacyclic hC
    htop hbottom h104 hconn hne hnoBottom hnoTwo hrun hfin).mp hzero
  rcases hgain with hcycle | htwo
  · exact hcycle htree.isAcyclic
  · omega

/-- The tree case in Proposition 11.12(3) for DOWN: every actual output is
`{3}` with at most one exception, a `{4}`. -/
theorem toyDown_tree_outputs_three_or_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hnoBottom : M.NoCBottomFixedEndIn Finset.univ Finset.univ)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    (htree : (M.bondSimpleGraph Finset.univ).IsTree)
    (hthree : M.toyInitialThreeAtoms.card ≤ 1)
    {fin : M.toyReverse.UpState}
    {steps : List (M.toyReverse.UpState × Finset M.Atom)}
    (hrun : M.ToyDownRun M.toyReverse.initialUpState steps fin)
    (hfin : fin.remaining = ∅) :
    (∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsFour entry.1.remaining entry.2) ∧
      M.toyReverse.toyUpCount M.PieceIsFour steps ≤ 1 := by
  have h := M.toyReverse.toyUp_tree_outputs_three_or_four
    (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic hacyclic) hC
    (M.toyReverse_twoTopPorts hbottom) (M.toyReverse_twoBottomPorts htop)
    (M.toyReverse_noTwoOvSegments h104) ((M.toyReverse_isOvConnected _).mpr hconn)
    hne (M.toyReverse_noCTopFixedEnd hnoBottom)
    (fun a => by simpa only [M.toyReverse_degreeIn hC] using hnoTwo a)
    (by rwa [M.toyReverse_bondSimpleGraph])
    (by rwa [M.toyReverse_initialThreeAtoms hC]) hrun hfin
  rw [M.toyDown_count_congr _ _ (M.toyReverse_pieceIsFour hC)] at h
  refine ⟨?_, h.2⟩
  intro entry hentry hentryNe
  exact ((M.toyReverse_pieceIsThree hC _ _).or (M.toyReverse_pieceIsFour hC _ _)).mp
    (h.1 entry hentry hentryNe)

end Boltzmann.Molecule.RawIncidence
