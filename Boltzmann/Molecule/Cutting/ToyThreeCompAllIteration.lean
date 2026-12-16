module

public import Boltzmann.Molecule.Cutting.ToyThreeCompAllRound
public import Boltzmann.Molecule.Cutting.ToyThreeCompIteration

/-!
# Counts for every complete 3COMPUP execution

The induction follows the supplied trace, splitting off its first actual
round and applying the same argument to its actual suffix. The potential
therefore telescopes on the given surviving carriers and output order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- **Definition 11.17 and Proposition 11.19, every complete upper run.**
Every actual nonempty output is elementary, no `{4}` is produced, and the
actual `{33}` count pays the entire initial component potential. -/
theorem ToyThreeCompRun.complete_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S : Finset M.Atom} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun (M.toyThreeCompInitial S) steps
      (M.toyThreeCompInitial ∅))
    (hnoTop : M.NoCTopFixedEndIn S S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hcomponents : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    (∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 ∧
      M.toyComponentPotential S ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  generalize hsize : S.card = fuel
  induction fuel using Nat.strong_induction_on generalizing S steps with
  | h fuel ih =>
      by_cases hnil : steps = []
      · subst steps
        have heq : M.toyThreeCompInitial S = M.toyThreeCompInitial ∅ := by
          cases hrun
          rfl
        have hS : S = ∅ := congrArg (fun st => st.up.remaining) heq
        subst S
        exact ⟨by simp, M.toyUpCount_nil _, by simp [M.toyComponentPotential_empty, toyUpCount]⟩
      · obtain ⟨front, T, suffix, hsteps, _, hsuffix, _, hlt, hTtop, hTforest,
            hTdegree, hTcomponents, hfrontElem, hfrontFour, hgain⟩ :=
          hrun.first_round_spec M hpath hacyclic hC htop hbottom h104 hconn
            rfl hnil hnoTop hforest hdegree hcomponents
        obtain ⟨hsuffixElem, hsuffixFour, hsuffixGain⟩ :=
          ih T.card (by omega) hsuffix hTtop hTforest hTdegree hTcomponents rfl
        subst steps
        refine ⟨?_, ?_, ?_⟩
        · intro entry he hne
          rcases List.mem_append.mp he with he | he
          · exact hfrontElem entry he hne
          · exact hsuffixElem entry he hne
        · simpa only [List.map_append, toyUpCount, List.filter_append,
            List.length_append, Nat.add_eq_zero_iff] using And.intro hfrontFour hsuffixFour
        · have hcount : M.toyUpCount M.PieceIsThirtyThree
              ((front ++ suffix).map fun e => (e.1.up, e.2)) =
            M.toyUpCount M.PieceIsThirtyThree (front.map fun e => (e.1.up, e.2)) +
              M.toyUpCount M.PieceIsThirtyThree (suffix.map fun e => (e.1.up, e.2)) := by
            simp only [List.map_append, toyUpCount, List.filter_append, List.length_append]
          rw [hcount, Nat.cast_add]
          linarith

/-- Every complete upper trace partitions its original atoms and satisfies
the literal one-tenth marked-component lower bound. -/
theorem ToyThreeCompRun.upper_partition_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S : Finset M.Atom} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun (M.toyThreeCompInitial S) steps
      (M.toyThreeCompInitial ∅))
    (hnoTop : M.NoCTopFixedEndIn S S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hcomponents : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    (∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      (steps.map Prod.snd).Pairwise Disjoint ∧
      (∀ atom : M.Atom, (∃ entry ∈ steps, atom ∈ entry.2) ↔ atom ∈ S) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 ∧
      (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℚ) / 10 ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  obtain ⟨helem, hfour, hgain⟩ := hrun.complete_spec M hpath hacyclic hC htop
    hbottom h104 hconn hnoTop hforest hdegree hcomponents
  refine ⟨helem, hrun.pairwise_disjoint_cuts (Finset.empty_subset _),
    fun atom => hrun.cut_cover_iff (Finset.empty_subset _) rfl atom, hfour, ?_⟩
  have hnonneg : (0 : ℚ) ≤ M.bondComponentNumber S := Nat.cast_nonneg _
  unfold toyComponentPotential at hgain
  linarith

end Boltzmann.Molecule.RawIncidence
