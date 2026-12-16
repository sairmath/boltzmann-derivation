module

public import Boltzmann.Molecule.Cutting.ToyThreeCompLoopGain
public import Boltzmann.Molecule.Cutting.ToyThreeCompPartition

/-!
# Section 11: complete 3COMPUP upper execution

The complete source algorithm iterates its proved loops by the number of
remaining atoms. The potential telescopes along those actual survivor sets;
its gain is counted on the same ordered elementary cut list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The empty induced atom carrier has no actual component identities. -/
theorem toy_bondComponentNumber_empty (M : RawIncidence) : M.bondComponentNumber ∅ = 0 := by
  classical
  unfold bondComponentNumber
  exact Fintype.card_eq_zero

/-- The potential of the final empty state is exactly zero. -/
theorem toyComponentPotential_empty (M : RawIncidence) : M.toyComponentPotential ∅ = 0 := by
  classical
  have ht : M.toyDegreeThreeAtoms ∅ = ∅ := by simp [toyDegreeThreeAtoms]
  simp only [toyComponentPotential, ht, M.toy_bondComponentNumber_empty,
    Nat.cast_zero, zero_div, add_zero]

/-- The upper stage of **Definition 11.17** terminates with elementary
outputs and no `{4}`. The whole initial component potential is bounded by
its actual `{33}` count, by telescoping (11.11) over the executed loops. -/
theorem toyThreeComp_complete_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (S : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hcomponents : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    ∃ steps, M.ToyThreeCompRun (M.toyThreeCompInitial S) steps (M.toyThreeCompInitial ∅) ∧
      (∀ entry ∈ steps, entry.2.Nonempty → M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 ∧
      M.toyComponentPotential S ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  classical
  generalize hk : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
      by_cases hS : S = ∅
      · subst S
        refine ⟨[], ToyThreeCompRun.nil _, ?_, M.toyUpCount_nil _, ?_⟩
        · simp
        · simp only [M.toyComponentPotential_empty, List.map_nil, M.toyUpCount_nil, Nat.cast_zero, le_refl]
      · obtain ⟨first, T, hfirst, hTS, hlt, hTtop, hTdeg, hTcomp, hfirstElem, hfirstFour, hgain⟩ :=
          M.toyThreeComp_loop_gain_exists hpath hacyclic hC htop hbottom h104 hconn S
            (Finset.nonempty_iff_ne_empty.mpr hS) hnoTop hforest hdegree hcomponents
        have hTforest := M.toy_bondSimpleGraph_acyclic_of_subset hTS hforest
        obtain ⟨rest, hrest, hrestElem, hrestFour, hrestGain⟩ :=
          ih T.card (by omega) T hTtop hTforest hTdeg hTcomp rfl
        refine ⟨first ++ rest, hfirst.append hrest, ?_, ?_, ?_⟩
        · intro entry he hne
          rcases List.mem_append.mp he with he | he
          · exact hfirstElem entry he hne
          · exact hrestElem entry he hne
        · simpa only [List.map_append, toyUpCount, List.filter_append, List.length_append,
            Nat.add_eq_zero_iff] using And.intro hfirstFour hrestFour
        · have hcount : M.toyUpCount M.PieceIsThirtyThree
              ((first ++ rest).map fun e => (e.1.up, e.2)) =
            M.toyUpCount M.PieceIsThirtyThree (first.map fun e => (e.1.up, e.2)) +
              M.toyUpCount M.PieceIsThirtyThree (rest.map fun e => (e.1.up, e.2)) := by
            simp only [List.map_append, toyUpCount, List.filter_append, List.length_append]
          rw [hcount, Nat.cast_add]
          linarith

/-- **Proposition 11.19, upper-stage count and partition.** The completed
3COMPUP upper trace is an actual disjoint partition of its initial carrier,
and produces at least one tenth of the initial marked-component count. -/
theorem toyThreeComp_upper_partition_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (S : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hcomponents : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    ∃ steps, M.ToyThreeCompRun (M.toyThreeCompInitial S) steps (M.toyThreeCompInitial ∅) ∧
      (∀ entry ∈ steps, entry.2.Nonempty → M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      (steps.map Prod.snd).Pairwise Disjoint ∧
      (∀ atom : M.Atom, (∃ entry ∈ steps, atom ∈ entry.2) ↔ atom ∈ S) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 ∧
      (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℚ) / 10 ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  obtain ⟨steps, hrun, helem, hfour, hgain⟩ :=
    M.toyThreeComp_complete_exists hpath hacyclic hC htop hbottom h104 hconn S
      hnoTop hforest hdegree hcomponents
  refine ⟨steps, hrun, helem, hrun.pairwise_disjoint_cuts (Finset.empty_subset _),
    fun atom => hrun.cut_cover_iff (Finset.empty_subset _) rfl atom, hfour, ?_⟩
  have hc : (0 : ℚ) ≤ M.bondComponentNumber S := Nat.cast_nonneg _
  unfold toyComponentPotential at hgain
  linarith

end Boltzmann.Molecule.RawIncidence
