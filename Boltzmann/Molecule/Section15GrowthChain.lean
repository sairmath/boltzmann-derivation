module

public import Boltzmann.Molecule.Section15InitialTree
public import Boltzmann.Molecule.Section15ClosureRankUpper
public import Boltzmann.Molecule.Section15TransversalOriented

/-!
# The actual finite transversal growth chain in Proposition 15.1

Locked source: arXiv:2408.07818v3, printed pages 185--186 and Figure 68.
Each transition first takes the literal closure of Definition 15.3 and
then performs a recorded sequence of fresh one-bond additions. The chain
is constructed until the full original atom set, not supplied as an input.
Strict growth and its finite length bound are proved on original carriers.

This is the graph construction of the sets A_j and X_j. It is not yet the
subsequent elementary cutting sequence, the degeneracy case splitting, or
Proposition 15.1's good/bad inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A genuine nonempty two-bond activation strictly enlarges the original
base when the source closure is taken. -/
theorem section15_closure_card_lt (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (active : M.section15XZero h A ≠ ∅) :
    A.card < (M.section15X h A ∪ A).card := by
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr active
  have inX : n ∈ M.section15X h A := M.section15XStage_subset h A 0 hn
  have outside := M.section15X_not_mem h A inX
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,
    fun eq => outside (eq.symm ▸ Finset.mem_union_left A inX)⟩

/-- An entry records the actual old base, next base and ordered one-bond
additions after closing the old base. The closure is not client-supplied. -/
inductive Section15ClosureGrowth (M : RawIncidence)
    (h : M.BondOrientationWellFormed) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom × List M.Atom) →
      Finset M.Atom → Prop
  | nil (A) : Section15ClosureGrowth M h A [] A
  | cons {A B C : Finset M.Atom} {added : List M.Atom}
      {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
      (active : M.section15XZero h A ≠ ∅)
      (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
      (tail : Section15ClosureGrowth M h B steps C) :
      Section15ClosureGrowth M h A ((A, B, added) :: steps) C

theorem Section15ClosureGrowth.subset {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B) : A ⊆ B := by
  induction chain with
  | nil => exact Finset.Subset.refl _
  | cons _ growth _ ih =>
      exact Finset.Subset.trans Finset.subset_union_right
        (Finset.Subset.trans growth.subset ih)

theorem Section15OneBondGrowth.transversal {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {added : List M.Atom} (growth : M.Section15OneBondGrowth h A added B)
    (transversal : M.Section15IsTransversal A) : M.Section15IsTransversal B := by
  induction growth with
  | nil => exact transversal
  | cons _ _ _ _ nextTransversal _ ih => exact ih nextTransversal

/-- Every nonterminal recorded stage adds at least one actual original atom. -/
theorem Section15ClosureGrowth.length_le {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B) :
    steps.length + A.card ≤ B.card := by
  induction chain with
  | nil => simp
  | cons active growth _ ih =>
      have strict := M.section15_closure_card_lt h active
      have bound := Finset.card_le_card growth.subset
      simp only [List.length_cons]
      omega

/-- The recorded endpoint and ordered additions agree exactly at every
stage. No same-cardinality replacement of the source carrier is used. -/
theorem Section15ClosureGrowth.entry_spec {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B) :
    ∀ entry ∈ steps,
      M.section15XZero h entry.1 ≠ ∅ ∧
      M.Section15OneBondGrowth h (M.section15X h entry.1 ∪ entry.1)
        entry.2.2 entry.2.1 ∧
      entry.2.1 = (M.section15X h entry.1 ∪ entry.1) ∪ entry.2.2.toFinset ∧
      entry.1.card < entry.2.1.card := by
  induction chain with
  | nil => simp
  | cons active growth _ ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨active, growth, growth.final_eq,
          lt_of_lt_of_le (M.section15_closure_card_lt h active)
            (Finset.card_le_card growth.subset)⟩
      · exact ih entry member

/-- The geometry and exact rank equation used at every stage on page 186
follow from the recorded construction. No intermediate rank is an input. -/
theorem Section15ClosureGrowth.entry_geometry {M : RawIncidence}
    {h : M.BondOrientationWellFormed} (acyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B)
    (nonempty : A.Nonempty) (connected : (M.bondSimpleGraph A).Preconnected)
    (transversal : M.Section15IsTransversal A) :
    ∀ entry ∈ steps,
      entry.1.Nonempty ∧ M.Section15IsTransversal entry.1 ∧
      (M.bondSimpleGraph entry.1).Preconnected ∧
      M.Section15IsTransversal entry.2.1 ∧
      (M.bondSimpleGraph entry.2.1).Preconnected ∧
      M.recollisionNumber h entry.2.1 =
        M.recollisionNumber h (entry.1 ∪ M.section15X h entry.1) ∧
      M.recollisionNumber h entry.2.1 ≤ M.recollisionNumber h entry.1 +
        10 * ((M.section15X h entry.1).card : ℤ) := by
  induction chain with
  | nil => simp
  | @cons A B C added steps _ growth _ ih =>
      have closedConnected := M.section15X_union_preconnected h nonempty connected
      have closedTransversal := M.section15X_union_transversal h htop hbottom transversal
      obtain ⟨nextConnected, rank⟩ := growth.connected_rank acyclic closedConnected
      have nextTransversal := growth.transversal closedTransversal
      have nextNonempty := (nonempty.mono
        (Finset.subset_union_right (s₁ := M.section15X h A))).mono growth.subset
      have rankEq : M.recollisionNumber h B =
          M.recollisionNumber h (A ∪ M.section15X h A) := by
        simpa only [Finset.union_comm] using rank
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨nonempty, transversal, connected, nextTransversal, nextConnected,
          rankEq, rankEq ▸ M.section15_closure_recollisionNumber_le h htop hbottom
            nonempty connected⟩
      · exact ih nextNonempty nextConnected nextTransversal entry member

/-- Construct all successive source closures and recorded extensions up
to the full original molecule. The initial base is a legitimate source
stage, as supplied for A1 by `section15_exists_initial_tree`. -/
theorem section15_exists_closure_growth_chain (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (ambientConnected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset M.Atom} (nonempty : A.Nonempty)
    (connected : (M.bondSimpleGraph A).Preconnected)
    (transversal : M.Section15IsTransversal A)
    (endpoint : A = Finset.univ ∨ M.section15XZero h A ≠ ∅) :
    ∃ steps, M.Section15ClosureGrowth h A steps Finset.univ ∧
      steps.length ≤ M.atomCount - A.card := by
  generalize hfuel : M.atomCount - A.card = fuel
  induction fuel using Nat.strong_induction_on generalizing A with
  | _ fuel ih =>
      by_cases full : A = Finset.univ
      · subst A
        exact ⟨[], .nil _, by simp⟩
      have active := endpoint.resolve_left full
      have closedNonempty := nonempty.mono
        (Finset.subset_union_right (s₁ := M.section15X h A))
      have closedConnected := M.section15X_union_preconnected h nonempty connected
      have closedTransversal := M.section15X_union_transversal h htop hbottom transversal
      obtain ⟨added, B, growth, nextTransversal, nextConnected, _, nextEndpoint⟩ :=
        section15_exists_recorded_rank_preserving_growth h acyclic ambientConnected
          closedNonempty closedConnected closedTransversal
      have nextNonempty := closedNonempty.mono growth.subset
      have strict : A.card < B.card := lt_of_lt_of_le
        (M.section15_closure_card_lt h active) (Finset.card_le_card growth.subset)
      have bound : B.card ≤ M.atomCount := by
        simpa only [Identity.card] using Finset.card_le_univ (s := B)
      have smaller : M.atomCount - B.card < fuel := by omega
      obtain ⟨steps, tail, _⟩ := ih _ smaller nextNonempty nextConnected
        nextTransversal nextEndpoint rfl
      let chain : M.Section15ClosureGrowth h A ((A, B, added) :: steps) Finset.univ :=
        .cons active growth tail
      refine ⟨_, chain, ?_⟩
      have length := chain.length_le
      simp only [Finset.card_univ, Identity.card] at length
      omega

/-- Every stage contributes only its actual closure to the rank increase;
the intervening recorded one-bond additions have exactly zero rank cost. -/
theorem Section15ClosureGrowth.rank_le {M : RawIncidence}
    {h : M.BondOrientationWellFormed} (acyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B)
    (nonempty : A.Nonempty) (connected : (M.bondSimpleGraph A).Preconnected) :
    M.recollisionNumber h B ≤ M.recollisionNumber h A +
      10 * (steps.map (fun entry => ((M.section15X h entry.1).card : ℤ))).sum := by
  induction chain with
  | nil => simp
  | @cons A B C added steps _ growth _ ih =>
      have closedConnected := M.section15X_union_preconnected h nonempty connected
      obtain ⟨nextConnected, rank⟩ := growth.connected_rank acyclic closedConnected
      have nextNonempty := (nonempty.mono
        (Finset.subset_union_right (s₁ := M.section15X h A))).mono growth.subset
      have later := ih nextNonempty nextConnected
      have upper := M.section15_closure_recollisionNumber_le h htop hbottom nonempty connected
      rw [Finset.union_comm A] at upper
      rw [rank] at later
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The whole Figure 68 graph construction starts at a genuinely lowest
atom, builds a rank-zero initial tree, then reaches the full original atom
set through literal closures and recorded one-bond extensions. The finite
stage count is not the number of cutting/splitting subcases. -/
theorem section15_exists_initial_tree_and_growth_chain (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (ambientConnected : (M.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty) :
    ∃ (n : M.Atom) (added : List M.Atom) (A : Finset M.Atom)
      (steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)),
      M.IsLowestIn Finset.univ n ∧ M.Section15OneBondGrowth h {n} added A ∧
      A.Nonempty ∧ M.Section15IsTransversal A ∧
      (M.bondSimpleGraph A).Preconnected ∧ M.recollisionNumber h A = 0 ∧
      M.Section15ClosureGrowth h A steps Finset.univ ∧
      added.length + steps.length + 1 ≤ M.atomCount := by
  obtain ⟨n, added, A, lowest, growth, hne, htrans, hconn, rank, card, terminal⟩ :=
    M.section15_exists_initial_tree h acyclic ambientConnected nonempty
  obtain ⟨steps, chain, _⟩ := M.section15_exists_closure_growth_chain h acyclic
    htop hbottom ambientConnected hne hconn htrans terminal
  refine ⟨n, added, A, steps, lowest, growth, hne, htrans, hconn, rank, chain, ?_⟩
  have length := chain.length_le
  simp only [Finset.card_univ, Identity.card] at length
  omega

end
end Boltzmann.Molecule.RawIncidence
