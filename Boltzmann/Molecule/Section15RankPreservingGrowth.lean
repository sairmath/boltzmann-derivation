module

public import Boltzmann.Molecule.Section15TransversalExtension

/-!
# A recorded rank-preserving growth sequence for Section 15

Locked source: arXiv:2408.07818v3, Proposition 15.4(4), printed page 181,
and the ordered one-bond additions used in the proof of Proposition 15.1,
printed page 186. In addition to the existential extension theorem, this
module constructs an actual finite list of newly added original atoms.
Each addition has precisely one original attaching bond, and its enlarged
set is proved transversal. The rank identity is derived from those steps,
not included as an input field of the execution.

This is a graph-growth sequence. It is not yet the elementary cutting and
splitting sequence or the good/bad count in Proposition 15.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A recorded succession of genuine one-bond atom additions.
Transversality certificates refer to actual intermediate subsets. -/
inductive Section15OneBondGrowth (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) :
    Finset M.Atom → List M.Atom → Finset M.Atom → Prop
  | nil (A) : Section15OneBondGrowth M orientation A [] A
  | cons {A B : Finset M.Atom} {steps : List M.Atom} {n : M.Atom}
      (outside : n ∉ A) (bond : M.BondEdge)
      (attached : M.Section15BondTo orientation A n bond)
      (unique : ∀ edge, M.Section15BondTo orientation A n edge → edge = bond)
      (transversal : M.Section15IsTransversal (insert n A))
      (tail : Section15OneBondGrowth M orientation (insert n A) steps B) :
      Section15OneBondGrowth M orientation A (n :: steps) B

/-- The actual final carrier is the original carrier plus the recorded atoms. -/
theorem Section15OneBondGrowth.final_eq {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List M.Atom} (growth : M.Section15OneBondGrowth orientation A steps B) :
    B = A ∪ steps.toFinset := by
  induction growth with
  | nil => simp
  | @cons A B steps n _ _ _ _ _ _ ih =>
      rw [ih]
      simp [Finset.insert_union, Finset.union_insert]

/-- The initial original atom set is retained at every completed execution. -/
theorem Section15OneBondGrowth.subset {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List M.Atom} (growth : M.Section15OneBondGrowth orientation A steps B) : A ⊆ B := by
  rw [growth.final_eq]
  exact Finset.subset_union_left

/-- Every recorded atom is fresh at its actual insertion stage. -/
theorem Section15OneBondGrowth.card_eq {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List M.Atom} (growth : M.Section15OneBondGrowth orientation A steps B) :
    B.card = A.card + steps.length := by
  induction growth with
  | nil => simp
  | cons outside _ _ _ _ _ ih =>
      rw [ih, Finset.card_insert_of_notMem outside, List.length_cons]
      omega

/-- No step can repeat an original atom: this follows from the actual
set evolution, rather than being an independent trace assumption. -/
theorem Section15OneBondGrowth.nodup {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List M.Atom} (growth : M.Section15OneBondGrowth orientation A steps B) :
    steps.Nodup := by
  have hcard := growth.card_eq
  have hunion : B.card ≤ A.card + steps.toFinset.card := by
    rw [growth.final_eq]
    exact Finset.card_union_le _ _
  have hlength := List.toFinset_card_le steps
  apply (Multiset.toFinset_card_eq_card_iff_nodup
    (m := (steps : Multiset M.Atom))).mp
  change steps.toFinset.card = steps.length
  omega

/-- The growth sequence preserves connectedness and the original integer rank. -/
theorem Section15OneBondGrowth.connected_rank {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} (acyclic : M.ParentAcyclic)
    {A B : Finset M.Atom} {steps : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation A steps B)
    (connected : (M.bondSimpleGraph A).Preconnected) :
    (M.bondSimpleGraph B).Preconnected ∧
      M.recollisionNumber orientation B = M.recollisionNumber orientation A := by
  induction growth with
  | nil => exact ⟨connected, rfl⟩
  | cons outside _ attached unique _ _ ih =>
      obtain ⟨a, ha, adjacent⟩ := M.section15BondTo_adjacent orientation attached
      have hnext := section15_insert_preconnected ha adjacent connected
      obtain ⟨hfinal, hrank⟩ := ih hnext
      exact ⟨hfinal, hrank.trans
        (M.section15_recollisionNumber_insert_one_bond orientation acyclic
          outside connected attached unique)⟩

/-- Construct the source's successive single-atom additions until the full
molecule or a genuine two-bond activation is reached. No prescribed final set,
rank equality or terminal execution is assumed. -/
theorem section15_exists_recorded_rank_preserving_growth {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (ambientConnected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset M.Atom} (nonempty : A.Nonempty)
    (connected : (M.bondSimpleGraph A).Preconnected)
    (transversal : M.Section15IsTransversal A) :
    ∃ (steps : List M.Atom) (B : Finset M.Atom),
      M.Section15OneBondGrowth orientation A steps B ∧
      M.Section15IsTransversal B ∧ (M.bondSimpleGraph B).Preconnected ∧
      M.recollisionNumber orientation B = M.recollisionNumber orientation A ∧
      (B = Finset.univ ∨ M.section15XZero orientation B ≠ ∅) := by
  classical
  generalize hfuel : Fintype.card M.Atom - A.card = fuel
  induction fuel using Nat.strong_induction_on generalizing A with
  | _ fuel ih =>
      by_cases full : A = Finset.univ
      · exact ⟨[], A, .nil A, transversal, connected, rfl, Or.inl full⟩
      by_cases active : M.section15XZero orientation A = ∅
      · obtain ⟨n, outside, ⟨a, ha, adjacent⟩, nextTransversal⟩ :=
          section15_exists_transversal_adjacent_extension acyclic ambientConnected
            nonempty full transversal
        have attaching : ∃ bond : M.BondEdge, M.Section15BondTo orientation A n bond := by
          rcases adjacent with parent | child
          · obtain ⟨bond, hp, hc⟩ := (orientation.parent_iff_exists_bondEdge n a).mp parent
            exact ⟨bond, Or.inl ⟨hp.symm, hc ▸ ha⟩⟩
          · obtain ⟨bond, hp, hc⟩ := (orientation.parent_iff_exists_bondEdge a n).mp child
            exact ⟨bond, Or.inr ⟨hc.symm, hp ▸ ha⟩⟩
        obtain ⟨bond, attached⟩ := attaching
        have unique := M.section15_unique_bond_of_XZero_empty orientation active outside attached
        have nextConnected := section15_insert_preconnected ha adjacent connected
        have nextSmaller : Fintype.card M.Atom - (insert n A).card < fuel := by
          have bound := Finset.card_le_univ (s := insert n A)
          rw [Finset.card_insert_of_notMem outside] at bound ⊢
          omega
        obtain ⟨steps, B, tail, hB, hconn, hrank, terminal⟩ :=
          ih _ nextSmaller (Finset.insert_nonempty n A) nextConnected nextTransversal rfl
        refine ⟨n :: steps, B,
          .cons outside bond attached unique nextTransversal tail, hB, hconn, ?_, terminal⟩
        exact hrank.trans (M.section15_recollisionNumber_insert_one_bond orientation
          acyclic outside connected attached unique)
      · exact ⟨[], A, .nil A, transversal, connected, rfl, Or.inr active⟩

end

end Boltzmann.Molecule.RawIncidence
