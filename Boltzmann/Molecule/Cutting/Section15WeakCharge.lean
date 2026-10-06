module

public import Boltzmann.Molecule.Cutting.Section15WeakMarksExact
public import Boltzmann.Molecule.Cutting.ToyComponentMerge

/-!
# Section 15: charging weak marks to later original atoms

The good-component count in Proposition 15.10(1), pages 184--185, charges
a weak pair to its later-cut endpoint and a weak atom to itself. This file
constructs that charge from the actual finite profile and an original-atom
cut-rank function. An atom receives at most itself and its four original
neighbors. No physical goodness or final numerical output bound is assumed.
Equal ranks are retained explicitly: ruling them out for a singleton output
belongs to the actual disjoint-cut chronology bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The later-cut atom involved in a test, with an explicit tie convention. -/
def section15WeakChargeTarget (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (rank : M.Atom → ℕ)
    (test : M.Section15WeakTest orientation A) : M.Atom :=
  match test with
  | .inl pair => pair.1.val
  | .inr bond =>
      if rank (orientation.parentAtom bond.val) ≤ rank (orientation.childAtom bond.val)
        then orientation.childAtom bond.val else orientation.parentAtom bond.val

theorem section15WeakChargeTarget_mem (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (rank : M.Atom → ℕ)
    (test : M.Section15WeakTest orientation A) :
    M.section15WeakChargeTarget orientation rank test ∈ M.section15WeakTestAtoms orientation test := by
  cases test with
  | inl pair => exact Finset.mem_singleton_self _
  | inr bond => simp only [section15WeakChargeTarget, section15WeakTestAtoms]; split <;> simp

/-- Each atom involved in the test is no later than its chosen target. -/
theorem section15WeakChargeTarget_rank (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (rank : M.Atom → ℕ) (test : M.Section15WeakTest orientation A)
    {a : M.Atom} (member : a ∈ M.section15WeakTestAtoms orientation test) :
    rank a ≤ rank (M.section15WeakChargeTarget orientation rank test) := by
  cases test with
  | inl pair =>
    have equal := Finset.mem_singleton.mp member
    simpa only [section15WeakChargeTarget, equal] using Nat.le_refl (rank pair.1.val)
  | inr bond =>
    change a ∈ {orientation.parentAtom bond.val, orientation.childAtom bond.val} at member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    simp only [section15WeakChargeTarget]
    split <;> rcases member with rfl | rfl <;> omega

/-- The charged atoms of the chosen actual weak profile. -/
def section15WeakChargeTargets (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (rank : M.Atom → ℕ)
    (profile : M.Section15WeakTest orientation A → Bool) : Finset M.Atom :=
  (Finset.univ.filter fun test => profile test = true).image
    (M.section15WeakChargeTarget orientation rank)

theorem section15WeakChargeTargets_subset (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (rank : M.Atom → ℕ)
    (profile : M.Section15WeakTest orientation A → Bool) :
    M.section15WeakChargeTargets orientation rank profile ⊆ A := by
  intro a member
  obtain ⟨test, _, rfl⟩ := Finset.mem_image.mp member
  exact M.section15WeakTestAtoms_subset orientation test (M.section15WeakChargeTarget_mem orientation rank test)

/-- A test involves only its target and original bond neighbors of it. -/
theorem section15WeakTestAtoms_subset_target_neighbors
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (rank : M.Atom → ℕ) (test : M.Section15WeakTest orientation A) :
    M.section15WeakTestAtoms orientation test ⊆
      insert (M.section15WeakChargeTarget orientation rank test)
        (Finset.univ.filter fun a =>
          M.BondAdjacent (M.section15WeakChargeTarget orientation rank test) a) := by
  have endpoints (e : M.BondEdge) : M.BondAdjacent
      (orientation.parentAtom e) (orientation.childAtom e) :=
    (M.section15_bondAdjacent_iff_exists_endpoints orientation _ _).mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  cases test with
  | inl pair =>
    intro a member
    exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp member))
  | inr bond =>
    intro a member
    change a ∈ {orientation.parentAtom bond.val, orientation.childAtom bond.val} at member
    simp only [section15WeakChargeTarget]
    split <;> rcases Finset.mem_insert.mp member with rfl | member
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (endpoints bond.val).symm⟩)
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp member))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_singleton.mp member).symm ▸ endpoints bond.val⟩)

/-- The actual Y1 has at most five times as many atoms as its charged
targets. This incidence estimate is independent of epsilon and support. -/
theorem section15WeakMarks_card_le_five_targets
    (orientation : M.BondOrientationWellFormed) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (rank : M.Atom → ℕ)
    (profile : M.Section15WeakTest orientation A → Bool) :
    (M.section15WeakMarks orientation profile).card ≤
      5 * (M.section15WeakChargeTargets orientation rank profile).card := by
  let neighbors := fun q : M.Atom => insert q (Finset.univ.filter fun a => M.BondAdjacent q a)
  have cover : M.section15WeakMarks orientation profile ⊆
      (M.section15WeakChargeTargets orientation rank profile).biUnion neighbors := by
    intro a member
    obtain ⟨test, selected, involved⟩ := (M.mem_section15WeakMarks orientation profile a).mp member
    apply Finset.mem_biUnion.mpr
    refine ⟨M.section15WeakChargeTarget orientation rank test,
      Finset.mem_image.mpr ⟨test, Finset.mem_filter.mpr ⟨Finset.mem_univ _, selected⟩, rfl⟩, ?_⟩
    exact M.section15WeakTestAtoms_subset_target_neighbors orientation rank test involved
  have neighborBound (q : M.Atom) : (neighbors q).card ≤ 5 := by
    have count := M.toy_neighbor_card_le_degreeIn path acyclic allC (Finset.mem_univ q)
    have degree := M.degreeIn_add_card_fixedPortsIn top bottom Finset.univ q
    have insertBound := Finset.card_insert_le q (Finset.univ.filter fun a => M.BondAdjacent q a)
    dsimp only [neighbors]
    omega
  calc
    _ ≤ ((M.section15WeakChargeTargets orientation rank profile).biUnion neighbors).card :=
      Finset.card_le_card cover
    _ ≤ ∑ q ∈ M.section15WeakChargeTargets orientation rank profile, (neighbors q).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ M.section15WeakChargeTargets orientation rank profile, 5 :=
      Finset.sum_le_sum fun q _ => neighborBound q
    _ = _ := by simp [Nat.mul_comm]

end
end Boltzmann.Molecule.RawIncidence
