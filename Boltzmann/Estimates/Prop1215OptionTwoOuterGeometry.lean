module

public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry

/-!
# Original Option 2 outer carriers and UP/DOWN entry guards

Use the exact first, above and below sets printed in Definition 12.14.
The complement of the first free selection partitions into the prescribed
UP and DOWN blocks. Actual thin order and the component definition of V
derive both guards from fullness of the original molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The original Option 2 regions form the prescribed complementary
partition and satisfy the actual UP and DOWN entry conditions. -/
theorem q1215_option2_actual_outer_geometry
    (path : M.LinePathWellFormed) (full : M.IsFull)
    (hbond : M.BondOrientationWellFormed) {layers : LayerData M}
    (R : layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) (loHi : lower.Lt upper) (Y : Finset M.Atom) :
    let first := M.definition1214Option2CutFirst hbond R lower upper Y
    let above := definition1214Option2CutAbove R upper
    let below := M.definition1214Option2CutBelow hbond R lower upper Y
    firstᶜ = above ∪ below ∧ above ⊆ firstᶜ ∧ firstᶜ \ above = below ∧
      M.NoCTopFixedEndIn firstᶜ above ∧ M.NoCBottomFixedEndIn below below := by
  classical
  intro first above below
  let D := R.atomsAtThin lower
  let W := R.atomsAtThin upper ∪ Y
  let V := M.definition1214V hbond D W
  have inLower {a : M.Atom} (member : a ∈ V) : a ∈ D :=
    M.ud_definition1214V_subset hbond D W member
  have inV_of_parent {a b : M.Atom} (ha : a ∈ D) (hb : b ∈ D) (parent : M.Parent a b) :
      a ∈ V ↔ b ∈ V := by
    have same : M.atomBondComponent D ⟨a, ha⟩ = M.atomBondComponent D ⟨b, hb⟩ :=
      (M.bondComponentMk_eq_iff D _ _).mpr (Relation.EqvGen.rel _ _ (Or.inl parent))
    have equal : M.componentOfAtomIn D ⟨a, ha⟩ = M.componentOfAtomIn D ⟨b, hb⟩ := by
      unfold componentOfAtomIn
      rw [same]
    rw [M.ud_mem_definition1214V, M.ud_mem_definition1214V]
    constructor
    · rintro ⟨_, attached⟩
      exact ⟨hb, equal ▸ attached⟩
    · rintro ⟨_, attached⟩
      exact ⟨ha, equal.symm ▸ attached⟩
  have partition : firstᶜ = above ∪ below := by
    ext a
    change a ∈ (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper ∪ V)ᶜ ↔
      a ∈ R.atomsThinIoi upper ∪ (R.atomsThinIio lower ∪ (D \ V))
    by_cases member : a ∈ V
    · have atLower := (R.mem_atomsAtThin lower a).mp (inLower member)
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
        member, or_true, not_true_eq_false, and_false, or_false,
        R.mem_atomsThinIoi, R.mem_atomsThinIio, atLower.2, empty,
        Finset.notMem_empty, not_false_eq_true, true_and]
      constructor
      · exact False.elim
      · rintro (bad | bad)
        · exact ThinLayer.lt_irrefl lower (ThinLayer.lt_trans loHi bad)
        · exact ThinLayer.lt_irrefl lower bad
    · simp only [D, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
        member, not_false_eq_true, or_false, and_true, R.mem_atomsAtThin,
        R.mem_atomsThinIoo, R.mem_atomsThinIoi, R.mem_atomsThinIio,
        empty, Finset.notMem_empty, not_false_eq_true, true_and,
        ThinLayer.ext_iff', ThinLayer.Lt]
      simp only [ThinLayer.Lt] at loHi
      omega
  have disjoint : Disjoint above below := by
    apply Finset.disjoint_left.mpr
    intro a high low
    have high := ((R.mem_atomsThinIoi upper a).mp high).2
    rcases Finset.mem_union.mp low with low | low
    · have low := ((R.mem_atomsThinIio lower a).mp low).2
      exact ThinLayer.lt_irrefl upper (ThinLayer.lt_trans (ThinLayer.lt_trans high low) loHi)
    · have atLower := ((R.mem_atomsAtThin lower a).mp (Finset.mem_sdiff.mp low).1).2
      rw [atLower] at high
      exact ThinLayer.lt_irrefl lower (ThinLayer.lt_trans loHi high)
  have aboveInside : above ⊆ firstᶜ := by
    rw [partition]
    exact Finset.subset_union_left
  have remainder : firstᶜ \ above = below := by
    rw [partition]
    ext a
    have apart := Finset.disjoint_left.mp disjoint
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨high | low, absent⟩
      · exact False.elim (absent high)
      · exact low
    · intro low
      exact ⟨Or.inr low, fun high => apart high low⟩
  have belowParent : ∀ a ∈ below, ∀ b, M.Parent a b → b ∈ below := by
    intro a member b parent
    have less := ordered a b parent
    rcases Finset.mem_union.mp member with low | low
    · exact Finset.mem_union_left _ ((R.mem_atomsThinIio lower b).mpr
        ⟨by simp [empty], ThinLayer.lt_of_le_of_lt less ((R.mem_atomsThinIio lower a).mp low).2⟩)
    · obtain ⟨atLower, absent⟩ := Finset.mem_sdiff.mp low
      rw [((R.mem_atomsAtThin lower a).mp atLower).2] at less
      rcases ThinLayer.lt_trichotomy (R.thinLayer b) lower with strict | equal | impossible
      · exact Finset.mem_union_left _ ((R.mem_atomsThinIio lower b).mpr ⟨by simp [empty], strict⟩)
      · have bLower := (R.mem_atomsAtThin lower b).mpr ⟨by simp [empty], equal⟩
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨bLower, fun present => absent ((inV_of_parent atLower bLower parent).mpr present)⟩)
      · exact False.elim (ThinLayer.lt_irrefl lower (ThinLayer.lt_of_lt_of_le impossible less))
  have belowPath {a b : M.Atom} (relation : Relation.TransGen M.Parent a b) : a ∈ below → b ∈ below := by
    induction relation with
    | single edge => exact fun member => belowParent _ member _ edge
    | tail _ edge ih => exact fun member => belowParent _ (ih member) _ edge
  have noOldFixed (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact M.isFull_iff_no_fixedEnd.mp full _
  refine ⟨partition, aboveInside, remainder, ?_, ?_⟩
  · intro p member kind side fixed
    obtain ⟨b, _, absent, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path (Finset.subset_univ _)
        kind side (aboveInside member) (noOldFixed p) fixed
    have along := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
    have less := q1215_thin_parent_path_order M R ordered along
    apply absent
    apply aboveInside
    exact (R.mem_atomsThinIoi upper b).mpr ⟨by simp [empty],
      ThinLayer.lt_of_lt_of_le ((R.mem_atomsThinIoi upper _).mp member).2 less⟩
  · intro p member kind side fixed
    obtain ⟨b, _, absent, parent, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path (Finset.subset_univ _)
        kind side member (noOldFixed p) fixed
    exact absent (belowPath (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)) member)

end Boltzmann.HardSphere
