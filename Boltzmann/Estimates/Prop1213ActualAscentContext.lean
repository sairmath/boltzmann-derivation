module

public import Boltzmann.Estimates.Prop1213ActualZeroSplit

/-!
# Construct the actual ascent from region geometry

Use the existing ascent recursion unchanged. Its zero set is the rooted
part of the actual zero fiber, and its charged set contains positive fibers
and the unrooted part. This is a partition used only for counting: R, the
current molecule, particle lines and the actual deletion trace are unchanged.
No target Clause (1b), Clause Six certificate or ascent bound is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Only the geometric description of the counted region: the same
interval inclusion and line uniqueness inputs of the original ascent. -/
structure q1213AscentRegion (data : MoleculeData) (R : data.layers.Refinement) (gamma : ℕ)
    (ground : Finset data.incidence.Atom) (lo hi : AtomLayer data.layers.bounds) (cut : ℕ) : Prop where
  ascending : lo.val ≤ hi.val
  unique : data.incidence.b1213Remark105 ground
  survivors : ground ⊆ R.survivors
  layers : ∀ atom ∈ ground, lo.val ≤ (data.layers.atomLayer atom).val ∧
    (data.layers.atomLayer atom).val ≤ hi.val
  bottom_cut : ∀ atom ∈ ground, (data.layers.atomLayer atom).val = lo.val → cut ≤ R.index atom
  thin_subset : ∀ (layer : AtomLayer data.layers.bounds) (index : ℕ), lo.val ≤ layer.val →
    layer.val ≤ hi.val → index ≤ gamma + 1 → (layer.val = lo.val → cut ≤ index) →
    R.atomsAtThin ⟨layer, index⟩ ⊆ ground

/-- Build every structural law of the original ascContext using the literal
rooted/unrooted zero partition and actual Clause Seven exception set. -/
noncomputable def q1213ActualAscentContext (data : MoleculeData) (R : data.layers.Refinement) (gamma : ℕ)
    (ground : Finset data.incidence.Atom) (lo hi : AtomLayer data.layers.bounds) (cut : ℕ)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (region : q1213AscentRegion data R gamma ground lo hi cut) : data.incidence.ascContext := by
  classical
  have zeroSubset : ∀ k, lo.val ≤ k → k ≤ hi.val → pabFloorIndex lo.val cut k = 0 →
      R.atomsAtThin ⟨ascLayerOf data.layers lo k, 0⟩ ⊆ ground := by
    intro k above below floor
    have value := ascLayerOf_val lo (ascMemIcc lo hi above below)
    refine region.thin_subset _ 0 (by rw [value]; exact above) (by rw [value]; exact below)
      (Nat.zero_le _) ?_
    intro lowest
    rw [value] at lowest
    rw [pabFloorIndex, ite_eq_left lowest] at floor
    omega
  refine
    { ground := ground
      lo := lo.val
      hi := hi.val
      lo_le_hi := region.ascending
      rline := fun k => data.layers.linesCrossingAt (ascLayerOf data.layers lo k)
      occurs := fun k => if pabFloorIndex lo.val cut k = 0 then
        data.layers.linesOccurringAt (ascLayerOf data.layers lo k) else ∅
      zeroThin := fun k => if pabFloorIndex lo.val cut k = 0 then
        q1213RootedZeroAtoms data R (ascLayerOf data.layers lo k) else ∅
      posThin := fun k =>
        ((Finset.Icc (max (pabFloorIndex lo.val cut k) 1) (gamma + 1)).biUnion
          fun index => R.atomsAtThin ⟨ascLayerOf data.layers lo k, index⟩) ∪
        (if pabFloorIndex lo.val cut k = 0 then
          q1213UnrootedZeroAtoms data R (ascLayerOf data.layers lo k) else ∅)
      lineExc := fun k => data.incidence.tr129ClauseSevenExceptions R gamma (ascLayerOf data.layers lo k)
      remark105 := region.unique
      zeroThin_subset := ?_
      posThin_subset := ?_
      ground_cover := ?_
      rline_subset_occurs := ?_
      clauseSix := ?_
      clauseSeven := ?_ }
  · intro k above below
    by_cases floor : pabFloorIndex lo.val cut k = 0
    · rw [ite_eq_left floor]
      exact (q1213_rooted_zero_atoms_subset data R _).trans (zeroSubset k above below floor)
    · rw [ite_eq_right floor]
      exact Finset.empty_subset _
  · intro k above below
    apply Finset.union_subset
    · apply Finset.biUnion_subset.mpr
      intro index member
      have value := ascLayerOf_val lo (ascMemIcc lo hi above below)
      have range := Finset.mem_Icc.mp member
      refine region.thin_subset _ index (by rw [value]; exact above) (by rw [value]; exact below) range.2 ?_
      intro lowest
      rw [value] at lowest
      have floor : pabFloorIndex lo.val cut k = cut := by rw [pabFloorIndex, ite_eq_left lowest]
      have bound := range.1
      rw [floor] at bound
      exact (le_max_left _ _).trans bound
    · by_cases floor : pabFloorIndex lo.val cut k = 0
      · rw [ite_eq_left floor]
        exact (q1213_unrooted_zero_atoms_subset data R _).trans (zeroSubset k above below floor)
      · rw [ite_eq_right floor]
        exact Finset.empty_subset _
  · intro atom member
    have bounds := region.layers atom member
    have retained : atom ∉ R.deleted := (R.mem_survivors atom).mp (region.survivors member)
    have value : ascLayerOf data.layers lo (data.layers.atomLayer atom).val = data.layers.atomLayer atom :=
      Subtype.ext (ascLayerOf_val lo (data.layers.atomLayer atom).property)
    have floorBound : pabFloorIndex lo.val cut (data.layers.atomLayer atom).val ≤ R.index atom := by
      rw [pabFloorIndex]
      split_ifs with lowest
      · exact region.bottom_cut atom member lowest
      · exact Nat.zero_le _
    refine ⟨(data.layers.atomLayer atom).val, bounds.1, bounds.2, ?_⟩
    rw [value]
    rcases Nat.eq_zero_or_pos (R.index atom) with zero | positive
    · have floor : pabFloorIndex lo.val cut (data.layers.atomLayer atom).val = 0 := by omega
      have inZero : atom ∈ R.atomsAtThin ⟨data.layers.atomLayer atom, 0⟩ := by
        rw [R.mem_atomsAtThin, ThinLayer.ext_iff']
        exact ⟨retained, rfl, zero⟩
      rw [← q1213_zero_atoms_split data R, Finset.mem_union] at inZero
      rcases inZero with rooted | unrooted
      · exact Or.inl (by rw [ite_eq_left floor]; exact rooted)
      · exact Or.inr (Finset.mem_union.mpr (Or.inr (by rw [ite_eq_left floor]; exact unrooted)))
    · refine Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨R.index atom,
        Finset.mem_Icc.mpr ⟨max_le floorBound positive, cap atom⟩, ?_⟩)))
      rw [R.mem_atomsAtThin, ThinLayer.ext_iff']
      exact ⟨retained, rfl, rfl⟩
  · intro k above below line crossing
    have value := ascLayerOf_val lo (ascMemIcc lo hi above (le_of_lt below))
    have nextValue := ascLayerOf_val lo (ascMemIcc lo hi (show lo.val ≤ k + 1 by omega)
      (show k + 1 ≤ hi.val by omega))
    have floor : pabFloorIndex lo.val cut (k + 1) = 0 := pabFloorIndex_of_ne (by omega)
    rw [ite_eq_left floor, data.layers.mem_linesOccurringAt]
    rw [data.layers.mem_linesCrossingAt] at crossing
    exact ascLineCrossesAt_occursAt_succ line (ascLayerOf data.layers lo k)
      (ascLayerOf data.layers lo (k + 1)) (by rw [value, nextValue]) crossing
  · intro k _ _
    by_cases floor : pabFloorIndex lo.val cut k = 0
    · rw [ite_eq_left floor]
      exact q1213_rooted_zero_clause_six data R (ascLayerOf data.layers lo k)
    · rw [ite_eq_right floor]
      intro component
      exact False.elim (Finset.notMem_empty _ (Quotient.out component).property)
  · intro k _ _ line occurs notExceptional
    by_cases floor : pabFloorIndex lo.val cut k = 0
    · rw [ite_eq_left floor] at occurs
      rw [data.layers.mem_linesOccurringAt] at occurs
      rcases data.incidence.tr129clauseSevenHolds_of_notMem R gamma (ascLayerOf data.layers lo k)
          occurs notExceptional with inZero | inPositive | crossing
      · obtain ⟨atom, zero, onLine⟩ := inZero
        rw [← q1213_zero_atoms_split data R, Finset.mem_union] at zero
        rcases zero with rooted | unrooted
        · exact Or.inl ⟨atom, by rw [ite_eq_left floor]; exact rooted, onLine⟩
        · exact Or.inr (Or.inl ⟨atom, Finset.mem_union.mpr
            (Or.inr (by rw [ite_eq_left floor]; exact unrooted)), onLine⟩)
      · obtain ⟨index, positive, below, atom, thin, onLine⟩ := inPositive
        refine Or.inr (Or.inl ⟨atom, Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
          ⟨index, ?_, thin⟩)), onLine⟩)
        rw [Finset.mem_Icc, floor]
        exact ⟨le_trans (le_of_eq (max_eq_right (Nat.zero_le 1))) positive, below⟩
      · exact Or.inr (Or.inr ((data.layers.mem_linesCrossingAt _ line).mpr crossing))
    · rw [ite_eq_right floor] at occurs
      exact False.elim (Finset.notMem_empty _ occurs)

end Boltzmann.HardSphere
