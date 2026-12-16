module

public import Boltzmann.Estimates.Prop1215OptionTwoOuterGeometry

/-!
# Parent convexity of the actual Option 2 first selection

Actual thin order keeps every parent path with equal endpoint thin layers
inside that same layer. The component definition of V then closes the
lower boundary of the printed first free selection. This gives precisely
the convexity needed to transport its original bonds without contraction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence} {layers : LayerData M}

/-- A parent path whose endpoints lie in one actual thin layer is an
original bond-component path inside that layer. -/
theorem q1215_actual_same_thin_parent_path
    (R : layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (z : ThinLayer layers.bounds) {a b : M.Atom} (relation : Relation.TransGen M.Parent a b) :
    ∀ ha : a ∈ R.atomsAtThin z, ∀ hb : b ∈ R.atomsAtThin z,
      M.SameBondComponentWithin (R.atomsAtThin z) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction relation with
  | single edge =>
      intro ha hb
      exact Relation.EqvGen.rel _ _ (Or.inl edge)
  | @tail x y beforePath edge ih =>
      intro ha hy
      have above := q1215_thin_parent_path_order M R ordered beforePath
      have below := ordered x y edge
      rw [((R.mem_atomsAtThin z a).mp ha).2] at above
      rw [((R.mem_atomsAtThin z y).mp hy).2] at below
      have hx := (R.mem_atomsAtThin z x).mpr
        ⟨by simp [empty], ThinLayer.le_antisymm above below⟩
      exact Relation.EqvGen.trans _ _ _ (ih ha hx) (Relation.EqvGen.rel _ _ (Or.inl edge))

/-- The literal first free set in Option 2 is parent-convex under actual
thin order. V keeps exactly its original component meaning. -/
theorem q1215_option2_first_parent_convex
    (hbond : M.BondOrientationWellFormed)
    (R : layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) (loHi : lower.Lt upper) (Y : Finset M.Atom) :
    let first := M.definition1214Option2CutFirst hbond R lower upper Y
    ∀ a ∈ first, ∀ b ∈ first, ∀ x,
      Relation.TransGen M.Parent a x → Relation.TransGen M.Parent x b → x ∈ first := by
  classical
  intro first a ha b hb x firstPath lastPath
  let D := R.atomsAtThin lower
  let W := R.atomsAtThin upper ∪ Y
  let V := M.definition1214V hbond D W
  have inside : first ⊆ R.atomsThinIcc lower upper := by
    intro n member
    rcases Finset.mem_union.mp member with highMiddle | inV
    · rcases Finset.mem_union.mp highMiddle with high | middle
      · exact R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt loHi) (ThinLayer.le_refl _) high
      · obtain ⟨present, low, high⟩ := (R.mem_atomsThinIoo lower upper n).mp middle
        exact (R.mem_atomsThinIcc lower upper n).mpr
          ⟨present, ThinLayer.le_of_lt low, ThinLayer.le_of_lt high⟩
    · exact R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt loHi)
        (M.ud_definition1214V_subset hbond D W inV)
  have band := q1215_actual_thin_band_parent_convex M R empty ordered lower upper
    a (inside ha) b (inside hb) x firstPath lastPath
  obtain ⟨present, above, below⟩ := (R.mem_atomsThinIcc lower upper x).mp band
  by_cases atLower : R.thinLayer x = lower
  · have bLower : R.thinLayer b = lower := by
      have less := q1215_thin_parent_path_order M R ordered lastPath
      rw [atLower] at less
      exact ThinLayer.le_antisymm less ((R.mem_atomsThinIcc lower upper b).mp (inside hb)).2.1
    have bInV : b ∈ V := by
      rcases Finset.mem_union.mp hb with highMiddle | inV
      · rcases Finset.mem_union.mp highMiddle with high | middle
        · have bUpper := ((R.mem_atomsAtThin upper b).mp high).2
          have same : lower = upper := bLower.symm.trans bUpper
          exact False.elim (ThinLayer.lt_irrefl upper (same ▸ loHi))
        · have strict := ((R.mem_atomsThinIoo lower upper b).mp middle).2.1
          rw [bLower] at strict
          exact False.elim (ThinLayer.lt_irrefl lower strict)
      · exact inV
    have xLower := (R.mem_atomsAtThin lower x).mpr ⟨present, atLower⟩
    obtain ⟨bMember, attached⟩ := (M.ud_mem_definition1214V hbond D W b).mp bInV
    have same : M.atomBondComponent D ⟨x, xLower⟩ = M.atomBondComponent D ⟨b, bMember⟩ :=
      (M.bondComponentMk_eq_iff D _ _).mpr
        (q1215_actual_same_thin_parent_path R empty ordered lower lastPath xLower bMember)
    apply Finset.mem_union_right
    apply (M.ud_mem_definition1214V hbond D W x).mpr
    refine ⟨xLower, ?_⟩
    change (M.udBondsBetween hbond (M.componentOfClass D (M.atomBondComponent D ⟨x, xLower⟩)) W).Nonempty
    rw [same]
    exact attached
  · have strictLower : lower.Lt (R.thinLayer x) := by
      rcases ThinLayer.lt_trichotomy lower (R.thinLayer x) with good | equal | bad
      · exact good
      · exact False.elim (atLower equal.symm)
      · exact False.elim (ThinLayer.lt_irrefl lower (ThinLayer.lt_of_le_of_lt above bad))
    by_cases atUpper : R.thinLayer x = upper
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        ((R.mem_atomsAtThin upper x).mpr ⟨present, atUpper⟩))
    · have strictUpper : (R.thinLayer x).Lt upper := by
        rcases ThinLayer.lt_trichotomy (R.thinLayer x) upper with good | equal | bad
        · exact good
        · exact False.elim (atUpper equal)
        · exact False.elim (ThinLayer.lt_irrefl upper (ThinLayer.lt_of_lt_of_le bad below))
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        ((R.mem_atomsThinIoo lower upper x).mpr ⟨present, strictLower, strictUpper⟩))

end Boltzmann.HardSphere
