module

public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# Source geometry of a thin band on an actual refined molecule

The actual O-deletion producer names thin layers on its final molecule,
with an empty further-deletion set. On that same carrier, parent order
gives convexity of the closed band and the no-fixed-side conditions for
the complementary free UP / fixed DOWN branch. No identification with
an induced subgraph of the pre-deletion molecule is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable (M : RawIncidence) {layers : LayerData M} (R : layers.Refinement)

/-- The supplied actual thin parent order extends along every genuine
parent path in this same molecule. -/
theorem q1215_thin_parent_path_order
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {a b : M.Atom} (path : Relation.TransGen M.Parent a b) :
    (R.thinLayer b).Le (R.thinLayer a) := by
  induction path with
  | single step => exact ordered _ _ step
  | tail _ step ih => exact ThinLayer.le_trans (ordered _ _ step) ih

/-- After actual deletion has already constructed the carrier, the
complement of the closed band is exactly its upper and lower intervals. -/
theorem q1215_actual_thin_band_partition (empty : R.deleted = ∅)
    (lower upper : ThinLayer layers.bounds) (ordered : lower.Le upper) :
    R.survivors = Finset.univ ∧
    (R.atomsThinIcc lower upper)ᶜ = R.atomsThinIoi upper ∪ R.atomsThinIio lower ∧
    R.atomsThinIoi upper ⊆ (R.atomsThinIcc lower upper)ᶜ ∧
    (R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper = R.atomsThinIio lower := by
  classical
  have partition : (R.atomsThinIcc lower upper)ᶜ =
      R.atomsThinIoi upper ∪ R.atomsThinIio lower := by
    ext atom
    simp only [Finset.mem_compl, R.mem_atomsThinIcc, Finset.mem_union,
      R.mem_atomsThinIoi, R.mem_atomsThinIio, empty, Finset.notMem_empty, not_false_eq_true,
      true_and, ThinLayer.Le, ThinLayer.Lt]
    omega
  refine ⟨?_, partition, ?_, ?_⟩
  · ext atom
    simp only [R.mem_survivors, empty, Finset.notMem_empty, not_false_eq_true, Finset.mem_univ]
  · rw [partition]
    exact Finset.subset_union_left
  · ext atom
    simp only [Finset.mem_sdiff, Finset.mem_compl, R.mem_atomsThinIcc,
      R.mem_atomsThinIoi, R.mem_atomsThinIio, empty, Finset.notMem_empty, not_false_eq_true,
      true_and, ThinLayer.Le, ThinLayer.Lt]
    simp only [ThinLayer.Le] at ordered
    omega

/-- A closed interval of actual thin layers is parent-convex; the
empty further-deletion set ensures that intermediate atoms are present. -/
theorem q1215_actual_thin_band_parent_convex (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) :
    ∀ a ∈ R.atomsThinIcc lower upper, ∀ b ∈ R.atomsThinIcc lower upper, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b →
        c ∈ R.atomsThinIcc lower upper := by
  intro a aInside b bInside c first second
  have aUpper := ((R.mem_atomsThinIcc lower upper a).mp aInside).2.2
  have bLower := ((R.mem_atomsThinIcc lower upper b).mp bInside).2.1
  apply (R.mem_atomsThinIcc lower upper c).mpr
  refine ⟨by simp [empty], ?_, ?_⟩
  · exact ThinLayer.le_trans bLower (q1215_thin_parent_path_order M R ordered second)
  · exact ThinLayer.le_trans (q1215_thin_parent_path_order M R ordered first) aUpper

/-- The actual full source and its thin order derive both complementary
UP/DOWN entry conditions, rather than assuming them as output guards. -/
theorem q1215_actual_thin_band_no_fixed_sides
    (path : M.LinePathWellFormed) (full : M.IsFull) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) (loHi : lower.Le upper) :
    M.NoCTopFixedEndIn (R.atomsThinIcc lower upper)ᶜ (R.atomsThinIoi upper) ∧
    M.NoCBottomFixedEndIn
      ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)
      ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper) := by
  classical
  obtain ⟨_, _partition, aboveInside, remainder⟩ :=
    q1215_actual_thin_band_partition M R empty lower upper loHi
  have originalNoFixed (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact M.isFull_iff_no_fixedEnd.mp full _
  constructor
  · intro p member kind side fixed
    obtain ⟨b, _, absent, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path (Finset.subset_univ _)
        kind side (aboveInside member) (originalNoFixed p) fixed
    have along := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
    have mono := q1215_thin_parent_path_order M R ordered along
    have high := ((R.mem_atomsThinIoi upper _).mp member).2
    apply absent
    apply aboveInside
    exact (R.mem_atomsThinIoi upper b).mpr
      ⟨by simp [empty], ThinLayer.lt_of_lt_of_le high mono⟩
  · rw [remainder]
    intro p member kind side fixed
    obtain ⟨b, _, absent, parent, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path (Finset.subset_univ _)
        kind side member (originalNoFixed p) fixed
    have along := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
    have mono := q1215_thin_parent_path_order M R ordered along
    have low := ((R.mem_atomsThinIio lower _).mp member).2
    apply absent
    exact (R.mem_atomsThinIio lower b).mpr
      ⟨by simp [empty], ThinLayer.lt_of_le_of_lt mono low⟩

end Boltzmann.Molecule.RawIncidence
