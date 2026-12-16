module

public import Boltzmann.Estimates.Prop1217ActualFreeWeakCount
public import Boltzmann.Estimates.Prop1215ActualOrderedRegionReaders
public import Boltzmann.Estimates.Prop1215ActualPartitionOrder

/-!
# Original weak counts control the same actual band and surviving lower set

The original V is read literally in the convex actual free band. Its
entire physical weak count, including all unordered pairs, is unchanged.
After the actual boundary cuts have removed the isolated selection, the
literal terminal lower set and every retained subset lie in that same V.
Monotonicity therefore pays their count with the original physical count,
without a native weak-count or remaining-alternative oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The exact actual ordered free band has the same entire weak count
on its literal original V under the original physical output reader. -/
theorem q1217_actual_ordered_band_weak_count_eq
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let nativeD := p1218_actual_output_splittingData data wf A true D
    free.incidence.definition1216WeakDegeneracyCount nativeD C.bandV =
      data.incidence.definition1216WeakDegeneracyCount D
        (data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y) := by
  classical
  intro A free C nativeD
  let originalV := data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y
  have inside : originalV ⊆ A :=
    (data.incidence.ud_definition1214LayerV_subset wf.linePathWellFormed.bondOrientation R lower upper Y).trans
      (R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt zetaOrdered))
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  have exactCount := q1217_actual_free_convex_weak_count_eq data wf A originalV inside convex D
  obtain ⟨_, _, _, _, _, _, reader⟩ :=
    q1215_actual_ordered_band_region_readers data wf R empty lower upper Y ordered zetaOrdered yMiddle
  have regions : C.bandV = Finset.univ.filter
      (fun a => (generalCutOutputAtomEquiv data wf A true a).val ∈ originalV) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact reader a
  rw [regions]
  exact exactCount

/-- The actual terminal lower set after removing the isolated selection,
and any further retained subset, use no more original weak objects. -/
theorem q1217_actual_retained_lower_weak_count_le
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ S Z : Finset free.incidence.Atom, S ⊆ C.band \ C.isolated →
      free.incidence.definition1216WeakDegeneracyCount nativeD (C.downSet S ∩ Z) ≤
        data.incidence.definition1216WeakDegeneracyCount D
          (data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y) := by
  intro A free C nativeD S Z inside
  obtain ⟨_, _, _, _, yReader, middleReader, _⟩ :=
    q1215_actual_ordered_band_region_readers data wf R empty lower upper Y ordered zetaOrdered yMiddle
  have middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU :=
    fun a member => (middleReader a).mpr (yMiddle ((yReader a).mp member))
  have subset : C.downSet S ∩ Z ⊆ C.bandV := by
    intro a member
    have inDown := (Finset.mem_inter.mp member).1
    rw [q1215_actual_downSet_eq C zetaOrdered middle (inside.trans Finset.sdiff_subset)] at inDown
    have present := Finset.mem_inter.mp (Finset.mem_sdiff.mp inDown).1
    have notIsolated := (Finset.mem_sdiff.mp (inside present.1)).2
    by_contra outsideV
    exact notIsolated (Finset.mem_sdiff.mpr ⟨present.2, outsideV⟩)
  have count := definition1216_weakDegeneracyCount_mono (D := nativeD) subset
  rw [q1217_actual_ordered_band_weak_count_eq data wf R empty lower upper Y ordered zetaOrdered yMiddle D] at count
  exact count

end Boltzmann.HardSphere
