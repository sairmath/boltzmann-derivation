module

public import Boltzmann.Estimates.Prop1215ActualOrderedRegionReaders
public import Boltzmann.Estimates.Prop1215ActualLowerSourceComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageFourPhysicalWeakDegeneracy

/-!
# The actual boundary survivor has no more weak degeneracies than original V

The literal original Definition 12.14 V is retained through the actual
free-band atom reader. Every atom in the current lower partition belongs
to this original V because the isolated selection has been removed. Actual
convex physical transport creates no new weak atoms or pairs. Monotonicity
then bounds the same cleanup lower carrier by original V, under the SAME D.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The lower carrier of any retained actual boundary partition has weak
count bounded by original Definition 12.14 V under the same source D. -/
theorem q1218_actual_boundary_lower_weak_count_le
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    let bandD := p1218_actual_output_splittingData data wf A true D
    ∀ T E : Finset M.Atom, T ⊆ C.band \ C.isolated →
      M.definition1216WeakDegeneracyCount bandD (C.downSet T ∩ E) ≤
        data.incidence.definition1216WeakDegeneracyCount D source.bandV := by
  intro source A free C M bandD T E inside
  let atoms := generalCutOutputAtomEquiv data wf A true
  obtain ⟨_up, _down, _outside, _isolated, yReader, middleReader, vReader⟩ :=
    q1215_actual_ordered_band_region_readers data wf R empty lower upper Y ordered zetaOrdered yMiddle
  have nativeMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU := by
    intro a member
    exact (middleReader a).mpr (yMiddle ((yReader a).mp member))
  have nativeV : C.downSet T ⊆ C.bandV := by
    intro a lowerMember
    rw [Opt1Setup.bandV, definition1214LayerV, M.ud_mem_definition1214V]
    exact q1215_actual_lower_source_attachment C zetaOrdered nativeMiddle inside lowerMember
  have inclusion : C.downSet T ∩ E ⊆ Finset.univ.filter (fun a => (atoms a).val ∈ source.bandV) := by
    intro a member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (vReader a).mp (nativeV (Finset.mem_inter.mp member).1)⟩
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  exact (definition1216_weakDegeneracyCount_mono inclusion).trans
    (p1218_actual_free_convex_weak_count_le data wf A convex D source.bandV)

/-- The printed remaining alternative on original V implies the needed
alternative on the same actual retained lower carrier, without an output
weak-count assumption or replacing the source G or D. -/
theorem q1218_actual_boundary_source_remaining_alternative
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    let bandD := p1218_actual_output_splittingData data wf A true D
    ∀ (T E : Finset M.Atom), T ⊆ C.band \ C.isolated →
      ∀ (G : ℕ) (cTwo cThree rho : ℝ),
        data.incidence.proposition1217RemainingAlternative D source.bandV G cTwo cThree rho →
        M.proposition1217RemainingAlternative bandD (C.downSet T ∩ E) G cTwo cThree rho := by
  intro source A free C M bandD T E inside G cTwo cThree rho alternative
  rcases alternative with many | few
  · exact Or.inl many
  · have bound := q1218_actual_boundary_lower_weak_count_le data wf R empty lower upper Y
      ordered zetaOrdered yMiddle D T E inside
    exact Or.inr (lt_of_le_of_lt (Nat.cast_le.mpr bound) few)

end Boltzmann.HardSphere
