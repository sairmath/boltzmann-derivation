module

public import Boltzmann.Estimates.Prop1217ActualBandWeakCount
public import Boltzmann.Estimates.Prop1215ActualBoundaryYInvariant

/-!
# Original weak counts and the remaining alternative on actual boundary traces

The two genuine recorded boundary sweeps prove that their terminal state
lies in the same band with the original isolated components removed.
Hence its retained lower set has no more weak atoms or pairs than the
original V under the same physical data. Failure of the original weak
branch then yields exactly the alternative needed by the actual tail,
without assuming a native count or a native remaining alternative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The actual two boundary traces themselves supply containment in the
original V, for weak counting on every subsequently retained lower set. -/
theorem q1217_actual_boundary_retained_weak_count_le
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ (S T Z : Finset free.incidence.Atom) (cuts closingCuts : List free.incidence.Atom),
      free.incidence.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
        (Finset.univ \ C.outside) cuts S →
      free.incidence.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
        (S \ C.isolated) closingCuts T →
      free.incidence.definition1216WeakDegeneracyCount nativeD (C.downSet T ∩ Z) ≤
        data.incidence.definition1216WeakDegeneracyCount D
          (data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y) := by
  intro A free C nativeD S T Z cuts closingCuts first last
  obtain ⟨_, _, _, whole⟩ := q1215_actual_free_band_thin_source data wf full R ordered lower upper
  have inBand : S ⊆ C.band :=
    first.remaining_subset.trans (q1215_after_middle_subset_option1_band free.incidence C whole)
  have terminalInside : T ⊆ C.band \ C.isolated := by
    intro a member
    obtain ⟨earlier, retained⟩ := Finset.mem_sdiff.mp (last.remaining_subset member)
    exact Finset.mem_sdiff.mpr ⟨inBand earlier, retained⟩
  exact q1217_actual_retained_lower_weak_count_le data wf R empty lower upper Y ordered
    zetaOrdered yMiddle D T Z terminalInside

/-- If the original small-G/large-weak-count branch fails, the very same
actual boundary survivor satisfies the tail's remaining alternative. -/
theorem q1217_actual_boundary_remaining_alternative
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    {d : ℕ} (D : data.incidence.SplittingData d) (cTwo cThree rho : ℝ)
    (notWeak : ¬ ((data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation
        R lower upper Y : ℝ) ≤ cThree⁻¹ * rho ∧
      cTwo⁻¹ * rho ≤ (data.incidence.definition1216WeakDegeneracyCount D
        (data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y) : ℝ))) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ (S T Z : Finset free.incidence.Atom) (cuts closingCuts : List free.incidence.Atom),
      free.incidence.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
        (Finset.univ \ C.outside) cuts S →
      free.incidence.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
        (S \ C.isolated) closingCuts T →
      free.incidence.proposition1217RemainingAlternative nativeD (C.downSet T ∩ Z)
        (data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower upper Y)
        cTwo cThree rho := by
  intro A free C nativeD S T Z cuts closingCuts first last
  have alternative := proposition1217_remainingAlternative_of_not_hypotheses notWeak
  rcases alternative with large | small
  · exact Or.inl large
  · apply Or.inr
    have count := q1217_actual_boundary_retained_weak_count_le data wf full R empty lower upper Y
      ordered zetaOrdered yMiddle D S T Z cuts closingCuts first last
    have countReal : (free.incidence.definition1216WeakDegeneracyCount nativeD (C.downSet T ∩ Z) : ℝ) ≤
        (data.incidence.definition1216WeakDegeneracyCount D
          (data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y) : ℝ) := by
      exact_mod_cast count
    exact countReal.trans_lt small

end Boltzmann.HardSphere
