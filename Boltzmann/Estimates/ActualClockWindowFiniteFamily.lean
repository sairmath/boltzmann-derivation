module

public import Boltzmann.Estimates.ActualClockWindowDescent
public import Mathlib.Data.List.Basic

/-!
# The literal original window list as a finite family

The complete actual-word consumer uses these two exact list/index bridges.
No windows, endpoint identifications, gain bounds or source laws are supplied
as new premises. Both orientations and repeated list entries remain literal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualClockWindowDescent

open Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers

noncomputable section

/-- Finite indexing is exactly the original list conjunction. -/
theorem clockWindowsHold_iff_get {data : MoleculeData} (epsilon : ℝ)
    (time : data.incidence.Atom → ℝ) (windows : List (ClockWindow data)) :
    clockWindowsHold epsilon time windows ↔
      ∀ i : Fin windows.length,
        |time (windows.get i).1 - time (windows.get i).2.1| ≤
          epsilon ^ (windows.get i).2.2 := by
  exact List.forall_mem_iff_get

/-- Every decoded survivor is still its own original window, with both
literal original endpoints, the original exponent, and original clocks. -/
theorem clockWindowsHold_surviving_original
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (windows : List (ClockWindow source)) (epsilon : ℝ)
    (time : source.incidence.Atom → ℝ)
    (h : clockWindowsHold (data := source) epsilon time windows) :
    ∀ i : Fin (survivingClockWindows source wf site windows).length,
      |time (generalCutOutputAtomEquiv source wf (Finset.univ.erase site) true
          ((survivingClockWindows source wf site windows).get i).1).val -
        time (generalCutOutputAtomEquiv source wf (Finset.univ.erase site) true
          ((survivingClockWindows source wf site windows).get i).2.1).val| ≤
        epsilon ^ ((survivingClockWindows source wf site windows).get i).2.2 := by
  intro i
  let survivor := (survivingClockWindows source wf site windows).get i
  let j := fun atom =>
    (generalCutOutputAtomEquiv source wf (Finset.univ.erase site) true atom).val
  have member : survivor ∈ survivingClockWindows source wf site windows := List.get_mem _ _
  have mapped : (j survivor.1, j survivor.2.1, survivor.2.2) ∈
      (survivingClockWindows source wf site windows).map
        (fun window => (j window.1, j window.2.1, window.2.2)) :=
    List.mem_map.mpr ⟨survivor, member, rfl⟩
  rw [survivingClockWindows_map_original] at mapped
  exact h _ (List.mem_filter.mp mapped).1

end

end Boltzmann.Estimates.ActualClockWindowDescent
