module

public import Boltzmann.Estimates.Prop1215OptionTwoCurrentComponentGeometry
public import Boltzmann.Estimates.Prop1215OptionTwoFixedRemainder
public import Boltzmann.Estimates.Prop1215OptionTwoFixedSingletonDown
public import Boltzmann.Estimates.Prop1215OptionTwoLocalFullFreeTree

/-!
# One actual sequential Option 2 component step

The relation records the printed current fixed/free decision, actual
general-cut output, original counted and recorded DOWN, and the exact
other output used next. Its producer derives all branch geometry and
preserves the invariants on that changing carrier. The actual carrier
strictly shrinks, supplying termination for sequential composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- One genuine component cut followed by its original DOWN. The fixed
branch retains its actual free complement; the free branch retains its
actual fixed complement. Whole-state equality identifies the latter's
selection with the same selected component. -/
inductive q1215OptionTwoActualComponentStep :
    (data : MoleculeData) → data.incidence.proposition1217UD →
    (Σ output : MoleculeData, output.incidence.proposition1217Tally) →
    (last : MoleculeData) → last.incidence.proposition1217UD → ℕ → Prop
  | fixed (data : MoleculeData) (wf : data.WellFormed)
      (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
      (c : data.incidence.BondComponent U.lower)
      (chosen : (data.incidence.udBondsBetween wf.linePathWellFormed.bondOrientation
        (data.incidence.componentOfClass U.lower c) U.upper).card = 1)
      (fin : DownState (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c)ᶜ false).incidence)
      (T : (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c)ᶜ false).incidence.proposition1217Tally)
      (run : (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c)ᶜ false).incidence.DownCountedRun
        (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c)ᶜ false).incidence.initialDownState fin 0 0 0)
      (finish : fin.remaining = ∅) (start : T.start = Finset.univ)
      (recorded : (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c)ᶜ false).incidence.proposition133DownRecordedRun
        (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c)ᶜ false).incidence.initialDownState T.steps fin) :
      q1215OptionTwoActualComponentStep data U
        ⟨generalCutOutputData data wf (data.incidence.componentOfClass U.lower c)ᶜ false, T⟩
        (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c)ᶜ true)
        (p1218_stageFour_free_partition data wf U whole (data.incidence.componentOfClass U.lower c)) 0
  | free (data : MoleculeData) (wf : data.WellFormed)
      (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
      (c : data.incidence.BondComponent U.lower)
      (chosen : (data.incidence.udBondsBetween wf.linePathWellFormed.bondOrientation
        (data.incidence.componentOfClass U.lower c) U.upper).card ≠ 1)
      (fin : DownState (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c) true).incidence)
      (T : (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c) true).incidence.proposition1217Tally)
      (run : (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c) true).incidence.DownCountedRun
        (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c) true).incidence.initialDownState fin 0 1 0)
      (finish : fin.remaining = ∅) (start : T.start = Finset.univ)
      (recorded : (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c) true).incidence.proposition133DownRecordedRun
        (generalCutOutputData data wf (data.incidence.componentOfClass U.lower c) true).incidence.initialDownState T.steps fin) :
      q1215OptionTwoActualComponentStep data U
        ⟨generalCutOutputData data wf (data.incidence.componentOfClass U.lower c) true, T⟩
        (generalCutOutputData data wf (U.afterFreeCut (data.incidence.componentOfClass U.lower c)).stateᶜ false)
        (p1218_actual_fixed_partition data wf (U.afterFreeCut (data.incidence.componentOfClass U.lower c))) 1

/-- The current local invariants construct one actual step, its original
singleton DOWN record, its exact actual next carrier and a strict decrease
of the native atom cardinality. -/
theorem q1215_option2_actual_component_step
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation U.lower)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (c : data.incidence.BondComponent U.lower) :
    ∃ (last : MoleculeData) (wfLast : last.WellFormed) (W : last.incidence.proposition1217UD)
        (entry : Σ output : MoleculeData, output.incidence.proposition1217Tally) (cost : ℕ),
      q1215OptionTwoActualComponentStep data U entry last W cost ∧
      W.state = Finset.univ ∧ last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ last.incidence.Parent a b) ∧
      last.incidence.r106IsFullIn W.state W.lower ∧
      last.incidence.IsForestIn wfLast.linePathWellFormed.bondOrientation W.lower ∧
      last.incidence.NoCTopFixedEndIn W.state W.upper ∧
      Fintype.card last.incidence.Atom < Fintype.card data.incidence.Atom ∧
      entry.2.start = Finset.univ ∧ entry.2.fourCount = cost ∧
      (∀ sa ∈ entry.2.steps, entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2) ∧
      (cost = 0 → ∀ sa ∈ entry.2.steps, entry.1.incidence.PieceIsThree sa.1 sa.2) := by
  classical
  let M := data.incidence
  let hbond := wf.linePathWellFormed.bondOrientation
  let A := M.componentOfClass U.lower c
  obtain ⟨nonempty, connected, convex, _complementConvex, componentForest, componentFull⟩ :=
    q1215_option2_current_component_geometry hbond U whole noReverse full forest c
  by_cases chosen : (M.udBondsBetween hbond A U.upper).card = 1
  · obtain ⟨e, boundary, incoming, _parentUpper⟩ := q1215_option2_current_fixed_boundary hbond U whole noReverse c chosen
    obtain ⟨fin, T, run, finish, start, recorded, four, shapes⟩ :=
      q1215_option2_actual_fixed_forest_down data wf regular noTwo hbond A connected componentFull componentForest e boundary incoming
    obtain ⟨wWhole, wForest, wFull, wDirection, wNoTop⟩ :=
      q1215_option2_actual_fixed_cut_remainder data wf hbond U whole noReverse full forest noTop A e boundary
    have smaller := (p1218_fixedCut_free_remainder_card data wf A nonempty).2
    exact ⟨generalCutOutputData data wf Aᶜ true, generalCutOutputData_wellFormed data wf Aᶜ true,
      p1218_stageFour_free_partition data wf U whole A, ⟨generalCutOutputData data wf Aᶜ false, T⟩, 0,
      .fixed data wf U whole c chosen fin T run finish start recorded,
      wWhole, generalCutOutputData_isRegular data wf Aᶜ regular true,
      p1218_actual_output_noTwoOvSegments data wf noTwo Aᶜ true,
      wDirection, wFull, wForest, wNoTop, smaller, start, four,
      fun sa member => Or.inl (shapes sa member), fun _ => shapes⟩
  · obtain ⟨fin, T, run, finish, start, recorded, four, shapes⟩ :=
      q1215_option2_actual_free_tree_down_of_carrier_full data wf regular noTwo
        A componentFull nonempty connected convex componentForest
    let after := U.afterFreeCut A
    let last := generalCutOutputData data wf after.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf after.stateᶜ false
    obtain ⟨wWhole, wForest, wFull, wDirection, wNoTop⟩ :=
      q1215_option2_actual_free_component_remainder data wf regular hbond U noReverse full forest noTop c
    have smaller : Fintype.card last.incidence.Atom < Fintype.card M.Atom := by
      let equiv : last.incidence.Atom ≃ M.AtomIn after.state := atoms.trans
        (Equiv.subtypeEquivRight (fun a => by simp only [decide_eq_false_iff_not, Finset.mem_compl, not_not]))
      have count : Fintype.card last.incidence.Atom = after.state.card :=
        (Fintype.card_congr equiv).trans (Fintype.card_coe _)
      have state : after.state = Finset.univ \ A := by change U.state \ A = _; rw [whole]
      rw [count, state, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      change Fintype.card M.Atom - A.card < Fintype.card M.Atom
      have positive : 0 < A.card := Finset.card_pos.mpr nonempty
      have bounded : A.card ≤ Fintype.card M.Atom := Finset.card_le_univ A
      omega
    exact ⟨last, generalCutOutputData_wellFormed data wf after.stateᶜ false,
      p1218_actual_fixed_partition data wf after, ⟨generalCutOutputData data wf A true, T⟩, 1,
      .free data wf U whole c chosen fin T run finish start recorded,
      wWhole, generalCutOutputData_isRegular data wf after.stateᶜ regular false,
      p1218_actual_output_noTwoOvSegments data wf noTwo after.stateᶜ false,
      wDirection, wFull, wForest, wNoTop, smaller, start, four, shapes, fun impossible => by omega⟩

end Boltzmann.HardSphere
