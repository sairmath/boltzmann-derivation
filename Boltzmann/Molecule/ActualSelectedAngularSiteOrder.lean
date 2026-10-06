module

public import Boltzmann.Molecule.ActualMixedSelectedTerminalMap
public import Boltzmann.Molecule.MixedSelectedAngularCoordinates
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Literal original sites in the actual selected angular coordinate order

Index zero is the current selected C/O site. Successors descend through the
literal FREE atom decoder; kept nodes only apply that decoder. Thus the order
is the head-first order of the existing angularCoordinates chart, not a
permutation chosen from equality of cardinalities or terminal chronology.

The resulting map is proved injective and exhausts the actual selected atom
finset. Composing it with the existing actual owner equivalence gives the
selected terminal index. No kernel, flux, source law or full test is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedAngularSiteOrder

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedTerminalMap
open ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition ActualTerminalCutClass
open MixedSelectedAngularCoordinates ActualNormalThreeAngularChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

noncomputable section

private def freeAtomEmbedding (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) :
    (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom ↪
      data.incidence.Atom where
  toFun atom := (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val
  inj' _ _ same := (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true).injective
    (Subtype.ext same)

private theorem freeAtom_ne_site (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom) :
    freeAtomEmbedding data wf site atom ≠ site := by
  have included := of_decide_eq_true
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
  exact (Finset.mem_erase.mp included).1

/-- The actual original atom attached to this selected angular coordinate.
Every selected constructor prepends its own site; all tails use the same
actual free-child decoder, including through intervening kept kernels. -/
def selectedAtomAt {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    Fin (selectedCount selection) → data.incidence.Atom :=
  match selection with
  | .leaf _ _ => Fin.elim0
  | .normalKeep deletion _ _ next =>
      fun index => freeAtomEmbedding _ deletion.sourceWellFormed deletion.site.atom
        (selectedAtomAt next index)
  | .normalSelect deletion _ _ next =>
      Fin.cons deletion.site.atom (fun index =>
        freeAtomEmbedding _ deletion.sourceWellFormed deletion.site.atom (selectedAtomAt next index))
  | .sameSideTwo deletion _ _ _ next =>
      fun index => freeAtomEmbedding _ deletion.sourceWellFormed deletion.site.atom
        (selectedAtomAt next index)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ next =>
      fun index => freeAtomEmbedding _ deletion.sourceWellFormed deletion.site.atom
        (selectedAtomAt next index)
  | .collisionKeep wf site _ _ _ next =>
      fun index => freeAtomEmbedding _ wf site (selectedAtomAt next index)
  | .collisionSelect wf site _ _ _ next =>
      Fin.cons site (fun index => freeAtomEmbedding _ wf site (selectedAtomAt next index))

theorem selectedAtomAt_mem {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    ∀ index, selectedAtomAt selection index ∈ selectedOriginalAtoms selection := by
  induction selection with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | normalKeep deletion shape free next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩
  | normalSelect deletion shape free next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact Finset.mem_insert_self _ _
      | succ index =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩)
  | sameSideTwo deletion shape sameSide free next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩
  | collisionKeep wf site kind shape free next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩
  | collisionSelect wf site kind shape free next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact Finset.mem_insert_self _ _
      | succ index =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨selectedAtomAt next index, ih index, rfl⟩)

theorem selectedAtomAt_injective {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    Function.Injective (selectedAtomAt selection) := by
  induction selection with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | normalKeep deletion shape free next ih =>
      exact (freeAtomEmbedding _ deletion.sourceWellFormed deletion.site.atom).injective.comp ih
  | normalSelect deletion shape free next ih =>
      apply Fin.cons_injective_of_injective
      · rintro ⟨index, same⟩
        exact freeAtom_ne_site _ deletion.sourceWellFormed deletion.site.atom
          (selectedAtomAt next index) same
      · exact (freeAtomEmbedding _ deletion.sourceWellFormed deletion.site.atom).injective.comp ih
  | sameSideTwo deletion shape sameSide free next ih =>
      exact (freeAtomEmbedding _ deletion.sourceWellFormed deletion.site.atom).injective.comp ih
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      exact (freeAtomEmbedding _ deletion.sourceWellFormed deletion.site.atom).injective.comp ih
  | collisionKeep wf site kind shape free next ih =>
      exact (freeAtomEmbedding _ wf site).injective.comp ih
  | collisionSelect wf site kind shape free next ih =>
      apply Fin.cons_injective_of_injective
      · rintro ⟨index, same⟩
        exact freeAtom_ne_site _ wf site (selectedAtomAt next index) same
      · exact (freeAtomEmbedding _ wf site).injective.comp ih

private theorem selectedAtomAt_exhausts {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    ∀ atom ∈ selectedOriginalAtoms selection, ∃ index, selectedAtomAt selection index = atom := by
  induction selection with
  | leaf _ _ => intro atom member; exact False.elim (Finset.notMem_empty atom member)
  | normalKeep deletion shape free next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (freeAtomEmbedding _ deletion.sourceWellFormed
        deletion.site.atom) readback).trans same⟩
  | normalSelect deletion shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with same | member
      · exact ⟨(0 : Fin (selectedCount next + 1)), same.symm⟩
      · obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
        obtain ⟨index, readback⟩ := ih child selected
        exact ⟨index.succ, (congrArg (freeAtomEmbedding _ deletion.sourceWellFormed
          deletion.site.atom) readback).trans same⟩
  | sameSideTwo deletion shape sameSide free next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (freeAtomEmbedding _ deletion.sourceWellFormed
        deletion.site.atom) readback).trans same⟩
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (freeAtomEmbedding _ deletion.sourceWellFormed
        deletion.site.atom) readback).trans same⟩
  | collisionKeep wf site kind shape free next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (freeAtomEmbedding _ wf site) readback).trans same⟩
  | collisionSelect wf site kind shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with same | member
      · exact ⟨(0 : Fin (selectedCount next + 1)), same.symm⟩
      · obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
        obtain ⟨index, readback⟩ := ih child selected
        exact ⟨index.succ, (congrArg (freeAtomEmbedding _ wf site) readback).trans same⟩

/-- The forward map is the literal recursive site order; surjectivity is
proved by following actual insert/map membership, not by cardinality. -/
def selectedAtomEquiv {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    Fin (selectedCount selection) ≃ ↥(selectedOriginalAtoms selection) :=
  Equiv.ofBijective (fun index => ⟨selectedAtomAt selection index, selectedAtomAt_mem selection index⟩)
    ⟨fun _ _ same => selectedAtomAt_injective selection (congrArg Subtype.val same), by
      intro atom
      obtain ⟨index, same⟩ := selectedAtomAt_exhausts selection atom.val atom.property
      exact ⟨index, Subtype.ext same⟩⟩

theorem selectedAtomEquiv_apply {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (index : Fin (selectedCount selection)) :
    (selectedAtomEquiv selection index).val = selectedAtomAt selection index := rfl

/-- Exact selected-terminal indexing by the SAME angular sites and actual
terminal ownership, without changing the complete terminal carrier. -/
def selectedTerminalEquiv {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    Fin (selectedCount selection) ≃ ↥(selectedTerminalComponents selection) :=
  (selectedAtomEquiv selection).trans (selectedAtomTerminalEquiv selection)

theorem selectedTerminalEquiv_apply {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (index : Fin (selectedCount selection)) :
    (selectedTerminalEquiv selection index).val =
      terminalOfOriginalAtom tree (selectedAtomAt selection index) := rfl

/-- Every atom of the indexed actual terminal decodes to this very original
angular site. No representative atom is selected from an equal-cardinality set. -/
theorem selectedTerminalEquiv_atom_decode {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (index : Fin (selectedCount selection))
    (atom : (terminalData tree (selectedTerminalEquiv selection index).val).incidence.Atom) :
    terminalAtomSigmaEquiv tree ⟨(selectedTerminalEquiv selection index).val, atom⟩ =
      selectedAtomAt selection index :=
  (ActualMixedSelectedTerminalMap.selectedTerminalAtom_decode selection
    (selectedTerminalEquiv selection index) atom).trans
      (congrArg Subtype.val ((selectedAtomTerminalEquiv selection).symm_apply_apply
        (selectedAtomEquiv selection index)))

private theorem angular_prepend_readback (n d : ℕ)
    (head : AngularVariables d) (tail : Fin n → AngularVariables d) :
    let chart := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => AngularVariables d) 0
    chart.symm (head, tail) 0 = head ∧
      ∀ index : Fin n, chart.symm (head, tail) index.succ = tail index := by
  dsimp only
  have readback := (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) => AngularVariables d) 0).apply_symm_apply (head, tail)
  constructor
  · exact congrArg Prod.fst readback
  · intro index
    exact congrFun (congrArg Prod.snd readback) index

section SelectedO

variable {source target : MoleculeData} (deletion : ODeletion source target)
  (shape : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
  (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)) (next : Selection free)

theorem selectedAtomAt_normalSelect :
    selectedAtomAt (.normalSelect deletion shape free next)
        (0 : Fin (selectedCount next + 1)) = deletion.site.atom ∧
      ∀ index : Fin (selectedCount next),
        selectedAtomAt (.normalSelect deletion shape free next) index.succ =
          (generalCutOutputAtomEquiv source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true (selectedAtomAt next index)).val :=
  ⟨rfl, fun _ => rfl⟩

theorem selectedTerminalEquiv_normalSelect :
    (selectedTerminalEquiv (.normalSelect deletion shape free next)
        (0 : Fin (selectedCount next + 1))).val =
        terminalOfOriginalAtom (CutTree.cut (data := source)
          (wellFormed := deletion.sourceWellFormed) (Finset.univ.erase deletion.site.atom) free
          (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false))) deletion.site.atom ∧
      ∀ index : Fin (selectedCount next),
        (selectedTerminalEquiv (.normalSelect deletion shape free next) index.succ).val =
          Sum.inl ((selectedTerminalEquiv next index).val) := by
  refine ⟨rfl, ?_⟩
  intro index
  exact terminalOfOriginalAtom_inl (Finset.univ.erase deletion.site.atom) free _
    (selectedAtomAt next index)

/-- The selected O site at zero and the decoded sites at successors use
exactly these head/tail angular values in C2432's existing chart. -/
theorem angularCoordinates_normalSelect (d : ℕ)
    (theta : Angles (.normalSelect deletion shape free next) d) :
    angularCoordinates (.normalSelect deletion shape free next) d theta
        (0 : Fin (selectedCount next + 1)) = theta.1 ∧
      ∀ index : Fin (selectedCount next),
        angularCoordinates (.normalSelect deletion shape free next) d theta index.succ =
          angularCoordinates next d theta.2 index :=
  angular_prepend_readback (selectedCount next) d theta.1 (angularCoordinates next d theta.2)

end SelectedO

section SelectedC

variable {source : MoleculeData} (wf : source.WellFormed) (site : source.incidence.Atom)
  (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)
  (free : CutTree (generalCutOutputData source wf (Finset.univ.erase site) true)
    (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true)) (next : Selection free)

theorem selectedAtomAt_collisionSelect :
    selectedAtomAt (.collisionSelect wf site kind shape free next)
        (0 : Fin (selectedCount next + 1)) = site ∧
      ∀ index : Fin (selectedCount next),
        selectedAtomAt (.collisionSelect wf site kind shape free next) index.succ =
          (generalCutOutputAtomEquiv source wf (Finset.univ.erase site) true
            (selectedAtomAt next index)).val :=
  ⟨rfl, fun _ => rfl⟩

theorem selectedTerminalEquiv_collisionSelect :
    (selectedTerminalEquiv (.collisionSelect wf site kind shape free next)
        (0 : Fin (selectedCount next + 1))).val =
        terminalOfOriginalAtom (CutTree.cut (data := source) (wellFormed := wf)
          (Finset.univ.erase site) free
          (.leaf _ (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) false))) site ∧
      ∀ index : Fin (selectedCount next),
        (selectedTerminalEquiv (.collisionSelect wf site kind shape free next) index.succ).val =
          Sum.inl ((selectedTerminalEquiv next index).val) := by
  refine ⟨rfl, ?_⟩
  intro index
  exact terminalOfOriginalAtom_inl (Finset.univ.erase site) free _ (selectedAtomAt next index)

/-- C extraction has the SAME head-prepend angular convention as O,
while every intervening kept step remains inside the original continuation. -/
theorem angularCoordinates_collisionSelect (d : ℕ)
    (theta : Angles (.collisionSelect wf site kind shape free next) d) :
    angularCoordinates (.collisionSelect wf site kind shape free next) d theta
        (0 : Fin (selectedCount next + 1)) = theta.1 ∧
      ∀ index : Fin (selectedCount next),
        angularCoordinates (.collisionSelect wf site kind shape free next) d theta index.succ =
          angularCoordinates next d theta.2 index :=
  angular_prepend_readback (selectedCount next) d theta.1 (angularCoordinates next d theta.2)

end SelectedC

end

end Boltzmann.Molecule.ActualSelectedAngularSiteOrder
