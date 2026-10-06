module

public import Boltzmann.Molecule.ActualSelectedSpineParameterReader
public import Boltzmann.Molecule.ActualSelectedSpineOriginalFlux

/-!
# The actual selected parameter tuple has the selected original atom coordinates

The recursive occurrence carrier below is private. Its head is the actual
omitted atom, and every tail is transported by the actual free-child atom
embedding. The coordinate equivalence is therefore not chosen from an
equality of cardinalities. Kept operations preserve the tail coordinates.

The signed-clock readback is pointwise on every original raw state: it
uses only the literal free-reader time map. No contact, angular alignment,
fullness, source equality or Y-cover premise is added. Product-volume and
the eventual simultaneous Y-domain application are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedParameterCoordinates

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineParameterReader ActualSelectedSpineOriginalFlux
open ActualNativeKeptFreeReadback
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors

noncomputable section

attribute [local instance] Classical.propDecidable

private def freeAtomEmbedding (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :
    (generalCutOutputData data wf selection true).incidence.Atom ↪ data.incidence.Atom where
  toFun atom := (generalCutOutputAtomEquiv data wf selection true atom).val
  inj' _ _ same := (generalCutOutputAtomEquiv data wf selection true).injective
    (Subtype.ext same)

private theorem freeAtom_ne_site (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom) :
    freeAtomEmbedding data wf (Finset.univ.erase site) atom ≠ site := by
  have included := of_decide_eq_true
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
  exact (Finset.mem_erase.mp included).1

@[reducible] private def Occurrence {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) : Type :=
  match mask with
  | .leaf _ _ => PEmpty
  | .normalKeep _ _ _ _ next => Occurrence next
  | .normalSelect _ _ _ _ next => Unit ⊕ Occurrence next
  | .sameSideTwo _ _ _ _ _ next => Occurrence next
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => Occurrence next

private def occurrenceAtom {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine)
    (index : Occurrence mask) : data.incidence.Atom :=
  match mask with
  | .leaf _ _ => PEmpty.elim index
  | .normalKeep deletion _ _ _ next =>
      freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
        (occurrenceAtom next index)
  | .normalSelect deletion _ _ _ next =>
      match index with
      | .inl _ => deletion.site.atom
      | .inr tail =>
          freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
            (occurrenceAtom next tail)
  | .sameSideTwo deletion _ _ _ _ next =>
      freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
        (occurrenceAtom next index)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ _ next =>
      freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
        (occurrenceAtom next index)

private theorem occurrenceAtom_mem {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) :
    ∀ index, occurrenceAtom mask index ∈ selectedOriginalAtoms mask := by
  induction mask with
  | leaf _ _ => intro index; exact PEmpty.elim index
  | normalKeep deletion shape free rest next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨occurrenceAtom next index, ih index, rfl⟩
  | normalSelect deletion shape free rest next ih =>
      intro index
      cases index with
      | inl _ => exact Finset.mem_insert_self _ _
      | inr tail =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨occurrenceAtom next tail, ih tail, rfl⟩)
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨occurrenceAtom next index, ih index, rfl⟩
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨occurrenceAtom next index, ih index, rfl⟩

private theorem occurrenceAtom_injective {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) :
    Function.Injective (occurrenceAtom mask) := by
  induction mask with
  | leaf _ _ => intro index; exact PEmpty.elim index
  | normalKeep deletion shape free rest next ih =>
      intro first second same
      exact ih ((freeAtomEmbedding _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom)).injective same)
  | normalSelect deletion shape free rest next ih =>
      intro first second same
      cases first with
      | inl headUnit =>
          cases second with
          | inl other => cases headUnit; cases other; rfl
          | inr tail =>
              exact False.elim (freeAtom_ne_site _ deletion.sourceWellFormed
                deletion.site.atom (occurrenceAtom next tail) same.symm)
      | inr head =>
          cases second with
          | inl _ =>
              exact False.elim (freeAtom_ne_site _ deletion.sourceWellFormed
                deletion.site.atom (occurrenceAtom next head) same)
          | inr tail =>
              exact congrArg Sum.inr (ih ((freeAtomEmbedding _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom)).injective same))
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro first second same
      exact ih ((freeAtomEmbedding _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom)).injective same)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro first second same
      exact ih ((freeAtomEmbedding _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom)).injective same)

private theorem occurrenceAtom_surjective {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) :
    ∀ atom ∈ selectedOriginalAtoms mask, ∃ index, occurrenceAtom mask index = atom := by
  induction mask with
  | leaf _ _ => intro atom member; exact False.elim (Finset.notMem_empty atom member)
  | normalKeep deletion shape free rest next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (freeAtomEmbedding _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom)) readback).trans same⟩
  | normalSelect deletion shape free rest next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with same | member
      · exact ⟨Sum.inl (), same.symm⟩
      · obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
        obtain ⟨index, readback⟩ := ih child selected
        exact ⟨Sum.inr index, (congrArg (freeAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom)) readback).trans same⟩
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (freeAtomEmbedding _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom)) readback).trans same⟩
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (freeAtomEmbedding _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom)) readback).trans same⟩

private def occurrenceAtomEquiv {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) :
    Occurrence mask ≃ ↥(selectedOriginalAtoms mask) :=
  Equiv.ofBijective (fun index => ⟨occurrenceAtom mask index, occurrenceAtom_mem mask index⟩)
    ⟨fun _ _ same => occurrenceAtom_injective mask (congrArg Subtype.val same), by
      intro atom
      obtain ⟨index, same⟩ := occurrenceAtom_surjective mask atom.val atom.property
      exact ⟨index, Subtype.ext same⟩⟩

private def occurrenceValue {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ)
    (parameters : Parameters mask d) (index : Occurrence mask) : ℝ × Velocity d :=
  match mask with
  | .leaf _ _ => PEmpty.elim index
  | .normalKeep _ _ _ _ next => occurrenceValue next d parameters index
  | .normalSelect _ _ _ _ next =>
      match index with
      | .inl _ => parameters.1
      | .inr tail => occurrenceValue next d parameters.2 tail
  | .sameSideTwo _ _ _ _ _ next => occurrenceValue next d parameters index
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => occurrenceValue next d parameters index

private def parametersOfOccurrence {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ)
    (values : Occurrence mask → ℝ × Velocity d) : Parameters mask d :=
  match mask with
  | .leaf _ _ => PUnit.unit
  | .normalKeep _ _ _ _ next => parametersOfOccurrence next d values
  | .normalSelect _ _ _ _ next =>
      (values (Sum.inl ()), parametersOfOccurrence next d (fun index => values (Sum.inr index)))
  | .sameSideTwo _ _ _ _ _ next => parametersOfOccurrence next d values
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => parametersOfOccurrence next d values

private theorem parametersOfOccurrence_occurrenceValue
    {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) :
    ∀ parameters, parametersOfOccurrence mask d (occurrenceValue mask d parameters) = parameters := by
  induction mask with
  | leaf _ _ => intro parameters; exact Subsingleton.elim _ _
  | normalKeep _ _ _ _ next ih => exact ih
  | normalSelect _ _ _ _ next ih =>
      intro parameters
      exact Prod.ext rfl (ih parameters.2)
  | sameSideTwo _ _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ _ next ih => exact ih

private theorem occurrenceValue_parametersOfOccurrence
    {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) :
    ∀ values, occurrenceValue mask d (parametersOfOccurrence mask d values) = values := by
  induction mask with
  | leaf _ _ => intro values; funext index; exact PEmpty.elim index
  | normalKeep _ _ _ _ next ih => exact ih
  | normalSelect _ _ _ _ next ih =>
      intro values
      funext index
      cases index with
      | inl headUnit => cases headUnit; rfl
      | inr tail => exact congrFun (ih (fun child => values (Sum.inr child))) tail
  | sameSideTwo _ _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ _ next ih => exact ih

private def occurrenceParametersEquiv {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) :
    Parameters mask d ≃ (Occurrence mask → ℝ × Velocity d) where
  toFun := occurrenceValue mask d
  invFun := parametersOfOccurrence mask d
  left_inv := parametersOfOccurrence_occurrenceValue mask d
  right_inv := occurrenceValue_parametersOfOccurrence mask d

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- Literal atom-indexed coordinates for the selected time/partner tuple.
The inverse reads exactly the actual selected head and free-child images. -/
def parameterCoordinates (mask : Mask spine) (d : ℕ) :
    Parameters mask d ≃ (↥(selectedOriginalAtoms mask) → ℝ × Velocity d) :=
  (occurrenceParametersEquiv mask d).trans
    (Equiv.piCongrLeft' (fun _ : Occurrence mask => ℝ × Velocity d) (occurrenceAtomEquiv mask))

private theorem measurable_occurrenceValue (mask : Mask spine) (d : ℕ) :
    ∀ index, Measurable (fun parameters => occurrenceValue mask d parameters index) := by
  induction mask with
  | leaf _ _ => intro index; exact PEmpty.elim index
  | normalKeep _ _ _ _ next ih => exact ih
  | normalSelect _ _ _ _ next ih =>
      intro index
      cases index with
      | inl _ => exact measurable_fst
      | inr tail => exact (ih tail).comp measurable_snd
  | sameSideTwo _ _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ _ next ih => exact ih

private theorem measurable_parametersOfOccurrence (mask : Mask spine) (d : ℕ) :
    Measurable (parametersOfOccurrence mask d) := by
  induction mask with
  | leaf _ _ => exact measurable_const
  | normalKeep _ _ _ _ next ih => exact ih
  | normalSelect _ _ _ _ next ih =>
      exact (measurable_pi_apply (Sum.inl ())).prodMk
        (ih.comp (measurable_pi_iff.mpr (fun index => measurable_pi_apply (Sum.inr index))))
  | sameSideTwo _ _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ _ next ih => exact ih

theorem measurable_parameterCoordinates (mask : Mask spine) (d : ℕ) :
    Measurable (parameterCoordinates mask d) := by
  apply measurable_pi_iff.mpr
  intro atom
  exact measurable_occurrenceValue mask d ((occurrenceAtomEquiv mask).symm atom)

theorem measurable_parameterCoordinates_symm (mask : Mask spine) (d : ℕ) :
    Measurable (parameterCoordinates mask d).symm := by
  have reindex : Measurable (fun values : ↥(selectedOriginalAtoms mask) → ℝ × Velocity d =>
      fun index : Occurrence mask => values (occurrenceAtomEquiv mask index)) :=
    measurable_pi_iff.mpr (fun index => measurable_pi_apply (occurrenceAtomEquiv mask index))
  have same : (parameterCoordinates mask d).symm =
      fun values : ↥(selectedOriginalAtoms mask) → ℝ × Velocity d => parametersOfOccurrence mask d
        (fun index => values (occurrenceAtomEquiv mask index)) := by
    funext values
    apply congrArg (parametersOfOccurrence mask d)
    funext index
    simp only [Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  rw [same]
  exact (measurable_parametersOfOccurrence mask d).comp reindex

private theorem freeReader_clock (source : MoleculeData) (sourceWellFormed : source.WellFormed)
    (selection : Finset source.incidence.Atom) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (atom : (generalCutOutputData source sourceWellFormed selection true).incidence.Atom) :
    (freeReader source sourceWellFormed selection d state).2 atom =
      state.2 (freeAtomEmbedding source sourceWellFormed selection atom) := rfl

private theorem occurrenceValue_parameterReader_time (mask : Mask spine) (d : ℕ) :
    ∀ orientations state index,
      (occurrenceValue mask d (parameterReader mask orientations d state) index).1 =
        state.2 (occurrenceAtom mask index) := by
  induction mask with
  | leaf _ _ => intro orientations state index; exact PEmpty.elim index
  | normalKeep deletion shape free rest next ih =>
      intro orientations state index
      exact (ih orientations _ index).trans (freeReader_clock _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d state (occurrenceAtom next index))
  | normalSelect deletion shape free rest next ih =>
      intro orientations state index
      cases index with
      | inl _ => rfl
      | inr tail =>
          exact (ih orientations.2 _ tail).trans (freeReader_clock _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d state (occurrenceAtom next tail))
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro orientations state index
      exact (ih orientations _ index).trans (freeReader_clock _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d state (occurrenceAtom next index))
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro orientations state index
      exact (ih orientations _ index).trans (freeReader_clock _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d state (occurrenceAtom next index))

/-- The selected coordinate clocks are exactly the original signed clocks,
not merely an equicardinal list. This is pointwise and independent of the
orientation choice; no regular-contact or parameter-matching premise occurs. -/
theorem parameterCoordinates_parameterReader_time (mask : Mask spine)
    (orientations : Orientations mask) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (fun atom : ↥(selectedOriginalAtoms mask) =>
      (parameterCoordinates mask d (parameterReader mask orientations d state) atom).1) =
      (fun atom : ↥(selectedOriginalAtoms mask) => state.2 atom.val) := by
  funext atom
  change (occurrenceValue mask d (parameterReader mask orientations d state)
    ((occurrenceAtomEquiv mask).symm atom)).1 = state.2 atom.val
  rw [occurrenceValue_parameterReader_time]
  exact congrArg state.2 (congrArg Subtype.val ((occurrenceAtomEquiv mask).apply_symm_apply atom))

private theorem parameterCoordinates_symm_atomValues (mask : Mask spine) (d : ℕ)
    (values : data.incidence.Atom → ℝ × Velocity d) :
    (parameterCoordinates mask d).symm (fun atom => values atom.val) =
      parametersOfOccurrence mask d (fun index => values (occurrenceAtom mask index)) := by
  apply congrArg (parametersOfOccurrence mask d)
  funext index
  simp only [Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  rfl

section ConstructorReadback

variable {source target : MoleculeData} (deletion : ODeletion source target)

/-- The selected head of the inverse coordinate map is its actual original
site; the tail uses the literal free-child atom map, not a cardinality choice. -/
theorem parameterCoordinates_symm_normalSelect
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (rest : FreeSpine free) (next : Mask rest) (d : ℕ)
    (values : source.incidence.Atom → ℝ × Velocity d) :
    (parameterCoordinates (.normalSelect deletion shape free rest next) d).symm
      (fun atom => values atom.val) =
      (values deletion.site.atom, (parameterCoordinates next d).symm (fun atom =>
        values (generalCutOutputAtomEquiv source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true atom.val).val)) := by
  rw [parameterCoordinates_symm_atomValues,
    parameterCoordinates_symm_atomValues next d (fun atom =>
      values (generalCutOutputAtomEquiv source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true atom).val)]
  rfl

/-- A kept normal step contributes no selected coordinate and preserves the
exact free-child indexing in the inverse parameter map. -/
theorem parameterCoordinates_symm_normalKeep
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (rest : FreeSpine free) (next : Mask rest) (d : ℕ)
    (values : source.incidence.Atom → ℝ × Velocity d) :
    (parameterCoordinates (.normalKeep deletion shape free rest next) d).symm
      (fun atom => values atom.val) =
      (parameterCoordinates next d).symm (fun atom =>
        values (generalCutOutputAtomEquiv source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true atom.val).val) := by
  rw [parameterCoordinates_symm_atomValues,
    parameterCoordinates_symm_atomValues next d (fun atom =>
      values (generalCutOutputAtomEquiv source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true atom).val)]
  rfl

/-- Kept same-side-two native steps leave selected coordinates unchanged,
apart from their actual inherited original-atom decoder. -/
theorem parameterCoordinates_symm_sameSideTwo
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide :
      (∀ edge : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
        edge ∈ (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
        edge ∈ (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (rest : FreeSpine free) (next : Mask rest) (d : ℕ)
    (values : source.incidence.Atom → ℝ × Velocity d) :
    (parameterCoordinates (.sameSideTwo deletion shape sameSide free rest next) d).symm
      (fun atom => values atom.val) =
      (parameterCoordinates next d).symm (fun atom =>
        values (generalCutOutputAtomEquiv source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true atom.val).val) := by
  rw [parameterCoordinates_symm_atomValues,
    parameterCoordinates_symm_atomValues next d (fun atom =>
      values (generalCutOutputAtomEquiv source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true atom).val)]
  rfl

/-- Kept mixed-two native steps use the same actual free-child coordinate
transport; neither fixed end contributes a selected parameter. -/
theorem parameterCoordinates_symm_mixedTwo
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Port)
    (upperSide : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.portSide upper = .top)
    (lowerSide : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.portSide lower = .bottom)
    (upperFixed : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
      ((generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
          .nonemptyEnd .fixed)
    (lowerFixed : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
      ((generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
          .nonemptyEnd .fixed)
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (rest : FreeSpine free) (next : Mask rest) (d : ℕ)
    (values : source.incidence.Atom → ℝ × Velocity d) :
    (parameterCoordinates (.mixedTwo deletion shape upper lower upperSide lowerSide
      upperFixed lowerFixed free rest next) d).symm (fun atom => values atom.val) =
      (parameterCoordinates next d).symm (fun atom =>
        values (generalCutOutputAtomEquiv source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true atom.val).val) := by
  rw [parameterCoordinates_symm_atomValues,
    parameterCoordinates_symm_atomValues next d (fun atom =>
      values (generalCutOutputAtomEquiv source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true atom).val)]
  rfl

end ConstructorReadback

end

end Boltzmann.Molecule.ActualSelectedParameterCoordinates
