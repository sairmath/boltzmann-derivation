module

public import Boltzmann.Molecule.ActualTerminalAtomPartition
public import Boltzmann.Molecule.ActualBothChildClassAllocation

/-!
# Exact original class splitting through both actual child trees

The actual terminal atom fiber in either summand is exactly the original
image of that child's actual terminal fiber. Thus split ORIGINAL maximal
classes at a cut are the union of the classes mixed by those two families
of lifted original selections. Classes already affected by the first cut
are split, since selected and unselected original atoms have literal inl
and inr owners, even when the original class has only one bond.

This uses Definition 8.16's existing CutTree/complete-component carriers.
It does not identify a child canonical maximal-class family or prove a
source measure, consumed-mask identity, or full operation composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalCutClass

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualBothChildClassAllocation
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

/-- Decoding an actual free-child atom puts its owner in the literal
free summand, with its own recursively computed terminal unchanged. -/
theorem terminalOfOriginalAtom_inl
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    terminalOfOriginalAtom (.cut selection free fixed)
        (generalCutOutputAtomEquiv data wf selection true atom).val =
      Sum.inl (terminalOfOriginalAtom free atom) := by
  obtain ⟨⟨terminal, original⟩, rfl⟩ := (terminalAtomSigmaEquiv free).surjective atom
  rw [← terminalAtomSigmaEquiv_inl selection free fixed terminal original,
    terminalOfOriginalAtom_sigma, terminalOfOriginalAtom_sigma]

/-- Decoding an actual fixed-child atom retains its literal fixed summand. -/
theorem terminalOfOriginalAtom_inr
    (atom : (generalCutOutputData data wf selection false).incidence.Atom) :
    terminalOfOriginalAtom (.cut selection free fixed)
        (generalCutOutputAtomEquiv data wf selection false atom).val =
      Sum.inr (terminalOfOriginalAtom fixed atom) := by
  obtain ⟨⟨terminal, original⟩, rfl⟩ := (terminalAtomSigmaEquiv fixed).surjective atom
  rw [← terminalAtomSigmaEquiv_inr selection free fixed terminal original,
    terminalOfOriginalAtom_sigma, terminalOfOriginalAtom_sigma]

/-- Parent terminal fibers are the exact lifted actual free-child fibers,
not selections supplied by a caller or reconstructed by cardinality. -/
theorem terminalAtomFiber_inl (terminal : TerminalComponent free) :
    terminalAtomFiber (.cut selection free fixed) (Sum.inl terminal) =
      originalChildSelection data wf selection true (terminalAtomFiber free terminal) := by
  ext atom
  constructor
  · intro member
    have owns := (mem_terminalAtomFiber (.cut selection free fixed) (Sum.inl terminal) atom).mp
      member
    obtain ⟨side, rfl⟩ := (generalCutOutputAtomSumEquiv data wf selection).surjective atom
    cases side with
    | inl child =>
        change terminalOfOriginalAtom (.cut selection free fixed)
          (generalCutOutputAtomEquiv data wf selection true child).val = Sum.inl terminal at owns
        rw [terminalOfOriginalAtom_inl] at owns
        exact Finset.mem_image.mpr ⟨child,
          (mem_terminalAtomFiber free terminal child).mpr (Sum.inl.inj owns), rfl⟩
    | inr child =>
        change terminalOfOriginalAtom (.cut selection free fixed)
          (generalCutOutputAtomEquiv data wf selection false child).val = Sum.inl terminal at owns
        rw [terminalOfOriginalAtom_inr] at owns
        cases owns
  · intro member
    obtain ⟨child, selected, rfl⟩ := Finset.mem_image.mp member
    apply (mem_terminalAtomFiber (.cut selection free fixed) (Sum.inl terminal) _).mpr
    rw [terminalOfOriginalAtom_inl, (mem_terminalAtomFiber free terminal child).mp selected]

/-- The fixed-child fiber uses its actual decoder, including all inherited
fixed-side descendants and atom-empty terminal indices. -/
theorem terminalAtomFiber_inr (terminal : TerminalComponent fixed) :
    terminalAtomFiber (.cut selection free fixed) (Sum.inr terminal) =
      originalChildSelection data wf selection false (terminalAtomFiber fixed terminal) := by
  ext atom
  constructor
  · intro member
    have owns := (mem_terminalAtomFiber (.cut selection free fixed) (Sum.inr terminal) atom).mp
      member
    obtain ⟨side, rfl⟩ := (generalCutOutputAtomSumEquiv data wf selection).surjective atom
    cases side with
    | inl child =>
        change terminalOfOriginalAtom (.cut selection free fixed)
          (generalCutOutputAtomEquiv data wf selection true child).val = Sum.inr terminal at owns
        rw [terminalOfOriginalAtom_inl] at owns
        cases owns
    | inr child =>
        change terminalOfOriginalAtom (.cut selection free fixed)
          (generalCutOutputAtomEquiv data wf selection false child).val = Sum.inr terminal at owns
        rw [terminalOfOriginalAtom_inr] at owns
        exact Finset.mem_image.mpr ⟨child,
          (mem_terminalAtomFiber fixed terminal child).mpr (Sum.inr.inj owns), rfl⟩
  · intro member
    obtain ⟨child, selected, rfl⟩ := Finset.mem_image.mp member
    apply (mem_terminalAtomFiber (.cut selection free fixed) (Sum.inr terminal) _).mpr
    rw [terminalOfOriginalAtom_inr, (mem_terminalAtomFiber fixed terminal child).mp selected]

/-- Exact two-sided union on the SAME original maximal-class carrier.
This does not assume a correspondence to child canonical classes. -/
theorem originalClassSplit_cut_iff (edgeClass : data.incidence.MaximalOvSegment) :
    OriginalClassSplit (.cut selection free fixed) edgeClass ↔
      (∃ terminal : TerminalComponent free,
        OriginalClassAffected wf.linePathWellFormed
          (originalChildSelection data wf selection true (terminalAtomFiber free terminal))
          edgeClass) ∨
      (∃ terminal : TerminalComponent fixed,
        OriginalClassAffected wf.linePathWellFormed
          (originalChildSelection data wf selection false (terminalAtomFiber fixed terminal))
          edgeClass) := by
  rw [originalClassSplit_iff_exists_affected]
  constructor
  · rintro ⟨terminal, affected⟩
    cases terminal with
    | inl terminal =>
        exact Or.inl ⟨terminal, by simpa only [terminalAtomFiber_inl] using affected⟩
    | inr terminal =>
        exact Or.inr ⟨terminal, by simpa only [terminalAtomFiber_inr] using affected⟩
  · rintro (⟨terminal, affected⟩ | ⟨terminal, affected⟩)
    · exact ⟨Sum.inl terminal, by simpa only [terminalAtomFiber_inl] using affected⟩
    · exact ⟨Sum.inr terminal, by simpa only [terminalAtomFiber_inr] using affected⟩

/-- Every class affected by the actual first cut is genuinely terminal-split:
its selected and unselected original atoms lie in different sum branches. -/
theorem originalClassAffected_split_cut (edgeClass : data.incidence.MaximalOvSegment)
    (affected : OriginalClassAffected wf.linePathWellFormed selection edgeClass) :
    OriginalClassSplit (.cut selection free fixed) edgeClass := by
  obtain ⟨⟨first, firstIncident, firstSelected⟩,
    ⟨second, secondIncident, secondOutside⟩⟩ := affected
  let firstChild := (generalCutOutputAtomEquiv data wf selection true).symm
    ⟨first, by simp only [firstSelected, decide_true]⟩
  let secondChild := (generalCutOutputAtomEquiv data wf selection false).symm
    ⟨second, by simp only [secondOutside, decide_false]⟩
  have firstRead : (generalCutOutputAtomEquiv data wf selection true firstChild).val = first :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv data wf selection true).apply_symm_apply _)
  have secondRead : (generalCutOutputAtomEquiv data wf selection false secondChild).val = second :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv data wf selection false).apply_symm_apply _)
  have firstOwner : terminalOfOriginalAtom (.cut selection free fixed) first =
      Sum.inl (terminalOfOriginalAtom free firstChild) :=
    (congrArg (terminalOfOriginalAtom (.cut selection free fixed)) firstRead.symm).trans
      (terminalOfOriginalAtom_inl selection free fixed firstChild)
  have secondOwner : terminalOfOriginalAtom (.cut selection free fixed) second =
      Sum.inr (terminalOfOriginalAtom fixed secondChild) :=
    (congrArg (terminalOfOriginalAtom (.cut selection free fixed)) secondRead.symm).trans
      (terminalOfOriginalAtom_inr selection free fixed secondChild)
  refine ⟨first, firstIncident, second, secondIncident, ?_⟩
  intro sameOwner
  have impossible := firstOwner.symm.trans (sameOwner.trans secondOwner)
  cases impossible

end

end Boltzmann.Molecule.ActualTerminalCutClass
