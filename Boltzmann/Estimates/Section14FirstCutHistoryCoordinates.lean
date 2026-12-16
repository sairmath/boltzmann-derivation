module

public import Boltzmann.Estimates.Section14FirstCutInternalBottom
public import Boltzmann.Molecule.ActualCutCopyStarCoverage
public import Boltzmann.Molecule.Definition812GeneralCutOrderedCoordinates
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation

/-!
# Actual first-cut history coordinates retaining all original clocks

A nonfixed bottom of the actual first remainder is its SAME inherited
original bottom. Every fixed bottom instead reads the supplied actual
ALL-fixed tuple. The resulting history map retains each of the first k
ordered phase pairs and signed times at the SAME numerical index.
This is the concrete H(phi,k) coordinate map for the original 14.28
backward source exchange; a reverse-step source equality is still separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutHistoryCoordinates

open Classical MeasureTheory Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutInheritedEnds GeneralCutStarData GeneralCutArity
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualInternalCopyRoute ActualCutCopyStarCoverage Section14FirstCutInternalBottom

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "wholePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutData_wellFormed data wf selection)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- Nonfixed remainder bottoms retain their literal original identity.
Internal affected nonfixed edges are TOP ends and cannot be such a bottom. -/
theorem nonfixed_remainder_bottom_inherited (bottom : (Fixed).BottomEnd)
    (nonfixed : bottom.val ∉ (Fixed).fixedEndEdges) :
    ∃ original : data.incidence.BottomEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      ((generalCutOutputRealization data wf selection false).bottomEndEquiv.symm bottom).val =
        generalCutBottomEndEmbedding hp ha selection original := by
  let r := generalCutOutputRealization data wf selection false
  let retained := r.bottomEndEquiv.symm bottom
  have nonfree : ¬ GeneralCutEdgeFree data wf selection retained.val.val :=
    of_decide_eq_false ((generalCutOutput_component_mem_iff data wf selection
      false retained.val.val).mp retained.property)
  have formEq : (Fixed).edgeForm bottom.val = (Whole).edgeForm retained.val.val := by
    calc
      _ = (Fixed).edgeForm (r.bottomEndEquiv retained).val := by rw [Equiv.apply_symm_apply]
      _ = _ := by rw [r.bottomEndEquiv_edge]; exact r.edgeForm_map _
  have nonfixedWhole : retained.val.val ∉ (Whole).fixedEndEdges := by
    intro fixed
    apply nonfixed
    rw [RawIncidence.mem_fixedEndEdges, formEq]
    exact ((Whole).mem_fixedEndEdges _).mp fixed
  have inherited : ∃ original : data.incidence.BottomEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      (generalCutBottomEndEmbedding hp ha selection original).val = retained.val.val := by
    have isBottom := retained.val.property
    obtain ⟨untouched | ⟨edgeClass, localEdge⟩, named⟩ :=
      (generalCutEdgeNaming hp ha selection).surjective retained.val.val
    · rw [← named] at isBottom nonfixedWhole
      have originalBottom : data.incidence.IsBottomEnd untouched.val := by
        rw [data.incidence.isBottomEnd_iff, data.incidence.mem_endEdges]
        change (generalCutRaw hp ha selection).IsBottomEnd
          (generalCutEdgeNaming hp ha selection (Sum.inl untouched)) at isBottom
        rw [RawIncidence.isBottomEnd_iff, RawIncidence.mem_endEdges,
          generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at isBottom
        exact isBottom
      have originalNonfixed : untouched.val ∉ data.incidence.fixedEndEdges := by
        intro fixed
        apply nonfixedWhole
        rw [RawIncidence.mem_fixedEndEdges]
        change (generalCutRaw hp ha selection).edgeForm
          (generalCutEdgeNaming hp ha selection (Sum.inl untouched)) = _
        rw [generalCutRaw_untouched_edgeForm]
        exact (data.incidence.mem_fixedEndEdges untouched.val).mp fixed
      exact ⟨⟨untouched.val, originalBottom⟩, originalNonfixed, named⟩
    · have localNonfixed : generalCutCarrierEdgeForm hp ha selection
          (Sum.inr ⟨edgeClass, localEdge⟩) ≠ .nonemptyEnd .fixed := by
        intro fixed
        apply nonfixedWhole
        rw [RawIncidence.mem_fixedEndEdges, ← named]
        exact (generalCutRaw_edgeForm_named hp ha selection _).trans fixed
      have localNonfree : ¬ GeneralCutEdgeFree data wf selection
          (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩)) := by
        simpa only [named] using nonfree
      obtain ⟨internal, localRead⟩ := nonfixed_not_free_is_internal data wf selection
        edgeClass ⟨localEdge, localNonfixed⟩ localNonfree
      let entry : Σ edgeClass : AffectedOriginalClass hp selection,
          InternalUnselected (GeneralCutAnchors.affectedSelectedIndices hp ha selection edgeClass) :=
        ⟨edgeClass, internal⟩
      have edgeRead : internalFreeEdge data wf selection entry = retained.val.val := by
        change generalCutEdgeNaming hp ha selection
          (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩) = _
        rw [← localRead]
        exact named
      have top := (internal_o_pair_in_remainder data wf schedule last entry).2.2.1
      have form := (internal_pair_original_ports data wf selection edgeClass internal).1
      change (Whole).edgeForm (internalFreeEdge data wf selection entry) = .nonemptyEnd .free at form
      rw [edgeRead] at top form
      exact False.elim ((Whole).not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
        (wholePath).nonemptyEndArity (by rw [form]; decide) ⟨isBottom, top⟩)
  obtain ⟨original, originalNonfixed, sameEdge⟩ := inherited
  exact ⟨original, originalNonfixed, Subtype.ext sameEdge.symm⟩

private def inheritedBottom (bottom : (Fixed).BottomEnd)
    (nonfixed : bottom.val ∉ (Fixed).fixedEndEdges) : data.incidence.BottomEnd :=
  (nonfixed_remainder_bottom_inherited data wf schedule last bottom nonfixed).choose

variable {d : ℕ}

/-- Literal inherited bottoms or supplied own fixed phases, with no
line-projection injectivity assumption for the mixed fragmented output. -/
def firstCutBottomReader (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    Definition73BottomEndPhaseConfiguration d (Fixed) := fun edge =>
  if member : edge.val ∈ (Fixed).fixedEndEdges then fixed ⟨edge.val, member⟩
  else bottom (inheritedBottom data wf schedule last edge member)

/-- H(phi,k) keeps every ordered output and signed time at the same index. -/
def firstCutHistory (count : ℕ)
    (pair : Definition73FixedPhaseConfiguration d (Fixed) ×
      Definition73GrowingHistoryPrefix d data.incidence count) :
    Definition73GrowingHistoryPrefix d (Fixed) count :=
  (firstCutBottomReader data wf schedule last pair.1 pair.2.1, pair.2.2)

/-- Joint measurability holds before any source, free state or observable. -/
theorem measurable_firstCutHistory (count : ℕ) :
    Measurable (firstCutHistory (d := d) data wf schedule last count) := by
  apply Measurable.prodMk _ ((measurable_snd).comp measurable_snd)
  apply Measurable.of_eval
  intro bottom
  by_cases member : bottom.val ∈ (Fixed).fixedEndEdges
  · change Measurable (fun pair : Definition73FixedPhaseConfiguration d (Fixed) ×
      Definition73GrowingHistoryPrefix d data.incidence count =>
        firstCutBottomReader data wf schedule last pair.1 pair.2.1 bottom)
    simp only [firstCutBottomReader, dite_eq_left member]
    exact (measurable_pi_apply (⟨bottom.val, member⟩ : Definition73FixedEdge Fixed)).comp measurable_fst
  · change Measurable (fun pair : Definition73FixedPhaseConfiguration d (Fixed) ×
      Definition73GrowingHistoryPrefix d data.incidence count =>
        firstCutBottomReader data wf schedule last pair.1 pair.2.1 bottom)
    simp only [firstCutBottomReader, dite_eq_right member]
    exact (measurable_pi_apply (inheritedBottom data wf schedule last bottom member)).comp
      (measurable_fst.comp measurable_snd)

/-- The actual supplied fixed bottom is retained at EVERY parameter tuple. -/
theorem first_cut_history_fixed_bottom_readback (count : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (history : Definition73GrowingHistoryPrefix d data.incidence count)
    (bottom : (Fixed).BottomEnd) (member : bottom.val ∈ (Fixed).fixedEndEdges) :
    (firstCutHistory data wf schedule last count (fixed, history)).1 bottom =
      fixed ⟨bottom.val, member⟩ := by
  simp only [firstCutHistory, firstCutBottomReader, dite_eq_left member]

/-- Literal inherited bottom identity makes the routing choice unique. -/
theorem first_cut_history_inherited_bottom_readback (count : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (history : Definition73GrowingHistoryPrefix d data.incidence count)
    (bottom : (Fixed).BottomEnd) (nonfixed : bottom.val ∉ (Fixed).fixedEndEdges)
    (original : data.incidence.BottomEnd)
    (inherited : ((generalCutOutputRealization data wf selection false).bottomEndEquiv.symm bottom).val =
      generalCutBottomEndEmbedding hp ha selection original) :
    (firstCutHistory data wf schedule last count (fixed, history)).1 bottom = history.1 original := by
  have chosenRead := (nonfixed_remainder_bottom_inherited data wf schedule last bottom nonfixed).choose_spec.2
  have unique := (generalCutBottomEndEmbedding hp ha selection).injective
    (chosenRead.symm.trans inherited)
  change firstCutBottomReader data wf schedule last fixed history.1 bottom = _
  rw [firstCutBottomReader, dite_eq_right nonfixed]
  exact congrArg history.1 unique

/-- Actual append commutes with this SAME fixed tuple and complete history. -/
theorem first_cut_history_append (count : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (history : Definition73GrowingHistoryPrefix d data.incidence count)
    (output : Definition73LocalPhaseTimeOutput d) :
    firstCutHistory data wf schedule last (count + 1)
        (fixed, definition73GrowingHistoryAppend count (history, output)) =
      definition73GrowingHistoryAppend count
        (firstCutHistory data wf schedule last count (fixed, history), output) := rfl

/-- Full pair/time readback is pointwise, including all signed clocks. -/
theorem first_cut_history_event_readback (count : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (history : Definition73GrowingHistoryPrefix d data.incidence count) (index : Fin count) :
    (firstCutHistory data wf schedule last count (fixed, history)).2 index = history.2 index := rfl

end
end Boltzmann.Molecule.Section14FirstCutHistoryCoordinates
