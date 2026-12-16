module

public import Boltzmann.Estimates.ActualOriginalLinkEndpoints
public import Boltzmann.Molecule.ActualTerminalEmptyBudget
public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates

/-!
# An original empty initial-link endpoint in the same actual terminal tuple

The original forest orients no new terminal order. It only excludes a
diagonal original pair. The existing empty-terminal geometry then puts
the other endpoint in a different actual terminal component. Updating
the empty coordinate retains the other endpoint from the SAME full tuple,
and C2551 bounds the original link weight by their literal near/far test.

Prerequisite: ROOT exposes terminal_empty_edge_geometry and
empty_sigma_eq_of_same_terminal in ActualTerminalEmptyBudget by removing
only their private modifiers. Their existing proofs are not duplicated.
Current scope: no earlier rank, native integral, independent
gain per good empty, physical realization or finite remainder is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualEmptyLinkTerminal

open Classical Boltzmann.Kinetic Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalStarNonempty ActualTerminalCoordinateChart
open ActualTerminalEmptyBudget ActualOriginalLinkEndpoints ActualInitialLinkSectorTrace

noncomputable section

/-- The specified incident empty bottom has a distinct actual terminal
partner. Its own terminal is literally one empty edge and has no atoms. -/
theorem original_empty_link_terminal_pair
    {data : MoleculeData} (wf : data.WellFormed) (tree : CutTree data wf)
    (full : data.IsFull) (forest : data.BottomInitialLinkGraphIsForest wf)
    (labels : NormalizedLineLabeling data.incidence) (link : data.incidence.Link)
    (bottom : data.incidence.BottomEnd)
    (empty : data.incidence.edgeForm bottom.1 = .emptyEnd)
    (incident : bottom ∈ data.links.linkEnds link) :
    let located (b : data.incidence.BottomEnd) :=
      (terminalStarSigmaEquiv tree).symm ((definition73FullStarEdgeEquiv full).symm b.1)
    ∃ other : data.incidence.BottomEnd,
      data.links.linkEnds link = Sym2.mk bottom other ∧ bottom ≠ other ∧
      (located bottom).1 ≠ (located other).1 ∧
      (terminalData tree (located bottom).1).incidence.edgeForm (located bottom).2.1 =
        .emptyEnd ∧
      (∀ edge : (terminalData tree (located bottom).1).incidence.Edge,
        edge = (located bottom).2.1) ∧
      (terminalData tree (located bottom).1).incidence.atomCount = 0 ∧
      (terminalData tree (located bottom).1).IsFull := by
  intro located
  obtain ⟨other, endpoints⟩ := Sym2.mem_iff_exists.mp incident
  obtain ⟨first, second, originalPair, originalDistinct, _labelsDistinct⟩ :=
    exists_distinct_normalized_original_link_endpoints wf forest labels link
  have distinct : bottom ≠ other := by
    intro same
    have diagonal : (data.links.linkEnds link).IsDiag := by
      rw [endpoints, same]
      exact Sym2.mk_isDiag_iff.mpr rfl
    rw [originalPair, Sym2.mk_isDiag_iff] at diagonal
    exact originalDistinct diagonal
  have originalRead (b : data.incidence.BottomEnd) :
      terminalStarSigmaEquiv tree (located b) =
        (definition73FullStarEdgeEquiv full).symm b.1 :=
    (terminalStarSigmaEquiv tree).apply_symm_apply _
  have locatedEmpty :
      (terminalData tree (located bottom).1).incidence.edgeForm (located bottom).2.1 =
        .emptyEnd := by
    apply (terminalStarSigmaEquiv_emptyEnd_iff tree (located bottom).1
      (located bottom).2).mpr
    change data.incidence.edgeForm (terminalStarSigmaEquiv tree (located bottom)).1 = _
    rw [originalRead bottom]
    exact empty
  have different : (located bottom).1 ≠ (located other).1 := by
    intro same
    have sameLocation := empty_sigma_eq_of_same_terminal tree
      (located bottom) (located other) locatedEmpty same
    have sameOriginal := congrArg (terminalStarSigmaEquiv tree) sameLocation
    rw [originalRead bottom, originalRead other] at sameOriginal
    exact distinct (Subtype.ext (congrArg
      (fun edge : Definition73StarEdge data.incidence => edge.1) sameOriginal))
  have geometry := terminal_empty_edge_geometry tree (located bottom).1
    (located bottom).2.1 locatedEmpty
  exact ⟨other, endpoints, distinct, different, locatedEmpty, geometry.1, geometry.2,
    ActualEmptyEndSource.isFull (located bottom).2.1 geometry.1 locatedEmpty⟩

private theorem reassembled_original_bottom_phase
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (full : data.IsFull) (d : ℕ)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (bottom : data.incidence.BottomEnd) :
    let located := (terminalStarSigmaEquiv tree).symm
      ((definition73FullStarEdgeEquiv full).symm bottom.1)
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
      ((terminalMeasurableEquiv tree d).symm inputs)).1 bottom.1 =
        (inputs located.1).1 located.2 := by
  intro located
  have read := terminalMeasurableEquiv_symm_phase tree d inputs located.1 located.2
  change ((terminalMeasurableEquiv tree d).symm inputs).1
      (terminalStarSigmaEquiv tree located) = _ at read
  have originalRead : terminalStarSigmaEquiv tree located =
      (definition73FullStarEdgeEquiv full).symm bottom.1 :=
    (terminalStarSigmaEquiv tree).apply_symm_apply _
  rw [originalRead] at read
  exact read

/-- Changing the actual empty terminal retains the other original link
endpoint from the SAME joint tuple. Distinct components are derived from
the original forest and empty geometry, not supplied as a support premise. -/
theorem original_empty_link_weight_update_le
    {d : ℕ} (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (tree : CutTree data wf) (full : data.IsFull)
    (forest : data.BottomInitialLinkGraphIsForest wf)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (link : data.incidence.Link) (bottom other : data.incidence.BottomEnd)
    (empty : data.incidence.edgeForm bottom.1 = .emptyEnd)
    (endpoints : data.links.linkEnds link = Sym2.mk bottom other) :
    let located (b : data.incidence.BottomEnd) :=
      (terminalStarSigmaEquiv tree).symm ((definition73FullStarEdgeEquiv full).symm b.1)
    ∀ (inputs : (part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)
      (value : Definition73RealAssociatedVariables d
        (terminalData tree (located bottom).1).incidence),
      originalInitialLinkWeight ctx data wf labels initialLinks
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
            ((terminalMeasurableEquiv tree d).symm
              (Function.update inputs (located bottom).1 value))) ≤
        ENNReal.ofReal
          (if ‖(value.1 (located bottom).2).1 -
              ((inputs (located other).1).1 (located other).2).1‖ ≤ ctx.parameters.epsilon
            then 1 else initialLinkFarFactor d ctx.parameters.epsilon) := by
  intro located inputs value
  have incident : bottom ∈ data.links.linkEnds link := by
    rw [endpoints]
    exact Sym2.mem_mk_left _ _
  obtain ⟨partner, partnerEnds, _partnerDistinct, differentPartner,
      _empty, _only, _zero, _full⟩ :=
    original_empty_link_terminal_pair wf tree full forest labels link bottom empty incident
  have partnerSame : partner = other := by
    rcases Sym2.eq_iff.mp (partnerEnds.symm.trans endpoints) with same | swapped
    · exact same.2
    · exact swapped.2.trans swapped.1
  have different : (located bottom).1 ≠ (located other).1 := by
    simpa only [partnerSame] using differentPartner
  let updated := Function.update inputs (located bottom).1 value
  let state := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
    ((terminalMeasurableEquiv tree d).symm updated)
  have firstRead : state.1 bottom.1 = value.1 (located bottom).2 := by
    have read := reassembled_original_bottom_phase tree full d updated bottom
    change state.1 bottom.1 = (updated (located bottom).1).1 (located bottom).2 at read
    simpa only [updated, Function.update_self] using read
  have otherRead : state.1 other.1 =
      (inputs (located other).1).1 (located other).2 := by
    have read := reassembled_original_bottom_phase tree full d updated other
    change state.1 other.1 = (updated (located other).1).1 (located other).2 at read
    simpa only [updated, Function.update_of_ne different.symm] using read
  have bound := originalInitialLinkWeight_le_endpoint_near_closed
    ctx data wf labels initialLinks state link bottom other endpoints
  rw [firstRead, otherRead] at bound
  exact bound

end

end Boltzmann.Estimates.ActualEmptyLinkTerminal
