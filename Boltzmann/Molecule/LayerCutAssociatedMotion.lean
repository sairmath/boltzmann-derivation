module

public import Boltzmann.Molecule.LayerCutAssociatedTimeCells
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader

/-!
# Closed-layer motion of the actual cut associated state

Retained edges read their original phase and original incidence time cell.
For an induced empty line, its original edge active at the lower grid stays
active throughout the closed layer. Its empty-edge phase is therefore the
original phase at that grid transported back to absolute time zero.

This proves the assembled cut's complete closed-layer history from the
original strict domain. It includes all occurring lines, both grid endpoints,
and induced empty lines. No source/cut trajectory agreement is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open scoped NNReal
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds) {d : ℕ} (tau : PositiveLayerWidth)
  (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
  (labels : NormalizedLineLabeling data.incidence)

private abbrev layerStart (layer : AtomLayer data.layers.bounds) (tau : PositiveLayerWidth) : ℝ≥0 :=
  ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1

local notation "Start" => layerStart data layer tau
local notation "Original" => wellFormed.linePathWellFormed.definition73AssembledTrajectory
  labels (Prod.fst state) (Prod.snd state)

/-- The actual original lower-grid phase, expressed at absolute time zero,
supplies the coordinate of every induced empty cut edge. -/
def layerCutBoundaryPhases : data.incidence.Line → PhasePoint d :=
  fun line => Kinetic.freeTransport (-(Start : ℝ)) (Original Start (labels line))

/-- A line without a selected-layer atom follows its own original free
motion across the entire closed layer, including both endpoints. -/
theorem layerCut_emptyLine_motion (lowest : 1 ≤ layer.1)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (line : data.incidence.Line)
    (empty : ¬ data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line)
    (query : ℝ≥0) (lower : Start ≤ query)
    (upper : query ≤ (layer.1 : ℝ≥0) * tau.1) :
    Original query (labels line) =
      Kinetic.freeTransport (query : ℝ)
        (data.layerCutBoundaryPhases wellFormed layer tau state labels line) := by
  have startEq : (Start : ℝ) = ((layer.1 : ℝ) - 1) * (tau.1 : ℝ) := by
    simp only [layerStart, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub lowest, Nat.cast_one]
  obtain ⟨edge, ⟨owner, cell⟩, _⟩ :=
    wellFormed.linePathWellFormed.existsUnique_edge_mem_definition73EdgeTimeCell
      state.2 domain.2 line Start
  have queryCell : query ∈ definition73EdgeTimeCell state.2 edge := by
    constructor
    · intro atom incident
      exact (cell.1 atom incident).trans_le (NNReal.coe_le_coe.mpr lower)
    · intro atom incident
      have outside : data.layers.atomLayer atom ≠ layer := by
        intro equal
        obtain ⟨port, atAtom, _, atEdge⟩ :=
          (data.incidence.edgeAtAtomOnSide_iff atom .bottom edge).mp incident
        exact empty ⟨atom, (data.layers.mem_atomsAt layer atom).mpr equal,
          port, atAtom, (congrArg data.incidence.lineOfEdge atEdge).trans owner⟩
      have notEarlier : ¬ (data.layers.atomLayer atom).1 < layer.1 := by
        intro earlier
        have earlierReal : ((data.layers.atomLayer atom).1 : ℝ) ≤ (layer.1 : ℝ) - 1 := by
          have cast : ((data.layers.atomLayer atom).1 : ℝ) + 1 ≤ (layer.1 : ℝ) := by
            exact_mod_cast Nat.add_one_le_iff.mpr earlier
          linarith
        have before : state.2 atom < (Start : ℝ) := by
          rw [startEq]
          exact (domain.1 atom).2.trans_le
            (mul_le_mul_of_nonneg_right earlierReal (NNReal.coe_nonneg _))
        exact (not_lt_of_ge (cell.2 atom incident)) before
      have later : layer.1 + 1 ≤ (data.layers.atomLayer atom).1 := by
        have different : (data.layers.atomLayer atom).1 ≠ layer.1 :=
          fun equal => outside (Subtype.ext equal)
        omega
      have laterReal : (layer.1 : ℝ) ≤ ((data.layers.atomLayer atom).1 : ℝ) - 1 := by
        have cast : (layer.1 : ℝ) + 1 ≤ ((data.layers.atomLayer atom).1 : ℝ) := by
          exact_mod_cast later
        linarith
      have upperReal : (query : ℝ) ≤ (layer.1 : ℝ) * (tau.1 : ℝ) := by
        exact_mod_cast upper
      exact (upperReal.trans
        (mul_le_mul_of_nonneg_right laterReal (NNReal.coe_nonneg _))).trans
          (domain.1 atom).1.le
  have readStart := wellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
    labels state.1 state.2 domain.2 edge Start cell
  have readQuery := wellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
    labels state.1 state.2 domain.2 edge query queryCell
  rw [owner] at readStart readQuery
  rw [layerCutBoundaryPhases, readStart, ← Kinetic.freeTransport_add,
    ← Kinetic.freeTransport_add]
  have cancel : (query : ℝ) + -(Start : ℝ) + (Start : ℝ) = (query : ℝ) := by ring
  rw [cancel]
  exact readQuery

/-- The genuine cut assembly agrees with the original assembly at every
closed-layer query, on the exact original occurring-line inclusion.
Synthetic empty edges use the derived original lower-grid phase. -/
theorem layerCutAssociatedState_assembledTrajectory (lowest : 1 ≤ layer.1)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (localLabels : NormalizedLineLabeling
      (data.layerCutMoleculeData wellFormed layer).incidence)
    (query : ℝ≥0) (lower : Start ≤ query)
    (upper : query ≤ (layer.1 : ℝ≥0) * tau.1)
    (line : (data.layerCutMoleculeData wellFormed layer).incidence.Line) :
    let cutState := data.layerCutAssociatedState wellFormed layer state
      (data.layerCutBoundaryPhases wellFormed layer tau state labels)
    (data.layerCutMoleculeData_wellFormed wellFormed layer).linePathWellFormed.definition73AssembledTrajectory
        localLabels cutState.1 cutState.2 query (localLabels line) =
      Original query (labels ((data.layerCutLineEquivIdentity layer).symm line).1) := by
  dsimp only
  let emptyPhases := data.layerCutBoundaryPhases wellFormed layer tau state labels
  let cutState := data.layerCutAssociatedState wellFormed layer state emptyPhases
  let cutWF := data.layerCutMoleculeData_wellFormed wellFormed layer
  have cutDomain := data.layerCutAssociatedState_timeDomain wellFormed layer tau
    state emptyPhases domain
  obtain ⟨edge, ⟨owner, cell⟩, _⟩ :=
    cutWF.linePathWellFormed.existsUnique_edge_mem_definition73EdgeTimeCell
      cutState.2 cutDomain.2 line query
  have readCut := cutWF.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
    localLabels cutState.1 cutState.2 cutDomain.2 edge query cell
  rw [owner] at readCut
  change _ = Original query (labels ((data.layerCutLineEquivIdentity layer).symm line).1)
  rw [readCut]
  obtain ⟨originalEdge, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective edge
  have originalOwner := congrArg
    (fun localLine => ((data.layerCutLineEquivIdentity layer).symm localLine).1) owner
  change ((data.layerCutLineEquivIdentity layer).symm
    ((data.layerCutRawIncidence wellFormed layer (data.layerCutInitialLinkCount layer)).lineOfEdge
      (data.layerCutEdgeEquivIdentity layer originalEdge))).1 = _ at originalOwner
  rw [data.layerCutRawIncidence_lineOfEdge_naming, Equiv.symm_apply_apply] at originalOwner
  cases originalEdge with
  | inl retained =>
      have lowerReal : ((layer.1 : ℝ) - 1) * (tau.1 : ℝ) ≤ (query : ℝ) := by
        have cast := NNReal.coe_le_coe.mpr lower
        simpa only [layerStart, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub lowest, Nat.cast_one] using cast
      have upperReal : (query : ℝ) ≤ (layer.1 : ℝ) * (tau.1 : ℝ) := by
        exact_mod_cast upper
      have originalCell := (data.layerCutAssociatedState_retained_timeCell_iff wellFormed layer
        tau state emptyPhases domain retained query lowerReal upperReal).mp cell
      have readOriginal := wellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
        labels state.1 state.2 domain.2 retained.1 query originalCell
      change data.incidence.lineOfEdge retained.1 = _ at originalOwner
      rw [originalOwner] at readOriginal
      simpa only [cutState, layerCutAssociatedState, Equiv.symm_apply_apply] using readOriginal.symm
  | inr empty =>
      change empty.1 = _ at originalOwner
      have motion := data.layerCut_emptyLine_motion wellFormed layer tau state labels
        lowest domain empty.1 empty.2.2 query lower upper
      rw [← originalOwner]
      simpa only [cutState, layerCutAssociatedState, Equiv.symm_apply_apply, emptyPhases] using motion.symm

end
end Boltzmann.Molecule.MoleculeData
