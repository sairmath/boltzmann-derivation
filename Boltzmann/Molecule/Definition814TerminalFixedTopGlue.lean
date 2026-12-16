module

public import Boltzmann.Molecule.Definition814TerminalFreeTopSplit
public import Boltzmann.Molecule.Definition814TerminalFreeStepBottomReadback
public import Boltzmann.Molecule.Definition814TerminalFixedTopSpectator

/-!
# The actual fixed top supplied by a reconstructed free reverse step

The fixed-output top is recovered from the preceding live state, not the
original final top. New fixed tops read their SAME-class actual free bottom
anchor. Inherited fixed tops and all fixed complementary tops are genuine
omitted spectators of the free-line embedding and read the original input.

This proves the pointwise boundary chart required before composing the
independently defined output kernels. The first native composition retains
the explicit original-fixed-ends-are-top scope. No support, positive mass,
fullness or measure identity is assumed; all clocks and empty blocks remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalFixedTopGlue

open Classical
open RawIncidence.OvSegment GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open TerminalOutputComplementTop TerminalOutputTopVolume
open TerminalFreeBackwardKernel TerminalFreeStepBottomReadback
open TerminalActualAnchorGeometry TerminalFixedTopSpectator
open LiveLineRestriction BackwardSpectatorReconstruction

noncomputable section

private theorem topSplit_symm_fixed {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (fixed : FixedTopPhase d M)
    (other : ComplementTopPhase d hpath) (edge : FixedTopEdge M) :
    (topSplit hpath).symm (fixed, other) (M.lineOfEdge edge.val.val) = fixed edge := by
  have inverse := (topSplit (d := d) hpath).apply_symm_apply (fixed, other)
  rw [topSplit_apply] at inverse
  exact congrArg (fun pair : FixedTopPhase d M × ComplementTopPhase d hpath =>
    pair.1 edge) inverse

private theorem topSplit_symm_other {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (fixed : FixedTopPhase d M)
    (other : ComplementTopPhase d hpath) (line : ComplementTopLine hpath) :
    (topSplit hpath).symm (fixed, other) line.val = other line := by
  have inverse := (topSplit (d := d) hpath).apply_symm_apply (fixed, other)
  rw [topSplit_apply] at inverse
  exact congrArg (fun pair : FixedTopPhase d M × ComplementTopPhase d hpath =>
    pair.2 line) inverse

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  {d : ℕ}

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)
local notation "eFree" => terminalFreeLineEmbedding data wellFormed schedule last hlast
local notation "eFixed" => terminalFixedLineEmbedding data wellFormed schedule last hlast allC
local notation "split" => terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d

/-- Every actual fixed-output chart coordinate has the prescribed value:
new fixed tops use the actual free anchor, inherited tops use the original
supplied input, and complementary tops retain their native output block. -/
theorem terminalFixed_topSplit_extendedFreeStep
    (fixed : FixedTopPhase d data.incidence) (other : ComplementTopPhase d hp)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) :
    let top := (topSplit hp).symm (fixed, other)
    let past := lineExtend eFree top small
    topSplit fixedPath (lineRestrict eFixed past) =
      (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed
        (terminalFreeStepState data wellFormed schedule last hlast presentations top (clock, past)),
       (split other).2) := by
  dsimp only
  let top : Definition73LinePhaseConfiguration d data.incidence :=
    (topSplit hp).symm (fixed, other)
  let past : Definition73LinePhaseConfiguration d data.incidence := lineExtend eFree top small
  let freeState := terminalFreeStepState data wellFormed schedule last hlast presentations
    top (clock, past)
  apply Prod.ext
  · rw [topSplit_apply]
    funext edge
    change past (eFixed ((Fixed).lineOfEdge edge.val.val)) =
      outputFixedTopFromFree data wellFormed chosen false fixedAreTop fixed
        (definition73RestrictStarPhase d (Free) freeState.1) edge
    cases tag : generalCutFixedEdgeEquiv hp ha chosen
        (outputFixedTopWholeEdge data wellFormed chosen false edge) with
    | inl original =>
      rw [outputFixedTopFromFree_inherited data wellFormed chosen false fixedAreTop
        fixed _ edge original tag]
      have unchanged := terminalFixed_inheritedFixedTop_embedded_lineExtend
        data wellFormed schedule last hlast allC edge original tag top small
      exact unchanged.trans (topSplit_symm_fixed hp fixed other
        (fixedEdgeAsTop data fixedAreTop original))
    | inr block =>
      rcases block with ⟨edgeClass, copy⟩
      rw [outputFixedTopFromFree_new data wellFormed chosen false fixedAreTop
        fixed _ edge edgeClass copy tag]
      have owners := terminalNewFixedTop_anchor_oldLine
        data wellFormed schedule last hlast allC edge edgeClass copy tag
      have anchor := terminalFreeStepState_anchor
        data wellFormed schedule last hlast presentations top (clock, past) edgeClass
      change past (eFixed ((Fixed).lineOfEdge edge.val.val)) =
        freeState.1 (generalCutAnchorFreeStar data wellFormed chosen edgeClass).val
      exact (congrArg past owners).trans anchor.symm
  · rw [topSplit_apply]
    funext line
    change lineExtend eFree top small (eFixed line.val) = (split other).2 line
    rw [terminalFixed_complement_embedded_lineExtend]
    have originalRead := topSplit_symm_other hp fixed other
      ((terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC false).symm
        line).val
    have outputRead := terminalOutputComplementTopSplit_fixed_at_output
      data wellFormed schedule last hlast allC other line
    exact originalRead.trans outputRead.symm

/-- In actual native output coordinates the second chart block is exactly
the independently supplied fixed complementary tuple, with no extra copy
coordinate or normalization. The fixed parameter still reads the SAME free state. -/
theorem terminalFixed_topSplit_nativeExtendedFreeStep
    (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    (fixedOther : ComplementTopPhase d fixedPath)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) :
    let top := (topSplit hp).symm (fixed, (split).symm (freeOther, fixedOther))
    let past := lineExtend eFree top small
    topSplit fixedPath (lineRestrict eFixed past) =
      (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed
        (terminalFreeStepState data wellFormed schedule last hlast presentations top (clock, past)),
       fixedOther) := by
  have chart := terminalFixed_topSplit_extendedFreeStep data wellFormed schedule last hlast
    allC fixedAreTop presentations fixed ((split).symm (freeOther, fixedOther)) small clock
  simpa only [MeasurableEquiv.apply_symm_apply] using chart

end

end Boltzmann.Molecule.TerminalFixedTopGlue
