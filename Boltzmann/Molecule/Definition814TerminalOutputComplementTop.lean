module

public import Boltzmann.Molecule.Definition814TerminalCutTopCoordinates
public import Boltzmann.Molecule.Definition814TerminalFreeTopInheritance
public import Boltzmann.Molecule.Definition814TerminalFixedComplementTopInheritance

/-!
# Actual complementary top carriers of a terminal all-C cut

The actual component realization sends inherited original tops to their
allocated output. This is an injective literal end map preserving forms.
The proved endpoint classifications make its complementary-line restriction
surjective for terminal all-C cuts. No same-cardinality bijection is chosen.

This identifies the complete output complementary-top carrier with its
allocated original block, including empty lines. Native phase volume
transport can therefore use an actual finite coordinate reindexing.
No singular source measure or cut operator equality is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalOutputComplementTop

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalFreeTopInheritance TerminalFixedComplementTopInheritance

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)
local notation "outPath" side =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection side)

/-- Original tops in the allocation fiber of the actual constructed cut. -/
abbrev AllocatedOriginalTop (side : Bool) :=
  {top : data.incidence.TopEnd // decide (GeneralCutEdgeFree data wellFormed selection
    (generalCutTopEndEmbedding hp ha selection top).val) = side}

/-- The actual component realization of an inherited original top. -/
def inheritedOutputTop (side : Bool) :
    AllocatedOriginalTop data wellFormed selection side ↪ (Out side).TopEnd where
  toFun top := (generalCutOutputRealization data wellFormed selection side).topEndEquiv
    ⟨generalCutTopEndEmbedding hp ha selection top.val,
      (generalCutOutput_component_mem_iff data wellFormed selection side _).mpr top.property⟩
  inj' := by
    intro first second same
    apply Subtype.ext
    apply (generalCutTopEndEmbedding hp ha selection).injective
    exact congrArg Subtype.val
      ((generalCutOutputRealization data wellFormed selection side).topEndEquiv.injective same)

/-- Exact original-top decoder, including original empty edges. -/
theorem inheritedOutputTop_readback (side : Bool)
    (top : AllocatedOriginalTop data wellFormed selection side) :
    ((generalCutOutputRealization data wellFormed selection side).topEndEquiv.symm
      (inheritedOutputTop data wellFormed selection side top)).val =
      generalCutTopEndEmbedding hp ha selection top.val := by
  change ((generalCutOutputRealization data wellFormed selection side).topEndEquiv.symm
    ((generalCutOutputRealization data wellFormed selection side).topEndEquiv _)).val = _
  rw [Equiv.symm_apply_apply]

/-- Fixed/nonfixed/empty status is inherited through the actual end map. -/
theorem inheritedOutputTop_form (side : Bool)
    (top : AllocatedOriginalTop data wellFormed selection side) :
    (Out side).edgeForm (inheritedOutputTop data wellFormed selection side top).val =
      data.incidence.edgeForm top.val.val := by
  change (Out side).edgeForm
    ((generalCutOutputRealization data wellFormed selection side).topEndEquiv _).val = _
  rw [(generalCutOutputRealization data wellFormed selection side).topEndEquiv_edge,
    (generalCutOutputRealization data wellFormed selection side).edgeForm_map]
  exact generalCutTopEndEmbedding_form hp ha selection top.val

/-- The literal original complementary line block selected by allocation. -/
abbrev AllocatedOriginalComplementTop (side : Bool) :=
  {line : ComplementTopLine hp //
    decide (OriginalComplementTopFree data wellFormed selection line) = side}

/-- Map the original complementary line by its actual inherited top.
No old-line projection is assumed injective for arbitrary cuts. -/
def inheritedOutputComplementLine (side : Bool) :
    AllocatedOriginalComplementTop data wellFormed selection side ↪
      ComplementTopLine (outPath side) where
  toFun line := by
    let original : AllocatedOriginalTop data wellFormed selection side :=
      ⟨wellFormed.linePathWellFormed.lineEnds.topEndOf line.val.val, line.property⟩
    let top := inheritedOutputTop data wellFormed selection side original
    refine ⟨(Out side).lineOfEdge top.val, ?_⟩
    rw [(outPath side).lineEnds.topEndOf_lineOfEdge top]
    intro fixed
    apply line.val.property
    rw [RawIncidence.mem_fixedEndEdges] at fixed ⊢
    exact (inheritedOutputTop_form data wellFormed selection side original).symm.trans fixed
  inj' := by
    intro first second same
    have sameLine := congrArg Subtype.val same
    have sameTop := congrArg (outPath side).lineEnds.topEndOf sameLine
    simp only [RawIncidence.LineEndWellFormed.topEndOf_lineOfEdge] at sameTop
    have sameOriginal := (inheritedOutputTop data wellFormed selection side).injective sameTop
    have sameOriginalTop := congrArg (fun top : AllocatedOriginalTop data wellFormed selection side =>
      top.val) sameOriginal
    have sameOriginalLine := congrArg (fun top : data.incidence.TopEnd =>
      data.incidence.lineOfEdge top.val) sameOriginalTop
    apply Subtype.ext
    apply Subtype.ext
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using sameOriginalLine

/-- The actual output top of the mapped line is the same inherited end. -/
theorem inheritedOutputComplementLine_top (side : Bool)
    (line : AllocatedOriginalComplementTop data wellFormed selection side) :
    (outPath side).lineEnds.topEndOf
        (inheritedOutputComplementLine data wellFormed selection side line).val =
      inheritedOutputTop data wellFormed selection side
        ⟨wellFormed.linePathWellFormed.lineEnds.topEndOf line.val.val, line.property⟩ :=
  (outPath side).lineEnds.topEndOf_lineOfEdge _

variable (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)

/-- Complete actual complementary-top classification, now for either
output with the same Boolean allocation as the original native partition. -/
theorem terminalOutput_nonfixedTop_inherited
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (side : Bool)
    (top : (generalCutOutputData data wellFormed chosen side).incidence.TopEnd)
    (nonfixed : top.val ∉ (generalCutOutputData data wellFormed chosen side).incidence.fixedEndEdges) :
    ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      ((generalCutOutputRealization data wellFormed chosen side).topEndEquiv.symm top).val =
        generalCutTopEndEmbedding hp ha chosen original ∧
      decide (GeneralCutEdgeFree data wellFormed chosen
        (generalCutTopEndEmbedding hp ha chosen original).val) = side := by
  cases side with
  | false =>
    obtain ⟨original, notFixed, same, allocated⟩ :=
      fixedOutput_nonfixedTop_inherited data wellFormed chosen allC top nonfixed
    exact ⟨original, notFixed, same, decide_eq_false allocated⟩
  | true =>
    let restriction := generalCutOutputRealization data wellFormed chosen true
    let retained := restriction.topEndEquiv.symm top
    obtain ⟨original, same⟩ := freeOutput_top_inherited
      data wellFormed schedule last hlast top
    have allocated : decide (GeneralCutEdgeFree data wellFormed chosen
        (generalCutTopEndEmbedding hp ha chosen original).val) = true := by
      have allocated := (generalCutOutput_component_mem_iff data wellFormed chosen
        true retained.val.val).mp retained.property
      change decide (GeneralCutEdgeFree data wellFormed chosen
        ((generalCutOutputRealization data wellFormed chosen true).topEndEquiv.symm top).val.val) = true
        at allocated
      rw [same] at allocated
      exact allocated
    have actual : inheritedOutputTop data wellFormed chosen true
        ⟨original, allocated⟩ = top := by
      apply restriction.topEndEquiv.symm.injective
      apply Subtype.ext
      exact (inheritedOutputTop_readback data wellFormed chosen true
        ⟨original, allocated⟩).trans same.symm
    refine ⟨original, ?_, same, allocated⟩
    intro fixed
    apply nonfixed
    rw [RawIncidence.mem_fixedEndEdges]
    rw [← actual, inheritedOutputTop_form]
    exact (data.incidence.mem_fixedEndEdges original.val).mp fixed

/-- Surjectivity is proved from actual endpoint geometry, not supplied
as a certificate to a generic same-size carrier transport. -/
theorem terminalOutputComplementLine_surjective
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (side : Bool) :
    Function.Surjective (inheritedOutputComplementLine data wellFormed chosen side) := by
  intro line
  let outputPath := (generalCutOutputData_wellFormed data wellFormed chosen side).linePathWellFormed
  let top := outputPath.lineEnds.topEndOf line.val
  obtain ⟨original, nonfixed, same, allocated⟩ :=
    terminalOutput_nonfixedTop_inherited data wellFormed schedule last hlast allC
      side top line.property
  let originalLine : ComplementTopLine hp := ⟨data.incidence.lineOfEdge original.val, by
    rw [wellFormed.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact nonfixed⟩
  have originalAllocated : decide
      (OriginalComplementTopFree data wellFormed chosen originalLine) = side := by
    change decide (GeneralCutEdgeFree data wellFormed chosen
      (generalCutTopEndEmbedding hp ha chosen
        (wellFormed.linePathWellFormed.lineEnds.topEndOf
          (data.incidence.lineOfEdge original.val))).val) = side
    rw [wellFormed.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact allocated
  let source : AllocatedOriginalComplementTop data wellFormed chosen side :=
    ⟨originalLine, originalAllocated⟩
  refine ⟨source, ?_⟩
  apply Subtype.ext
  have sameTop : outputPath.lineEnds.topEndOf
      (inheritedOutputComplementLine data wellFormed chosen side source).val = top := by
    rw [inheritedOutputComplementLine_top]
    apply (generalCutOutputRealization data wellFormed chosen side).topEndEquiv.symm.injective
    apply Subtype.ext
    rw [inheritedOutputTop_readback]
    change generalCutTopEndEmbedding hp ha chosen
      (wellFormed.linePathWellFormed.lineEnds.topEndOf
        (data.incidence.lineOfEdge original.val)) = _
    rw [wellFormed.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact same.symm
  have owners := congrArg (fun top :
      (generalCutOutputData data wellFormed chosen side).incidence.TopEnd =>
        (generalCutOutputData data wellFormed chosen side).incidence.lineOfEdge top.val) sameTop
  simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- The actual complementary-line equivalence, with a forward map fixed
by literal original top identity, not chosen from a cardinality equality. -/
def terminalOutputComplementLineEquiv
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (side : Bool) :
    AllocatedOriginalComplementTop data wellFormed chosen side ≃
      ComplementTopLine
        (generalCutOutputData_wellFormed data wellFormed chosen side).linePathWellFormed :=
  Equiv.ofBijective (inheritedOutputComplementLine data wellFormed chosen side)
    ⟨(inheritedOutputComplementLine data wellFormed chosen side).injective,
      terminalOutputComplementLine_surjective data wellFormed schedule last hlast allC side⟩

theorem terminalOutputComplementLineEquiv_apply
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (side : Bool) (line : AllocatedOriginalComplementTop data wellFormed chosen side) :
    terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC side line =
      inheritedOutputComplementLine data wellFormed chosen side line := rfl

end

end Boltzmann.Molecule.TerminalOutputComplementTop
