module

public import Boltzmann.Molecule.Definition814TerminalFixedLineEmbedding
public import Boltzmann.Molecule.Definition814TerminalOutputComplementTop
public import Boltzmann.Molecule.Definition814TerminalFreeLineEmbedding
public import Boltzmann.Molecule.Definition73BackwardSpectatorReconstruction

/-!
# Inherited fixed-output tops are omitted free-output spectators

The actual component allocation puts an inherited fixed-output top in the
false fiber. If its original owner were a free-output line, the actual free
top decoder would put the SAME inherited top in the true fiber. Original
top uniqueness and the literal end embeddings rule this out.

The complementary-top specialization uses the actual C678 end equivalence.
The fixed-top specialization uses the actual C667 inherited fixed-edge
decoder; its original top status is proved by untouched-incidence reflection.
No owner equality, allocation certificate, fullness, fixed-ends-are-top or
measure hypothesis is added. All readbacks are pointwise, with arbitrary
phase tuples, and do not discard original empty lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedTopSpectator

open Classical
open RawIncidence.OvSegment GeneralCutRaw GeneralCutInheritedEnds GeneralCutFixedData
open GeneralCutArity
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open TerminalFixedLine BackwardSpectatorReconstruction

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed chosen)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen false)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)
local notation "embedding" => terminalFreeLineEmbedding data wellFormed schedule last hlast

/-- A literal inherited top of the actual fixed output cannot have an
original owner in the actual free-output line embedding. -/
theorem terminalFixed_inheritedTop_not_free
    (top : (Fixed).TopEnd) (original : data.incidence.TopEnd)
    (inherited :
      ((generalCutOutputRealization data wellFormed chosen false).topEndEquiv.symm top).val =
        generalCutTopEndEmbedding hp ha chosen original) :
    data.incidence.lineOfEdge original.val ∉ Set.range embedding := by
  let fixedRetained :=
    (generalCutOutputRealization data wellFormed chosen false).topEndEquiv.symm top
  have fixedAllocation := (generalCutOutput_component_mem_iff data wellFormed chosen
    false fixedRetained.val.val).mp fixedRetained.property
  change decide (GeneralCutEdgeFree data wellFormed chosen
    ((generalCutOutputRealization data wellFormed chosen false).topEndEquiv.symm top).val.val) =
      false at fixedAllocation
  rw [inherited] at fixedAllocation
  rintro ⟨line, sameOwner⟩
  let freeRetained := (generalCutOutputRealization data wellFormed chosen true).topEndEquiv.symm
    ((generalCutOutputData_wellFormed data wellFormed chosen true).lineEndWellFormed.topEndOf line)
  have freeAllocation := (generalCutOutput_component_mem_iff data wellFormed chosen
    true freeRetained.val.val).mp freeRetained.property
  have freeInherited := terminalFreeLineEmbedding_topEnd data wellFormed schedule last hlast line
  rw [sameOwner, wellFormed.lineEndWellFormed.topEndOf_lineOfEdge] at freeInherited
  change decide (GeneralCutEdgeFree data wellFormed chosen
    ((generalCutOutputRealization data wellFormed chosen true).topEndEquiv.symm
      ((generalCutOutputData_wellFormed data wellFormed chosen true).lineEndWellFormed.topEndOf line)).val.val) =
      true at freeAllocation
  rw [freeInherited, fixedAllocation] at freeAllocation
  cases freeAllocation

/-- The existing old-line projection of this same inherited fixed top
is its original owner; no abstract owner compatibility is assumed. -/
theorem terminalFixed_inheritedTop_oldLine
    (top : (Fixed).TopEnd) (original : data.incidence.TopEnd)
    (inherited :
      ((generalCutOutputRealization data wellFormed chosen false).topEndEquiv.symm top).val =
        generalCutTopEndEmbedding hp ha chosen original) :
    outputOldLine data wellFormed chosen false ((Fixed).lineOfEdge top.val) =
      data.incidence.lineOfEdge original.val := by
  let restriction := generalCutOutputRealization data wellFormed chosen false
  have edgeDecode : (restriction.edgeEquiv.symm top.val).val =
      (restriction.topEndEquiv.symm top).val.val := by
    have mapped := restriction.topEndEquiv_edge (restriction.topEndEquiv.symm top)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  rw [outputOldLine_lineOfEdge, edgeDecode]
  change (generalCutRaw hp ha chosen).lineOfEdge
    (((generalCutOutputRealization data wellFormed chosen false).topEndEquiv.symm top).val.val) = _
  rw [inherited]
  exact generalCutRaw_untouched_lineOfEdge hp ha chosen
    (generalCutEndUntouched hp chosen
      ⟨original.val, ((data.incidence.isTopEnd_iff original.val).mp original.property).1⟩)

/-- An original complementary top allocated to the fixed output is
outside the free line image, using its literal inherited output top. -/
theorem terminalFixed_allocatedComplement_not_free
    (line : AllocatedOriginalComplementTop data wellFormed chosen false) :
    line.val.val ∉ Set.range embedding := by
  have omitted := terminalFixed_inheritedTop_not_free data wellFormed schedule last hlast
    (inheritedOutputTop data wellFormed chosen false
      ⟨(hp).lineEnds.topEndOf line.val.val, line.property⟩)
    ((hp).lineEnds.topEndOf line.val.val)
    (inheritedOutputTop_readback data wellFormed chosen false
      ⟨(hp).lineEnds.topEndOf line.val.val, line.property⟩)
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using omitted

/-- The actual complementary-line equivalence recovers the original
owner of every fixed-output complementary top outside the free image. -/
theorem terminalFixed_complement_not_free
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (line : ComplementTopLine fixedPath) :
    ((terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC false).symm
      line).val.val ∉ Set.range embedding :=
  terminalFixed_allocatedComplement_not_free data wellFormed schedule last hlast _

/-- The actual fixed-line embedding and the literal inherited
complementary-top map read the same original line. -/
theorem terminalFixed_inheritedComplement_owner
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (line : AllocatedOriginalComplementTop data wellFormed chosen false) :
    terminalFixedLineEmbedding data wellFormed schedule last hlast allC
        (inheritedOutputComplementLine data wellFormed chosen false line).val =
      line.val.val := by
  have owner := terminalFixed_inheritedTop_oldLine data wellFormed schedule last
    (inheritedOutputTop data wellFormed chosen false
      ⟨(hp).lineEnds.topEndOf line.val.val, line.property⟩)
    ((hp).lineEnds.topEndOf line.val.val)
    (inheritedOutputTop_readback data wellFormed chosen false
      ⟨(hp).lineEnds.topEndOf line.val.val, line.property⟩)
  change outputOldLine data wellFormed chosen false
      ((Fixed).lineOfEdge
        (inheritedOutputTop data wellFormed chosen false
          ⟨(hp).lineEnds.topEndOf line.val.val, line.property⟩).val) = line.val.val
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owner

/-- The inverse actual complementary-top equivalence is exactly the
fixed line's original owner, not an unrelated same-cardinality reader. -/
theorem terminalFixed_complement_owner
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (line : ComplementTopLine fixedPath) :
    terminalFixedLineEmbedding data wellFormed schedule last hlast allC line.val =
      ((terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC false).symm
        line).val.val := by
  let equivalence := terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC false
  have owner := terminalFixed_inheritedComplement_owner data wellFormed schedule last hlast allC
    (equivalence.symm line)
  change terminalFixedLineEmbedding data wellFormed schedule last hlast allC
    (equivalence (equivalence.symm line)).val = (equivalence.symm line).val.val at owner
  rw [Equiv.apply_symm_apply] at owner
  exact owner

private theorem inheritedFixedTop_originalTop
    (edge : FixedTopEdge (Fixed)) (original : Definition73FixedEdge data.incidence)
    (inherited : generalCutFixedEdgeEquiv hp ha chosen
      (outputFixedTopWholeEdge data wellFormed chosen false edge) = Sum.inl original) :
    ∃ originalTop : data.incidence.TopEnd,
      originalTop.val = original.val ∧
      ((generalCutOutputRealization data wellFormed chosen false).topEndEquiv.symm edge.val).val =
        generalCutTopEndEmbedding hp ha chosen originalTop := by
  let restriction := generalCutOutputRealization data wellFormed chosen false
  let retained := restriction.topEndEquiv.symm edge.val
  have edgeDecode : (restriction.edgeEquiv.symm edge.val.val).val = retained.val.val := by
    have mapped := restriction.topEndEquiv_edge retained
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  have encoded := congrArg (generalCutFixedEdgeEquiv hp ha chosen).symm inherited
  rw [Equiv.symm_apply_apply] at encoded
  have literal := congrArg (fun wholeEdge : Definition73FixedEdge Whole => wholeEdge.val) encoded
  rw [generalCutFixedEdgeEquiv_symm_original_val] at literal
  have sameEdge : retained.val.val = generalCutEdgeNaming hp ha chosen
      (Sum.inl (originalFixedUntouched hp chosen original)) := edgeDecode.symm.trans literal
  have originalTop : data.incidence.IsTopEnd original.val := by
    have top := retained.val.property
    rw [sameEdge] at top
    change (generalCutRaw hp ha chosen).IsTopEnd
      (generalCutEdgeNaming hp ha chosen (Sum.inl (originalFixedUntouched hp chosen original))) at top
    rw [RawIncidence.isTopEnd_iff, RawIncidence.mem_endEdges,
      generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at top
    rw [data.incidence.isTopEnd_iff, data.incidence.mem_endEdges]
    exact top
  refine ⟨⟨original.val, originalTop⟩, rfl, ?_⟩
  apply Subtype.ext
  exact sameEdge

/-- The actual C667 inherited fixed-top decoder identifies an original
owner outside the free image. Its original top status is derived. -/
theorem terminalFixed_inheritedFixedTop_not_free
    (edge : FixedTopEdge (Fixed)) (original : Definition73FixedEdge data.incidence)
    (inherited : generalCutFixedEdgeEquiv hp ha chosen
      (outputFixedTopWholeEdge data wellFormed chosen false edge) = Sum.inl original) :
    data.incidence.lineOfEdge original.val ∉ Set.range embedding := by
  obtain ⟨originalTop, sameEdge, decoded⟩ :=
    inheritedFixedTop_originalTop data wellFormed schedule last edge original inherited
  have omitted := terminalFixed_inheritedTop_not_free
    data wellFormed schedule last hlast edge.val originalTop decoded
  simpa only [sameEdge] using omitted

/-- The reconstructed phase at a literal inherited fixed-side original
top reads the SAME supplied original top, independently of free phases. -/
theorem terminalFixed_inheritedTop_lineExtend {d : ℕ}
    (top : (Fixed).TopEnd) (original : data.incidence.TopEnd)
    (inherited :
      ((generalCutOutputRealization data wellFormed chosen false).topEndEquiv.symm top).val =
        generalCutTopEndEmbedding hp ha chosen original)
    (source : Definition73LinePhaseConfiguration d data.incidence)
    (small : Definition73LinePhaseConfiguration d (Free)) :
    lineExtend embedding source small (data.incidence.lineOfEdge original.val) =
      source (data.incidence.lineOfEdge original.val) :=
  lineExtend_omitted embedding source small _
    (terminalFixed_inheritedTop_not_free data wellFormed schedule last hlast top original inherited)

/-- The actual fixed-output complementary coordinate is a true omitted
spectator in the free-line extension, not a replaced or normalized variable. -/
theorem terminalFixed_complement_lineExtend {d : ℕ}
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (line : ComplementTopLine fixedPath)
    (source : Definition73LinePhaseConfiguration d data.incidence)
    (small : Definition73LinePhaseConfiguration d (Free)) :
    lineExtend embedding source small
        ((terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC false).symm
          line).val.val =
      source ((terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC false).symm
        line).val.val :=
  lineExtend_omitted embedding source small _
    (terminalFixed_complement_not_free data wellFormed schedule last hlast allC line)

/-- Readback stated directly on the actual fixed-output complementary
line through its actual embedding; the original owner was proved above. -/
theorem terminalFixed_complement_embedded_lineExtend {d : ℕ}
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (line : ComplementTopLine fixedPath)
    (source : Definition73LinePhaseConfiguration d data.incidence)
    (small : Definition73LinePhaseConfiguration d (Free)) :
    lineExtend embedding source small
        (terminalFixedLineEmbedding data wellFormed schedule last hlast allC line.val) =
      source ((terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC false).symm
        line).val.val := by
  rw [terminalFixed_complement_owner]
  exact terminalFixed_complement_lineExtend data wellFormed schedule last hlast allC line source small

/-- The actual inherited fixed-top parameter is unchanged by every free
phase input. Only the literal C667 inherited-branch equality is required. -/
theorem terminalFixed_inheritedFixedTop_lineExtend {d : ℕ}
    (edge : FixedTopEdge (Fixed)) (original : Definition73FixedEdge data.incidence)
    (inherited : generalCutFixedEdgeEquiv hp ha chosen
      (outputFixedTopWholeEdge data wellFormed chosen false edge) = Sum.inl original)
    (source : Definition73LinePhaseConfiguration d data.incidence)
    (small : Definition73LinePhaseConfiguration d (Free)) :
    lineExtend embedding source small (data.incidence.lineOfEdge original.val) =
      source (data.incidence.lineOfEdge original.val) :=
  lineExtend_omitted embedding source small _
    (terminalFixed_inheritedFixedTop_not_free data wellFormed schedule last hlast edge original inherited)

/-- The inherited fixed-top readback also holds directly at the actual
fixed-line embedding, with no additional owner-matching hypothesis. -/
theorem terminalFixed_inheritedFixedTop_embedded_lineExtend {d : ℕ}
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (edge : FixedTopEdge (Fixed)) (original : Definition73FixedEdge data.incidence)
    (inherited : generalCutFixedEdgeEquiv hp ha chosen
      (outputFixedTopWholeEdge data wellFormed chosen false edge) = Sum.inl original)
    (source : Definition73LinePhaseConfiguration d data.incidence)
    (small : Definition73LinePhaseConfiguration d (Free)) :
    lineExtend embedding source small
        (terminalFixedLineEmbedding data wellFormed schedule last hlast allC
          ((Fixed).lineOfEdge edge.val.val)) =
      source (data.incidence.lineOfEdge original.val) := by
  obtain ⟨originalTop, sameEdge, decoded⟩ :=
    inheritedFixedTop_originalTop data wellFormed schedule last edge original inherited
  have owner : terminalFixedLineEmbedding data wellFormed schedule last hlast allC
      ((Fixed).lineOfEdge edge.val.val) = data.incidence.lineOfEdge original.val := by
    change outputOldLine data wellFormed chosen false ((Fixed).lineOfEdge edge.val.val) = _
    simpa only [sameEdge] using
      terminalFixed_inheritedTop_oldLine data wellFormed schedule last edge.val originalTop decoded
  rw [owner]
  exact terminalFixed_inheritedFixedTop_lineExtend data wellFormed schedule last hlast
    edge original inherited source small

end

end Boltzmann.Molecule.TerminalFixedTopSpectator
