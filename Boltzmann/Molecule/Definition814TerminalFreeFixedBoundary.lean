module

public import Boltzmann.Molecule.Definition814TerminalFreeLineEmbedding
public import Boltzmann.Molecule.Definition814TerminalCutTopCoordinates

/-!
# Original fixed-top input of the actual terminal free output

Every actual free top is the inherited top of its proved original owner.
Fixed status is preserved through the same component realization. Thus the
free output's supplied fixed-top tuple is a literal restriction of the
original supplied tuple, with no dependence on its free phase coordinates.

The pointwise raw readback uses original inherited edge identities. No
all-C, fullness, contact, positivity or source measure premise is needed.
This does not yet assemble the two independent singular output laws.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeFixedBoundary

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutInheritedEnds GeneralCutPhaseReader GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RetainedFixedTopDisintegration TerminalFreeLineEmbedding

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)

local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)

/-- Read the original top via the proved actual free-line embedding. -/
def terminalFreeOriginalTop (top : (Free).TopEnd) : data.incidence.TopEnd :=
  wellFormed.lineEndWellFormed.topEndOf
    (terminalFreeLineEmbedding data wellFormed schedule last hlast
      ((Free).lineOfEdge top.val))

/-- The decoded actual free top is precisely this inherited original top. -/
theorem terminalFreeOriginalTop_readback (top : (Free).TopEnd) :
    ((generalCutOutputRealization data wellFormed chosen true).topEndEquiv.symm top).val =
      generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic chosen
        (terminalFreeOriginalTop data wellFormed schedule last hlast top) := by
  have readback := terminalFreeLineEmbedding_topEnd data wellFormed schedule last hlast
    ((Free).lineOfEdge top.val)
  rw [RawIncidence.LineEndWellFormed.topEndOf_lineOfEdge] at readback
  exact readback

/-- The actual and original top have the same full edge form. -/
theorem terminalFreeOriginalTop_form (top : (Free).TopEnd) :
    (Free).edgeForm top.val =
      data.incidence.edgeForm (terminalFreeOriginalTop data wellFormed schedule last hlast top).val := by
  let restriction := generalCutOutputRealization data wellFormed chosen true
  have form : (Free).edgeForm top.val =
    (generalCutData data wellFormed chosen).incidence.edgeForm
      ((generalCutOutputRealization data wellFormed chosen true).topEndEquiv.symm top).val.val := by
    calc
      _ = (Free).edgeForm
          (restriction.topEndEquiv (restriction.topEndEquiv.symm top)).val := by
        rw [Equiv.apply_symm_apply]
      _ = _ := by
        rw [restriction.topEndEquiv_edge]
        exact restriction.edgeForm_map _
  rw [terminalFreeOriginalTop_readback data wellFormed schedule last hlast top] at form
  exact form.trans (generalCutTopEndEmbedding_form wellFormed.linePathWellFormed
    wellFormed.parentAcyclic chosen _)

/-- Literal restriction of the fixed-top index carrier. No new free-side
fixed parameter is chosen or read from a random output state. -/
def terminalFreeFixedTopEdge (top : FixedTopEdge (Free)) : FixedTopEdge data.incidence :=
  ⟨terminalFreeOriginalTop data wellFormed schedule last hlast top.val, by
    rw [RawIncidence.mem_fixedEndEdges]
    exact (terminalFreeOriginalTop_form data wellFormed schedule last hlast top.val).symm.trans
      (((Free).mem_fixedEndEdges top.val.val).mp top.property)⟩

/-- The actual free boundary input depends only on the original supplied
fixed-top tuple, including when either fixed carrier is empty. -/
def terminalFreeFixedTop {d : ℕ} (fixed : FixedTopPhase d data.incidence) :
    FixedTopPhase d (Free) :=
  fun top => fixed (terminalFreeFixedTopEdge data wellFormed schedule last hlast top)

theorem measurable_terminalFreeFixedTop (d : ℕ) :
    Measurable (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast) :=
  measurable_pi_lambda _ fun top =>
    measurable_pi_apply (terminalFreeFixedTopEdge data wellFormed schedule last hlast top)

/-- Every actual inherited free-output top reads its same original phase,
for every raw assignment, before imposing any contact law. -/
theorem terminalFree_output_top {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) (top : (Free).TopEnd) :
    (generalCutOutputState data wellFormed chosen true
        (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic chosen state)).1
        top.val =
      state.1 (terminalFreeOriginalTop data wellFormed schedule last hlast top).val := by
  let restriction := generalCutOutputRealization data wellFormed chosen true
  have edgeDecode : (restriction.edgeEquiv.symm top.val).val =
      (restriction.topEndEquiv.symm top).val.val := by
    have mapped := restriction.topEndEquiv_edge (restriction.topEndEquiv.symm top)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  change generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic
    chosen d state.1 (restriction.edgeEquiv.symm top.val).val = _
  rw [edgeDecode]
  have inherited := terminalFreeOriginalTop_readback data wellFormed schedule last hlast top
  change (restriction.topEndEquiv.symm top).val = _ at inherited
  rw [inherited]
  exact generalCutPhaseReader_named_untouched wellFormed.linePathWellFormed
    wellFormed.parentAcyclic chosen d state.1
      (generalCutEndUntouched wellFormed.linePathWellFormed chosen
        ⟨(terminalFreeOriginalTop data wellFormed schedule last hlast top).val,
          ((data.incidence.isTopEnd_iff _).mp
            (terminalFreeOriginalTop data wellFormed schedule last hlast top).property).1⟩)

/-- The complete actual free-output fixed-top reader is the SAME
original fixed-top input restriction, without a support or mass premise. -/
theorem terminalFreeFixedTop_readback {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    fixedTopReader (generalCutOutputState data wellFormed chosen true
      (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic chosen state)) =
      terminalFreeFixedTop data wellFormed schedule last hlast (fixedTopReader state) := by
  funext top
  exact terminalFree_output_top data wellFormed schedule last hlast state top.val

end

end Boltzmann.Molecule.TerminalFreeFixedBoundary
