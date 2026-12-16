module

public import Boltzmann.Molecule.Definition812GeneralCutAnchorFree
public import Boltzmann.Molecule.Definition814EndpointVectorCopyChain

/-!
# The actual no-down cut anchor is the original endpoint TOP slot

For a genuinely affected original class, the actual low-to-high atom list
is nonempty and the original bond carrier is nonempty. If the highest
selected atom has no downward bond, the general-cut anchor is the last
original bond. The existing singleton incoming-bond constructor names that
SAME last bond. Their equality below is proved from the original list,
without a supplied atom, order, branch or alignment premise.

The free-output anchor therefore reads the original presentation's TOP
slot. On the literal all-edge update this is the actual serial output,
including C scattering and position time shear. The final SAME-Q consumer
reuses the existing normalized vector-kernel/copy-chain theorem with this
actual free-output reader. It does not identify TOP with raw BOTTOM, add
the scalar radial law, or claim complete mixed-fixed/global composition.

Paper: Definition 8.3(2a), Definition 8.12(3), Figure 16 and (8.5)--(8.6).
The no-down branch is the explicit endpoint-completion audited separately;
there is no assertion of a nonexistent bottom edge inside that segment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNoDownEndpointAnchor

open Classical MeasureTheory
open RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.EndpointVectorCopyChain
open MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
variable (selection : Finset data.incidence.Atom)

private theorem originalBonds_nonempty
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection) :
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).bondsInSegment.Nonempty :=
  ⟨(affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic selection edgeClass).val,
    (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic selection edgeClass).property⟩

private theorem atomOrder_ne_nil
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection) :
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh ≠ [] := by
  intro empty
  have atomLength := length_atomsHighToLow_eq_bonds_add_one
    wf.linePathWellFormed wf.parentAcyclic
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
    (canonicalOriginalSegment_isMaximal wf.linePathWellFormed edgeClass.val)
    (affectedClass_atoms_nonempty wf.linePathWellFormed selection edgeClass)
  rw [atomsHighToLow, empty, List.reverse_nil, List.length_nil] at atomLength
  omega

/-- The first atom is read from the existing original low-to-high list. -/
def lowestAtom (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection) :
    data.incidence.Atom :=
  (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh.head
    (atomOrder_ne_nil data wf selection edgeClass)

/-- No order certificate is supplied by a caller: this is the actual head/tail. -/
theorem atomOrder_eq_lowestAtom_cons
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection) :
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh =
      lowestAtom data wf selection edgeClass ::
        (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh.tail :=
  (List.cons_head_tail (atomOrder_ne_nil data wf selection edgeClass)).symm

private theorem get_last_of_append {α : Type*} (values preceding : List α) (last : α)
    (lastEq : values = preceding ++ [last]) (index : Fin values.length)
    (indexEq : index.val = values.length - 1) : values.get index = last := by
  have indexValue : index.val = preceding.length := by
    have lengthEq := congrArg List.length lastEq
    simp only [List.length_append, List.length_singleton] at lengthEq
    omega
  apply Option.some.inj
  calc
    some (values.get index) = values[index.val]? :=
      (List.getElem?_eq_getElem index.isLt).symm
    _ = (preceding ++ [last])[preceding.length]? := by rw [indexValue, lastEq]
    _ = some last := by
      rw [List.getElem?_append_right (Nat.le_refl preceding.length)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]

/-- The general-cut anchor and singleton constructor name the same ORIGINAL
bond, not just two edges having equal phase on a diagonal. -/
theorem affectedAnchorBond_eq_singletonFirstIncomingBond
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length) :
    affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic selection edgeClass =
      singletonFirstIncomingBond wf.linePathWellFormed
        (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
        (originalBonds_nonempty data wf selection edgeClass)
        (lowestAtom data wf selection edgeClass)
        (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh.tail
        (atomOrder_eq_lowestAtom_cons data wf selection edgeClass) := by
  obtain ⟨preceding, lastEq⟩ := singletonFirstIncomingBond_last wf.linePathWellFormed
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
    (originalBonds_nonempty data wf selection edgeClass)
    (lowestAtom data wf selection edgeClass)
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh.tail
    (atomOrder_eq_lowestAtom_cons data wf selection edgeClass)
  apply Subtype.ext
  apply Subtype.ext
  rw [affectedAnchorBond, bondIndexEquiv_val]
  exact get_last_of_append _ preceding _ lastEq _
    (affectedAnchorIndex_val_of_no_down
      wf.linePathWellFormed wf.parentAcyclic selection edgeClass noDown)

/-- In this branch the highest selected original atom is literally the
derived lowest original atom, as read by the original coordinate equivalence. -/
theorem highestSelected_atom_eq_lowestAtom
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length) :
    (atomBondCountIndexEquiv wf.linePathWellFormed wf.parentAcyclic
      (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
      (canonicalOriginalSegment_isMaximal wf.linePathWellFormed edgeClass.val)
      (affectedClass_atoms_nonempty wf.linePathWellFormed selection edgeClass)
      (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic selection edgeClass)).val =
        lowestAtom data wf selection edgeClass := by
  rw [← affectedAnchorBond_child_of_no_down
    wf.linePathWellFormed wf.parentAcyclic selection edgeClass noDown,
    affectedAnchorBond_eq_singletonFirstIncomingBond data wf selection edgeClass noDown]
  exact singletonFirstIncomingBond_child wf.linePathWellFormed
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
    (originalBonds_nonempty data wf selection edgeClass)
    (lowestAtom data wf selection edgeClass)
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh.tail
    (atomOrder_eq_lowestAtom_cons data wf selection edgeClass)

/-- The branch is located by the existing genuine original TOP-port reader. -/
def anchorSlot (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (presentation : data.incidence.Definition73AtomBranchPresentation
      (lowestAtom data wf selection edgeClass)) : Fin 2 :=
  singletonEndpointAnchorSlot wf.linePathWellFormed
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
    (originalBonds_nonempty data wf selection edgeClass)
    (lowestAtom data wf selection edgeClass)
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh.tail
    (atomOrder_eq_lowestAtom_cons data wf selection edgeClass) presentation

/-- Literal raw-edge identity of the actual cut anchor and original TOP slot. -/
theorem anchorSlot_edge
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length)
    (presentation : data.incidence.Definition73AtomBranchPresentation
      (lowestAtom data wf selection edgeClass)) :
    presentation.topEdgeAtSlot (anchorSlot data wf selection edgeClass presentation) =
      (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic selection edgeClass).val.val := by
  rw [affectedAnchorBond_eq_singletonFirstIncomingBond data wf selection edgeClass noDown]
  exact singletonEndpointAnchorSlot_edge wf.linePathWellFormed
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
    (originalBonds_nonempty data wf selection edgeClass)
    (lowestAtom data wf selection edgeClass)
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val).atomsLowToHigh.tail
    (atomOrder_eq_lowestAtom_cons data wf selection edgeClass) presentation

/-- The actual free-output coordinate reads this original TOP edge for
every source assignment; no diagonal, regularity or measure premise is used. -/
theorem freeAnchor_phase
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length)
    (presentation : data.incidence.Definition73AtomBranchPresentation
      (lowestAtom data wf selection edgeClass))
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d data.incidence) :
    (generalCutOutputPhaseMeasurableEquiv data wf selection d
      (definition73RestrictStarPhase d data.incidence source)).1
        (generalCutAnchorFreeStar data wf selection edgeClass) =
      source (presentation.topEdgeAtSlot (anchorSlot data wf selection edgeClass presentation)) := by
  rw [generalCutAnchorFreeStar_phase,
    anchorSlot_edge data wf selection edgeClass noDown presentation]

/-- Under the literal all-edge update the actual cut anchor is the selected
outgoing phase, retaining both original output slots and arbitrary other edges. -/
theorem freeAnchor_update_phase
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length)
    (presentation : data.incidence.Definition73AtomBranchPresentation
      (lowestAtom data wf selection edgeClass))
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (outgoing : PhasePoint d × PhasePoint d) :
    (generalCutOutputPhaseMeasurableEquiv data wf selection d
      (definition73RestrictStarPhase d data.incidence
        (presentation.updateOutgoingAllEdgePhase source outgoing))).1
        (generalCutAnchorFreeStar data wf selection edgeClass) =
      definition73PhasePairAtSlot outgoing (anchorSlot data wf selection edgeClass presentation) := by
  rw [freeAnchor_phase data wf selection edgeClass noDown presentation]
  exact presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot
    wf.linePathWellFormed source outgoing _

/-- The original vector kernel and original bond-copy fiber can use the
actual free-output anchor directly. The SAME arbitrary joint test retains
the complete updated source and all original bonds; no new measure is defined. -/
theorem lintegral_freeAnchor_endpointVector
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (noDown : ¬ (affectedHighestSelected wf.linePathWellFormed wf.parentAcyclic
      selection edgeClass).val <
        (bondEdgesHighToLow (canonicalOriginalSegment
          wf.linePathWellFormed edgeClass.val)).length)
    (presentation : data.incidence.Definition73AtomBranchPresentation
      (lowestAtom data wf selection edgeClass))
    (d : ℕ)
    (epsilon time : ℝ) (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgePhaseConfiguration d data.incidence →
      (OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) →
        PhasePoint d) → ℝ≥0∞) :
    let n := (bondEdgesHighToLow (canonicalOriginalSegment
      wf.linePathWellFormed edgeClass.val)).length - 1
    let lengthEq : (bondEdgesHighToLow (canonicalOriginalSegment
      wf.linePathWellFormed edgeClass.val)).length = n + 1 := by
      have positive := affectedOriginalBondCount_positive
        wf.linePathWellFormed wf.parentAcyclic selection edgeClass
      dsimp only [n]
      omega
    let output := definition73SerialOutput
      (data.incidence.atomKind (lowestAtom data wf selection edgeClass)) epsilon
      (time, presentation.incomingPhasePair source)
    (∫⁻ outgoing, ∫⁻ phases, Q (presentation.updateOutgoingAllEdgePhase source outgoing) phases
      ∂endpointOriginalBondCopyFiber
        (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) d n lengthEq
        ((generalCutOutputPhaseMeasurableEquiv data wf selection d
          (definition73RestrictStarPhase d data.incidence
            (presentation.updateOutgoingAllEdgePhase source outgoing))).1
              (generalCutAnchorFreeStar data wf selection edgeClass))
      ∂definition73VectorDiracKernel
        (data.incidence.atomKind (lowestAtom data wf selection edgeClass)) epsilon
        (time, presentation.incomingPhasePair source)) =
      Q (presentation.updateOutgoingAllEdgePhase source output)
        (fun _ => definition73PhasePairAtSlot output
          (anchorSlot data wf selection edgeClass presentation)) := by
  dsimp only
  simp_rw [freeAnchor_update_phase data wf selection edgeClass noDown presentation]
  exact lintegral_endpointVector_originalBondCopy
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) d _ _
    (data.incidence.atomKind (lowestAtom data wf selection edgeClass)) epsilon
    (time, presentation.incomingPhasePair source)
    (anchorSlot data wf selection edgeClass presentation)
    (fun outgoing phases => Q (presentation.updateOutgoingAllEdgePhase source outgoing) phases)

end
end Boltzmann.Molecule.ActualNoDownEndpointAnchor
