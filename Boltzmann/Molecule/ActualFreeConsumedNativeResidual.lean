module

public import Boltzmann.Molecule.ActualFreeConsumedBranchEquiv

/-!
# Consumed free rows on their OWN actual STAR input

The earlier endpoint square is now applied to arbitrary actual free-child
STAR phases and fixed ends, not just to an original all-edge phase image.
Both residual endpoints are proved to be actual integrated STAR edges with
the same original class labels. This is the literal residual identity needed
to interpret the stable selected chain as the child's own consumed rows.
No diagonal/contact/support hypothesis, clock restriction or source law is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFreeConsumedNativeResidual

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualCutStarVectorSplit ActualFreeConsumedBranchEquiv
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (p : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)

/-- The actual lower STAR label, proved free by the literal endpoint square. -/
def freeRowBottomBond (entry : SelectedOriginalNeighbor data wf selection p) :
    BondOnSide data wf selection true entry.val.1 :=
  freeBondFinsetSubtypeEquiv data wf selection entry.val.1
    ⟨_, (free_row_phase_labels_mem data wf selection p entry).1⟩

/-- The actual predecessor/top-boundary STAR label of the same row. -/
def freeRowTopBond (entry : SelectedOriginalNeighbor data wf selection p) :
    BondOnSide data wf selection true entry.val.1 :=
  freeBondFinsetSubtypeEquiv data wf selection entry.val.1
    ⟨_, (free_row_phase_labels_mem data wf selection p entry).2⟩

private theorem output_star_whole
    (c : AffectedOriginalClass hp selection)
    (output : OriginalOrderedOutput hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection
      (affectedClass_selected_nonempty hp selection c))
    (member : (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp c.val)
      (canonicalOriginalSegment_isMaximal hp c.val)
      (affectedClass_atoms_nonempty hp selection c) selection
      (affectedClass_selected_nonempty hp selection c)).symm output ∈
        freeBondFinset data wf selection c) :
    let bond := freeBondFinsetSubtypeEquiv data wf selection c ⟨_, member⟩
    (generalCutOutputEdgeEquiv data wf selection true
      (starBlocksOutputEquiv data wf selection true (Sum.inr ⟨c, bond⟩)).val).val =
        generalCutEdgeNaming hp ha selection (Sum.inr ⟨c, Sum.inl output⟩) := by
  intro bond
  let named := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inr ⟨c, Sum.inl output⟩, orderedOutput_not_fixed _ _ output⟩
  have source : generalCutStarEdgeEquiv hp ha selection named =
      originalStarBlockEquiv hp selection (Sum.inr ⟨c, bond.val⟩) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_affected hp ha selection c
      ⟨Sum.inl output, orderedOutput_not_fixed _ _ output⟩
  have same := (outputOriginalStar_bond data wf selection true c bond).trans source.symm
  change generalCutStarEdgeEquiv hp ha selection
      (generalCutOutputStarSumEquiv data wf selection (Sum.inl
        (starBlocksOutputEquiv data wf selection true (Sum.inr ⟨c, bond⟩)))) =
    generalCutStarEdgeEquiv hp ha selection named at same
  exact congrArg Subtype.val ((generalCutStarEdgeEquiv hp ha selection).injective same)

/-- Both literal branch edges are precisely the independently labelled
actual STAR edges; original bond labels need not remain child bonds. -/
theorem free_row_native_endpoints
    (entry : SelectedOriginalNeighbor data wf selection p) :
    let row := (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val
    let pA := generalCutOutputBranchPresentationFamily data wf selection true
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    branchBottomEdge pA row =
        (starBlocksOutputEquiv data wf selection true
          (Sum.inr ⟨entry.val.1, freeRowBottomBond data wf selection p entry⟩)).val ∧
      branchTopEdge pA row =
        (starBlocksOutputEquiv data wf selection true
          (Sum.inr ⟨entry.val.1, freeRowTopBond data wf selection p entry⟩)).val := by
  intro row pA
  have endpoints := free_row_named_endpoints data wf selection p entry
  have members := free_row_phase_labels_mem data wf selection p entry
  constructor
  · apply (generalCutOutputEdgeEquiv data wf selection true).injective
    apply Subtype.ext
    exact endpoints.1.trans
      (output_star_whole data wf selection entry.val.1 _ members.1).symm
  · apply (generalCutOutputEdgeEquiv data wf selection true).injective
    apply Subtype.ext
    exact endpoints.2.trans
      (output_star_whole data wf selection entry.val.1 _ members.2).symm

/-- Actual child residual at arbitrary native input, fixed parameters and
all signed clocks. This is an exact difference, not an AE diagonal claim. -/
theorem free_row_native_residual
    (entry : SelectedOriginalNeighbor data wf selection p)
    (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d (Free))
    (input : Definition73RealAssociatedVariables d (Free)) :
    let row := (selectedOriginalNeighborEquivFreeRows data wf selection p entry).val
    let pA := generalCutOutputBranchPresentationFamily data wf selection true
      (generalCutOriginalBranchPresentationFamily hp ha selection p)
    branchPrintedResidual pA epsilon
        (definition73GlueFixedPhase d (Free) fixed input.1, input.2) row =
      input.1 (starBlocksOutputEquiv data wf selection true
        (Sum.inr ⟨entry.val.1, freeRowTopBond data wf selection p entry⟩)) -
      input.1 (starBlocksOutputEquiv data wf selection true
        (Sum.inr ⟨entry.val.1, freeRowBottomBond data wf selection p entry⟩)) := by
  intro row pA
  have decoded : (generalCutOutputAtomEquiv data wf selection true row.1).val =
      (affectedNeighborCoordinate hp p selection entry.val).1 :=
    congrArg (fun pair : data.incidence.Atom × Bool => pair.1)
      (selectedOriginalNeighborEquivFreeRows_decode data wf selection p entry)
  have kind : (Free).atomKind row.1 = .O := by
    rw [generalCutOutput_atomKind, decoded]
    exact (OriginalChainBranchResidual.neighborCoordinate_spec hp p
      (canonicalOriginalSegment hp entry.val.1.val) entry.val.2).1
  have edges := free_row_native_endpoints data wf selection p entry
  rw [branchPrintedResidual_of_overlap pA epsilon _ row kind, edges.2, edges.1]
  exact congrArg₂ (fun x y : PhasePoint d => x - y)
    (definition73GlueFixedPhase_apply_star d (Free) fixed input.1 _)
    (definition73GlueFixedPhase_apply_star d (Free) fixed input.1 _)

end
end Boltzmann.Molecule.ActualFreeConsumedNativeResidual
