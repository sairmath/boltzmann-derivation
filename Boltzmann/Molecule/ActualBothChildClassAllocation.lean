module

public import Boltzmann.Molecule.ActualNestedUnionClassAllocation

/-!
# Newly affected original classes in either actual child

The child selection is decoded from the ACTUAL free or fixed output. Every
original class newly affected there is wholly on that parent side. Its
original bonds are untouched by the first cut and are literal bonds on the
chosen output, with exact original-label and source-phase readback.

For the fixed side, an actual original bond port witnesses failure of the
free allocation predicate. No empty edge is declared fixed from a vacuous
incidence argument. The original first-free bond set is therefore all bonds
for a newly affected free-child class and EMPTY for a newly affected
fixed-child class. The latter classes must retain their genuine original
chain on the fixed side in the separate source construction.

This module proves geometry only. It does not infer a source measure from
support, identify a child canonical maximal-class chain, or claim an entire
mixed cut-tree operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBothChildClassAllocation

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.OriginalVectorChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open ActualCutStarVectorSplit OriginalUnionClassMeasure

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf selection side)

/-- Original atom names of a selection in either actual first output. -/
def originalChildSelection (child : Finset (Out).Atom) : Finset (M).Atom :=
  child.image fun atom => (generalCutOutputAtomEquiv data wf selection side atom).val

/-- Decoding retains the actual Boolean parent-side allocation. -/
theorem originalChildSelection_side (child : Finset (Out).Atom)
    {atom : (M).Atom} (member : atom ∈ originalChildSelection data wf selection side child) :
    decide (atom ∈ selection) = side := by
  obtain ⟨childAtom, _chosen, rfl⟩ := Finset.mem_image.mp member
  exact (generalCutOutputAtomEquiv data wf selection side childAtom).property

/-- Duplicate-free original union classes not already affected at the parent. -/
abbrev NewlyAffectedClass (child : Finset (Out).Atom) :=
  {edgeClass : UnionClass hp selection (originalChildSelection data wf selection side child) //
    ¬ OriginalClassAffected hp selection edgeClass.val}

variable (child : Finset (MoleculeData.incidence
  (generalCutOutputData data wf selection side)).Atom)

/-- A newly affected class is wholly on the selected ACTUAL output side. -/
theorem newlyAffected_all_atoms_side
    (edgeClass : NewlyAffectedClass data wf selection side child) :
    ∀ atom ∈ (M).segmentAtoms
      (canonicalOriginalSegment hp edgeClass.val.val).firstEdge,
        decide (atom ∈ selection) = side := by
  have affected : OriginalClassAffected hp
      (originalChildSelection data wf selection side child) edgeClass.val.val :=
    edgeClass.val.property.resolve_left edgeClass.property
  obtain ⟨chosen, chosenIncident, chosenChild⟩ := affected.1
  have chosenSide := originalChildSelection_side data wf selection side child chosenChild
  intro atom incident
  by_cases chosenSelected : chosen ∈ selection
  · have selected : atom ∈ selection := by
      by_contra outside
      exact edgeClass.property ⟨⟨chosen, chosenIncident, chosenSelected⟩,
        ⟨atom, incident, outside⟩⟩
    simpa [chosenSelected, selected] using chosenSide
  · have outside : atom ∉ selection := by
      intro selected
      exact edgeClass.property ⟨⟨atom, incident, selected⟩,
        ⟨chosen, chosenIncident, chosenSelected⟩⟩
    simpa [chosenSelected, outside] using chosenSide

private theorem canonical_bond_class (edgeClass : (M).MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
    (M).maximalOvSegmentOf bond.val.val = edgeClass := by
  have member : bond.val.val ∈ edgeClass.val := by
    rw [← canonicalOriginalSegment_edges hp edgeClass]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment hp edgeClass) bond.val).mp bond.property)
  exact ((M).existsUnique_maximalOvSegment bond.val.val).unique
    ((M).mem_maximalOvSegmentOf bond.val.val) member

/-- The newly affected original bond is untouched at the FIRST cut. -/
def newlyAffectedBondUntouched
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    OriginalUntouchedStar hp selection := by
  refine ⟨⟨bond.val.val, ?_⟩, ?_⟩
  · intro affected
    apply edgeClass.property
    have same := canonical_bond_class data wf edgeClass.val.val bond
    have classAffected := affected.2
    rw [same] at classAffected
    exact classAffected
  · intro fixed
    rw [bond.val.property] at fixed
    exact EdgeForm.noConfusion fixed

private theorem newlyAffected_named_bond_side
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    decide (GeneralCutEdgeFree data wf selection
      (generalCutEdgeNaming hp ha selection
        (Sum.inl (newlyAffectedBondUntouched data wf selection side child
          edgeClass bond).val))) = side := by
  let untouched := newlyAffectedBondUntouched data wf selection side child edgeClass bond
  let port := wf.linePathWellFormed.bondOrientation.portOnSide bond.val .bottom
  have originalIncident : (M).portEdge port = bond.val.val :=
    wf.linePathWellFormed.bondOrientation.portEdge_portOnSide bond.val .bottom
  have incident : (generalCutData data wf selection).incidence.portEdge port =
      generalCutEdgeNaming hp ha selection (Sum.inl untouched.val) :=
    (generalCutRaw_untouched_fiber hp ha selection untouched.val port).mpr originalIncident
  have atomIncident : (M).portAtom port ∈
      (M).segmentAtoms (canonicalOriginalSegment hp edgeClass.val.val).firstEdge := by
    apply ((M).mem_segmentAtoms _ _).mpr
    refine ⟨port, rfl, ?_⟩
    rw [originalIncident]
    exact (canonicalOriginalSegment hp edgeClass.val.val).sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment _ bond.val).mp bond.property)
  have atomSide := newlyAffected_all_atoms_side data wf selection side child
    edgeClass ((M).portAtom port) atomIncident
  have allocation := generalCutEdgeFree_iff_of_port data wf selection
    (generalCutEdgeNaming hp ha selection (Sum.inl untouched.val)) port incident
  change decide (GeneralCutEdgeFree data wf selection
    (generalCutEdgeNaming hp ha selection (Sum.inl untouched.val))) = side
  rw [allocation]
  cases side <;> simpa using atomSide

/-- Actual allocation to the chosen complete-component output, including
the fixed-child case with a genuine incident-port witness. -/
def newlyAffectedBondOnParentSide
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    UntouchedOnSide data wf selection side := by
  let untouched := newlyAffectedBondUntouched data wf selection side child edgeClass bond
  refine ⟨untouched, ?_⟩
  let whole : Definition73StarEdge (generalCutIncidence hp ha selection) :=
    generalCutStarNamedEquiv hp ha selection ⟨Sum.inl untouched.val, untouched.property⟩
  have readback : generalCutStarEdgeEquiv hp ha selection whole =
      originalStarBlockEquiv hp selection (Sum.inl untouched) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property
  rw [originalStarSide_eq_actual, ← readback, Equiv.symm_apply_apply]
  exact newlyAffected_named_bond_side data wf selection side child edgeClass bond

/-- The original union bond's literal first-output side. -/
theorem newlyAffectedBond_side
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    OriginalStarSide data wf selection
      (OriginalUnionStarSource.starBlockEquiv hp selection
        (originalChildSelection data wf selection side child) (Sum.inr ⟨edgeClass.val, bond⟩)) =
      side := by
  exact (newlyAffectedBondOnParentSide data wf selection side child edgeClass bond).property

/-- Construct the actual child star edge via the existing sidewise chart. -/
def newlyAffectedBondOutput
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    Definition73StarEdge Out :=
  starBlocksOutputEquiv data wf selection side
    (Sum.inl (newlyAffectedBondOnParentSide data wf selection side child edgeClass bond))

/-- Both actual outputs recover the SAME original bond, not a replacement label. -/
theorem newlyAffectedBondOutput_original
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (outputOriginalStar data wf selection side
      (newlyAffectedBondOutput data wf selection side child edgeClass bond)).val = bond.val.val := by
  rw [newlyAffectedBondOutput, outputOriginalStar_untouched]
  rfl

private theorem newlyAffectedBondOutput_whole
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (generalCutOutputEdgeEquiv data wf selection side
      (newlyAffectedBondOutput data wf selection side child edgeClass bond).val).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inl (newlyAffectedBondUntouched data wf selection side child edgeClass bond).val) := by
  let untouched := newlyAffectedBondUntouched data wf selection side child edgeClass bond
  let whole : Definition73StarEdge (generalCutIncidence hp ha selection) :=
    generalCutStarNamedEquiv hp ha selection ⟨Sum.inl untouched.val, untouched.property⟩
  have labels : outputOriginalStar data wf selection side
      (newlyAffectedBondOutput data wf selection side child edgeClass bond) =
      generalCutStarEdgeEquiv hp ha selection whole := by
    apply Subtype.ext
    rw [newlyAffectedBondOutput_original]
    exact (generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property).symm
  cases side <;>
    exact congrArg Subtype.val ((generalCutStarEdgeEquiv hp ha selection).injective labels)

/-- The actual output variable remains a BOND on either side. -/
theorem newlyAffectedBondOutput_form
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (Out).edgeForm (newlyAffectedBondOutput data wf selection side child edgeClass bond).val =
      .bond := by
  rw [← generalCutOutputEdgeEquiv_edgeForm, newlyAffectedBondOutput_whole]
  change (generalCutRaw hp ha selection).edgeForm _ = .bond
  rw [generalCutRaw_untouched_edgeForm]
  exact bond.val.property

/-- Exact source phase readback through the ACTUAL sidewise output label. -/
theorem newlyAffected_union_phase_readback (d : ℕ)
    (block : OriginalUnionStarSource.UnionPhaseBlocks hp selection
      (originalChildSelection data wf selection side child) d)
    (edgeClass : NewlyAffectedClass data wf selection side child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    OriginalUnionStarSource.starReader hp selection
      (originalChildSelection data wf selection side child) d block
      (outputOriginalStar data wf selection side
        (newlyAffectedBondOutput data wf selection side child edgeClass bond)) =
      block.2 edgeClass.val bond := by
  have sourceLabel : outputOriginalStar data wf selection side
      (newlyAffectedBondOutput data wf selection side child edgeClass bond) =
      OriginalUnionStarSource.starBlockEquiv hp selection
        (originalChildSelection data wf selection side child) (Sum.inr ⟨edgeClass.val, bond⟩) := by
    apply Subtype.ext
    exact newlyAffectedBondOutput_original data wf selection side child edgeClass bond
  rw [sourceLabel, OriginalUnionStarSource.starReader_block]
  rfl

/-- The actual first-free subset is full for a free-child newly affected
class and empty for a fixed-child newly affected class. No nonempty premise. -/
theorem newlyAffected_firstFreeBonds
    (edgeClass : NewlyAffectedClass data wf selection side child) :
    Finset.univ.filter (fun bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) =>
      OriginalStarSide data wf selection
        (OriginalUnionStarSource.starBlockEquiv hp selection
          (originalChildSelection data wf selection side child) (Sum.inr ⟨edgeClass.val, bond⟩)) =
        true) = if side then Finset.univ else ∅ := by
  ext bond
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    newlyAffectedBond_side data wf selection side child edgeClass bond]
  cases side <;> simp

end

end Boltzmann.Molecule.ActualBothChildClassAllocation
