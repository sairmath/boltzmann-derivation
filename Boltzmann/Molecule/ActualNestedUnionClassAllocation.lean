module

public import Boltzmann.Molecule.ActualNestedConsumedMask
public import Boltzmann.Molecule.Definition814ActualCutStarVectorSplit
public import Boltzmann.Molecule.OriginalUnionStarSource

/-!
# Newly affected original classes are wholly in the actual parent-free output

The second selection is on the ACTUAL first-free output, and is decoded by
its existing atom equivalence. A class in the original union which was not
affected by the first selection is therefore wholly selected by the first
selection. Its original bonds are untouched in the first cut, and each is
an actual BOND of the first-free output with the same original label.

The exact carrier equivalence below is with the first-free original-label
subcarrier, not yet a claim identifying the child's canonical maximal
oriented representative. Original class membership, source phase readback,
and actual free allocation are proved, not passed as geometry premises.
Already first-affected classes use the existing nested class disintegration;
no new chain measure, integral identity, profile limit or P8.18 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedUnionClassAllocation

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
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "F" => MoleculeData.incidence (generalCutOutputData data wf selection true)

/-- The child's selection on the actual first-free atom carrier, decoded
to the SAME original atom identities. -/
def originalChildSelection (childSelection : Finset (F).Atom) : Finset (M).Atom :=
  childSelection.image fun atom =>
    (generalCutOutputAtomEquiv data wf selection true atom).val

/-- Nesting is a theorem about the actual output atom equivalence. -/
theorem originalChildSelection_subset (childSelection : Finset (F).Atom) :
    originalChildSelection data wf selection childSelection ⊆ selection := by
  intro atom member
  obtain ⟨child, _chosen, rfl⟩ := Finset.mem_image.mp member
  exact of_decide_eq_true (generalCutOutputAtomEquiv data wf selection true child).property

/-- Original union classes newly affected at the actual child cut. The
union remains duplicate-free; no second copy of a first-affected class. -/
abbrev NewlyAffectedClass (childSelection : Finset (F).Atom) :=
  {edgeClass : UnionClass hp selection
      (originalChildSelection data wf selection childSelection) //
    ¬ OriginalClassAffected hp selection edgeClass.val}

variable (childSelection : Finset (MoleculeData.incidence (generalCutOutputData data wf selection true)).Atom)


/-- Mixed child selection together with unmixed parent selection forces
EVERY incident original segment atom into the actual parent selection. -/
theorem newlyAffected_all_atoms_selected (edgeClass : (NewlyAffectedClass data wf selection childSelection)) :
    ∀ atom ∈ (M).segmentAtoms
      (canonicalOriginalSegment hp edgeClass.val.val).firstEdge, atom ∈ selection := by
  have affected : OriginalClassAffected hp (originalChildSelection data wf selection childSelection) edgeClass.val.val :=
    edgeClass.val.property.resolve_left edgeClass.property
  obtain ⟨chosen, chosenIncident, chosenChild⟩ := affected.1
  have chosenParent := originalChildSelection_subset data wf selection childSelection chosenChild
  intro atom incident
  by_contra outside
  exact edgeClass.property ⟨⟨chosen, chosenIncident, chosenParent⟩,
    ⟨atom, incident, outside⟩⟩

private theorem canonical_bond_class (edgeClass : (M).MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
    (M).maximalOvSegmentOf bond.val.val = edgeClass := by
  have member : bond.val.val ∈ edgeClass.val := by
    rw [← canonicalOriginalSegment_edges hp edgeClass]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment hp edgeClass) bond.val).mp bond.property)
  exact ((M).existsUnique_maximalOvSegment bond.val.val).unique
    ((M).mem_maximalOvSegmentOf bond.val.val) member

/-- Each newly affected ORIGINAL bond is in the first cut's literal
untouched nonfixed block, not a replacement phase label. -/
def newlyAffectedBondUntouched (edgeClass : (NewlyAffectedClass data wf selection childSelection))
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

private theorem newlyAffected_named_bond_free (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    GeneralCutEdgeFree data wf selection
      (generalCutEdgeNaming hp ha selection
        (Sum.inl (newlyAffectedBondUntouched data wf selection childSelection
          edgeClass bond).val)) := by
  intro port incident
  have originalIncident := (generalCutRaw_untouched_fiber hp ha selection
    (newlyAffectedBondUntouched data wf selection childSelection edgeClass bond).val port).mp
      incident
  apply newlyAffected_all_atoms_selected data wf selection childSelection edgeClass
  apply ((M).mem_segmentAtoms _ _).mpr
  refine ⟨port, rfl, ?_⟩
  rw [originalIncident]
  exact (canonicalOriginalSegment hp edgeClass.val.val).sameMaximalOvSegment_firstEdge_of_mem
    ((mem_bondsInSegment _ bond.val).mp bond.property)

/-- Every newly affected bond is ACTUALLY allocated to the parent-free
complete-component output; no allocation hypothesis is retained. -/
def newlyAffectedBondOnParentFree (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    UntouchedOnSide data wf selection true := by
  let untouched := newlyAffectedBondUntouched data wf selection childSelection edgeClass bond
  refine ⟨untouched, ?_⟩
  let whole : Definition73StarEdge (generalCutIncidence hp ha selection) :=
    generalCutStarNamedEquiv hp ha selection ⟨Sum.inl untouched.val, untouched.property⟩
  have readback : generalCutStarEdgeEquiv hp ha selection whole =
      originalStarBlockEquiv hp selection (Sum.inl untouched) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property
  rw [originalStarSide_eq_actual, ← readback, Equiv.symm_apply_apply]
  exact decide_eq_true (newlyAffected_named_bond_free data wf selection childSelection edgeClass bond)

/-- The exact first-free star variable, built through the EXISTING
sidewise block/output equivalence. -/
def newlyAffectedBondOutput (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    Definition73StarEdge F :=
  starBlocksOutputEquiv data wf selection true
    (Sum.inl (newlyAffectedBondOnParentFree data wf selection childSelection edgeClass bond))

/-- Actual output readback is the same literal original bond. -/
theorem newlyAffectedBondOutput_original (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (outputOriginalStar data wf selection true
      (newlyAffectedBondOutput data wf selection childSelection edgeClass bond)).val =
        bond.val.val := by
  rw [newlyAffectedBondOutput, outputOriginalStar_untouched]
  rfl

private theorem newlyAffectedBondOutput_whole (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (generalCutOutputEdgeEquiv data wf selection true
      (newlyAffectedBondOutput data wf selection childSelection edgeClass bond).val).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inl (newlyAffectedBondUntouched data wf selection childSelection edgeClass bond).val) := by
  let untouched := newlyAffectedBondUntouched data wf selection childSelection edgeClass bond
  let whole : Definition73StarEdge (generalCutIncidence hp ha selection) :=
    generalCutStarNamedEquiv hp ha selection ⟨Sum.inl untouched.val, untouched.property⟩
  have labels : outputOriginalStar data wf selection true
      (newlyAffectedBondOutput data wf selection childSelection edgeClass bond) =
      generalCutStarEdgeEquiv hp ha selection whole := by
    apply Subtype.ext
    rw [newlyAffectedBondOutput_original]
    exact (generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property).symm
  have wholeEq := (generalCutStarEdgeEquiv hp ha selection).injective labels
  exact congrArg Subtype.val wholeEq

/-- Untouched original bonds remain BONDS, not merely nonfixed phase
labels, on the actual parent-free molecule. -/
theorem newlyAffectedBondOutput_form (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (F).edgeForm (newlyAffectedBondOutput data wf selection childSelection edgeClass bond).val =
      .bond := by
  rw [← generalCutOutputEdgeEquiv_edgeForm,
    newlyAffectedBondOutput_whole]
  change (generalCutRaw hp ha selection).edgeForm _ = .bond
  rw [generalCutRaw_untouched_edgeForm]
  exact bond.val.property

/-- Parent-free stars whose ORIGINAL readback is a bond in this SAME
original canonical segment. This is not a substituted child class. -/
abbrev NewlyAffectedFreeBondCarrier (edgeClass : (NewlyAffectedClass data wf selection childSelection)) :=
  {edge : Definition73StarEdge F //
    (M).edgeForm (outputOriginalStar data wf selection true edge).val = .bond ∧
      (outputOriginalStar data wf selection true edge).val ∈
        (canonicalOriginalSegment hp edgeClass.val.val).edges}

/-- The entire literal original-bond carrier is exactly its actual
parent-free original-label subcarrier, with explicit inverse membership. -/
def newlyAffectedBondFreeEquiv (edgeClass : (NewlyAffectedClass data wf selection childSelection)) :
    OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) ≃
      NewlyAffectedFreeBondCarrier data wf selection childSelection edgeClass :=
  Equiv.ofBijective (fun bond =>
    ⟨newlyAffectedBondOutput data wf selection childSelection edgeClass bond, by
      rw [newlyAffectedBondOutput_original]
      exact ⟨bond.val.property, (mem_bondsInSegment _ bond.val).mp bond.property⟩⟩) (by
    constructor
    · intro first second same
      have labels := congrArg (fun entry :
        NewlyAffectedFreeBondCarrier data wf selection childSelection edgeClass =>
          (outputOriginalStar data wf selection true entry.val).val) same
      simp only [newlyAffectedBondOutput_original] at labels
      exact Subtype.ext (Subtype.ext labels)
    · intro edge
      let bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) :=
        ⟨⟨(outputOriginalStar data wf selection true edge.val).val, edge.property.1⟩,
          (mem_bondsInSegment _ _).mpr edge.property.2⟩
      refine ⟨bond, Subtype.ext ?_⟩
      apply (outputStarOriginalSubtypeEquiv data wf selection true).injective
      apply Subtype.ext
      apply Subtype.ext
      exact newlyAffectedBondOutput_original data wf selection childSelection edgeClass bond)

/-- The chart's forward coordinate retains the literal original edge. -/
theorem newlyAffectedBondFreeEquiv_readback (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (outputOriginalStar data wf selection true
      (newlyAffectedBondFreeEquiv data wf selection childSelection edgeClass bond).val).val =
        bond.val.val :=
  newlyAffectedBondOutput_original data wf selection childSelection edgeClass bond

/-- The SAME original union source coordinate is read by the actual
first-free phase chart, before any measure or diagonal is imposed. -/
theorem newlyAffected_union_phase_readback (d : ℕ)
    (block : OriginalUnionStarSource.UnionPhaseBlocks hp selection (originalChildSelection data wf selection childSelection) d)
    (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (generalCutOutputPhaseMeasurableEquiv data wf selection d
      (OriginalUnionStarSource.starReader hp selection (originalChildSelection data wf selection childSelection) d block)).1
      (newlyAffectedBondOutput data wf selection childSelection edgeClass bond) =
      block.2 edgeClass.val bond := by
  have sourceLabel : outputOriginalStar data wf selection true
      (newlyAffectedBondOutput data wf selection childSelection edgeClass bond) =
      OriginalUnionStarSource.starBlockEquiv hp selection (originalChildSelection data wf selection childSelection) (Sum.inr ⟨edgeClass.val, bond⟩) := by
    apply Subtype.ext
    exact newlyAffectedBondOutput_original data wf selection childSelection edgeClass bond
  calc
    _ = OriginalUnionStarSource.starReader hp selection (originalChildSelection data wf selection childSelection) d block
        (outputOriginalStar data wf selection true
          (newlyAffectedBondOutput data wf selection childSelection edgeClass bond)) :=
      generalCutOutputRealAssociatedMeasurableEquiv_free_phase data wf selection d
        (OriginalUnionStarSource.starReader hp selection (originalChildSelection data wf selection childSelection) d block, fun _ => 0)
        (newlyAffectedBondOutput data wf selection childSelection edgeClass bond)
    _ = _ := by rw [sourceLabel, OriginalUnionStarSource.starReader_block]; rfl

end

end Boltzmann.Molecule.ActualNestedUnionClassAllocation
