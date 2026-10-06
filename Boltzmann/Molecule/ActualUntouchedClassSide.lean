module

public import Boltzmann.Molecule.ActualBothChildNewClass
public import Boltzmann.Molecule.ActualNestedConsumedMask
public import Boltzmann.Molecule.OCreationDeletedClusters

/-!
# A tracked unaffected original bond class follows one actual child

This is the untouched step of selected-spine induction. The caller names
an actual original maximal class, a genuine bond in its canonical carrier,
and the fact that this cut does not affect that class. All its original
bonds are then assigned to one derived actual output side. Their literal
output bonds retain the original STAR labels and one native maximal class.
The actual output segment atoms read exactly the original segment atoms.

No future child selection or newly-affected witness is required. Existing
newly-affected ALL-bond equivalences remain unchanged. This file supplies
the minimum same-side bond family and atom test for the recursive step;
it does not assert arbitrary-owner coverage or a source measure identity.
Unrelated empty-edge components and supplied fixed carriers are unchanged.
Uncompiled scratch; root owns the sole compiler and promotion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUntouchedClassSide

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open ActualCutStarVectorSplit ActualNestedConsumedMask

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wf selection side)

private theorem bond_class (edgeClass : (M).MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
    (M).maximalOvSegmentOf bond.val.val = edgeClass := by
  apply ((M).existsUnique_maximalOvSegment bond.val.val).unique
    ((M).mem_maximalOvSegmentOf bond.val.val)
  rw [← canonicalOriginalSegment_edges hp edgeClass]
  exact List.mem_toFinset.mpr ((mem_bondsInSegment _ bond.val).mp bond.property)

private def untouchedBond (edgeClass : (M).MaximalOvSegment)
    (unaffected : ¬ OriginalClassAffected hp selection edgeClass)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
    UntouchedOriginalEdge hp selection :=
  ⟨bond.val.val, fun affected => unaffected
    ((bond_class data wf edgeClass bond) ▸ affected.2)⟩

private def namedBond (edgeClass : (M).MaximalOvSegment)
    (unaffected : ¬ OriginalClassAffected hp selection edgeClass)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) : (Whole).Edge :=
  generalCutEdgeNaming hp ha selection
    (Sum.inl (untouchedBond data wf selection edgeClass unaffected bond))

private theorem namedBond_port (edgeClass : (M).MaximalOvSegment)
    (unaffected : ¬ OriginalClassAffected hp selection edgeClass)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
    (Whole).portEdge ((hp).bondOrientation.portOnSide bond.val .bottom) =
      namedBond data wf selection edgeClass unaffected bond :=
  (generalCutRaw_untouched_fiber hp ha selection
    (untouchedBond data wf selection edgeClass unaffected bond) _).mpr
      ((hp).bondOrientation.portEdge_portOnSide bond.val .bottom)

private theorem namedBond_same (edgeClass : (M).MaximalOvSegment)
    (unaffected : ¬ OriginalClassAffected hp selection edgeClass)
    (first second : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
    (Whole).SameMaximalOvSegment
      (namedBond data wf selection edgeClass unaffected first)
      (namedBond data wf selection edgeClass unaffected second) := by
  rw [← namedBond_port data wf selection edgeClass unaffected first,
    ← namedBond_port data wf selection edgeClass unaffected second]
  have unaffectedPort : ¬ OriginalClassAffected hp selection
      ((M).maximalOvSegmentOf
        ((M).portEdge ((hp).bondOrientation.portOnSide first.val .bottom))) := by
    rw [(hp).bondOrientation.portEdge_portOnSide, bond_class data wf edgeClass first]
    exact unaffected
  apply (cut_sameClass_iff hp ha selection _ _ unaffectedPort).mpr
  rw [(hp).bondOrientation.portEdge_portOnSide,
    (hp).bondOrientation.portEdge_portOnSide]
  exact (M).sameMaximalOvSegment_trans
    ((M).sameMaximalOvSegment_symm
      ((canonicalOriginalSegment hp edgeClass).sameMaximalOvSegment_firstEdge_of_mem
        ((mem_bondsInSegment _ first.val).mp first.property)))
    ((canonicalOriginalSegment hp edgeClass).sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment _ second.val).mp second.property))

/-- Every canonical bond of a tracked unaffected class follows the same
derived actual child, retaining its literal original STAR, its native class,
and the exact original atom membership test needed by the next cut. -/
theorem unaffected_bond_class_output
    (edgeClass : (M).MaximalOvSegment)
    (unaffected : ¬ OriginalClassAffected hp selection edgeClass)
    (root : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
    ∃ (side : Bool)
      (output : OriginalBond (canonicalOriginalSegment hp edgeClass) → (Out side).BondEdge),
      (∀ bond, outputOriginalStar data wf selection side
          ⟨(output bond).val, ((Out side).mem_starEdges _).mpr (Or.inl (output bond).property)⟩ =
        ⟨bond.val.val, ((M).mem_starEdges _).mpr (Or.inl bond.val.property)⟩) ∧
      Function.Injective output ∧
      (∀ bond, (Out side).SameMaximalOvSegment (output root).val (output bond).val) ∧
      (∀ atom : (Out side).Atom,
        atom ∈ (Out side).segmentAtoms (output root).val ↔
          (generalCutOutputAtomEquiv data wf selection side atom).val ∈
            (M).segmentAtoms root.val.val) := by
  let whole := namedBond data wf selection edgeClass unaffected
  let side := decide (GeneralCutEdgeFree data wf selection (whole root))
  have allocation (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
      decide (GeneralCutEdgeFree data wf selection (whole bond)) = side := by
    have same := namedBond_same data wf selection edgeClass unaffected bond root
    have component : (Whole).SameMoleculeComponent (whole bond) (whole root) :=
      same.sameDeletedCluster.sameMoleculeComponent
    rw [generalCutEdgeFree_iff_of_sameComponent data wf selection component]
  let r := generalCutOutputRealization data wf selection side
  let retained (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
      ComponentRestrictionEdge (generalCutData data wf selection)
        (generalCutOutputComponents data wf selection side) :=
    ⟨whole bond, (generalCutOutput_edge_mem_iff data wf selection side _).mpr (allocation bond)⟩
  have form (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
      (Out side).edgeForm (r.edgeEquiv (retained bond)) = .bond := by
    rw [r.edgeForm_map]
    change (generalCutRaw hp ha selection).edgeForm
      (generalCutEdgeNaming hp ha selection
        (Sum.inl (untouchedBond data wf selection edgeClass unaffected bond))) = .bond
    rw [generalCutRaw_untouched_edgeForm]
    exact bond.val.property
  let output (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) : (Out side).BondEdge :=
    ⟨r.edgeEquiv (retained bond), form bond⟩
  have label (bond : OriginalBond (canonicalOriginalSegment hp edgeClass)) :
      outputOriginalStar data wf selection side
          ⟨(output bond).val, ((Out side).mem_starEdges _).mpr (Or.inl (output bond).property)⟩ =
        ⟨bond.val.val, ((M).mem_starEdges _).mpr (Or.inl bond.val.property)⟩ := by
    have nonfixed : (M).edgeForm bond.val.val ≠ .nonemptyEnd .fixed := by
      rw [bond.val.property]
      intro impossible
      cases impossible
    let wholeStar := generalCutStarNamedEquiv hp ha selection
      ⟨Sum.inl (untouchedBond data wf selection edgeClass unaffected bond), nonfixed⟩
    have decoded : (generalCutOutputEdgeEquiv data wf selection side (output bond).val).val =
        wholeStar.val := by
      rw [generalCutOutputEdgeEquiv_val]
      change (r.edgeEquiv.symm (r.edgeEquiv (retained bond))).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    have wholeLabel : outputOriginalStar data wf selection side
          ⟨(output bond).val, ((Out side).mem_starEdges _).mpr (Or.inl (output bond).property)⟩ =
        generalCutStarEdgeEquiv hp ha selection wholeStar := by
      have readback (chosenSide : Bool) (star : Definition73StarEdge (Out chosenSide))
          (read : (generalCutOutputEdgeEquiv data wf selection chosenSide star.val).val =
            wholeStar.val) :
          outputOriginalStar data wf selection chosenSide star =
            generalCutStarEdgeEquiv hp ha selection wholeStar := by
        cases chosenSide <;> apply congrArg (generalCutStarEdgeEquiv hp ha selection) <;>
          apply Subtype.ext <;> exact read
      exact readback side _ decoded
    rw [wholeLabel]
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_untouched hp ha selection
      (untouchedBond data wf selection edgeClass unaffected bond) nonfixed
  refine ⟨side, output, label, ?_, ?_, ?_⟩
  · intro first second equal
    apply Subtype.ext
    apply Subtype.ext
    have original := congrArg
      (fun bond : (Out side).BondEdge =>
        (outputOriginalStar data wf selection side
          ⟨bond.val, ((Out side).mem_starEdges _).mpr (Or.inl bond.property)⟩).val) equal
    exact ((congrArg Subtype.val (label first)).symm.trans original).trans
      (congrArg Subtype.val (label second))
  · intro bond
    exact r.sameMaximalOvSegment_map (retained root).property (retained bond).property
      (namedBond_same data wf selection edgeClass unaffected root bond)
  · intro atom
    rw [restriction_segmentAtoms r]
    change (r.atomEquiv.symm atom).val ∈
      (Whole).segmentAtoms (r.edgeEquiv.symm (r.edgeEquiv (retained root))).val ↔ _
    rw [Equiv.symm_apply_apply]
    change (r.atomEquiv.symm atom).val ∈ (Whole).segmentAtoms
      (namedBond data wf selection edgeClass unaffected root) ↔ _
    rw [← namedBond_port data wf selection edgeClass unaffected root]
    change (r.atomEquiv.symm atom).val ∈ (generalCutIncidence hp ha selection).segmentAtoms
      ((generalCutIncidence hp ha selection).portEdge
        ((hp).bondOrientation.portOnSide root.val .bottom)) ↔ _
    rw [cut_segmentAtoms hp ha selection ((hp).bondOrientation.portOnSide root.val .bottom) (by
        rw [(hp).bondOrientation.portEdge_portOnSide, bond_class data wf edgeClass root]
        exact unaffected), (hp).bondOrientation.portEdge_portOnSide]
    rfl

end

end Boltzmann.Molecule.ActualUntouchedClassSide
