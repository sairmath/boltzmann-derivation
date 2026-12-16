module

public import Boltzmann.Molecule.ActualDeletedFreeEdgeEquiv
public import Boltzmann.Molecule.Definition812GeneralCutOutputCarriers

/-!
# Actual full selection after deleting one original O atom

Selecting precisely the retained original atoms makes the target selection
literally universal. The universal general cut has no affected class: its
whole edge naming and its free-output restriction therefore decode to the
original incidence, with exact edge forms and bottom ends, including fixed
and empty ends. No linked-molecule isomorphism is needed or asserted.

The already proved deletion/free-edge square then gives the actual source
free edges plus BOTH possible empty replacements as the whole target edge
carrier. Restricting this last sum to bottom ends still needs its old-summand
bottom-incidence law; no product source or normal-{3} singleton is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFullSelection

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutArity
open RawIncidence.OvSegment.GeneralCutLinePath
open ActualDeletedCutAtomPortEquiv ActualDeletedFreeEdgeEquiv

noncomputable section

/-- Every target atom has an actual retained preimage, so the transported
complement of the deleted atom is the whole target atom carrier. -/
theorem targetSelection_erase_site_eq_univ {source target : MoleculeData}
    (deletion : ODeletion source target) :
    targetSelection deletion (Finset.univ.erase deletion.site.atom) = Finset.univ := by
  classical
  ext atom
  simp only [targetSelection, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true, iff_true]
  exact (deletion.atomEquiv.symm atom).property

private theorem no_affected_univ {M : RawIncidence} (path : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) :
    ¬ OriginalClassAffected path Finset.univ edgeClass := by
  rintro ⟨_, atom, _, outside⟩
  exact outside (Finset.mem_univ atom)

private def eraseTrueSubtype {α : Type*} (p : α → Prop) (all : ∀ value, p value) :
    {value : α // p value} ≃ α where
  toFun := Subtype.val
  invFun value := ⟨value, all value⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def allSelectedCarrierEquiv (data : MoleculeData) (wf : data.WellFormed) :
    GeneralCutEdgeCarrier wf.linePathWellFormed wf.parentAcyclic Finset.univ ≃
      data.incidence.Edge where
  toFun
    | Sum.inl edge => edge.val
    | Sum.inr block => False.elim (no_affected_univ wf.linePathWellFormed
        block.1.val block.1.property)
  invFun edge := Sum.inl ⟨edge, fun affected =>
    no_affected_univ wf.linePathWellFormed _ affected.2⟩
  left_inv := by
    rintro (edge | block)
    · rfl
    · exact False.elim (no_affected_univ wf.linePathWellFormed
        block.1.val block.1.property)
  right_inv _ := rfl

private def allSelectedWholeEdgeEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutData data wf Finset.univ).incidence.Edge ≃ data.incidence.Edge :=
  (generalCutEdgeEquiv wf.linePathWellFormed wf.parentAcyclic Finset.univ).trans
    (allSelectedCarrierEquiv data wf)

private theorem allSelectedWholeEdgeEquiv_form (data : MoleculeData)
    (wf : data.WellFormed)
    (edge : (generalCutData data wf Finset.univ).incidence.Edge) :
    data.incidence.edgeForm (allSelectedWholeEdgeEquiv data wf edge) =
      (generalCutData data wf Finset.univ).incidence.edgeForm edge := by
  obtain ⟨original, rfl⟩ := (allSelectedWholeEdgeEquiv data wf).symm.surjective edge
  rw [Equiv.apply_symm_apply]
  exact (generalCutRaw_untouched_edgeForm wf.linePathWellFormed wf.parentAcyclic
    Finset.univ ⟨original, fun affected =>
      no_affected_univ wf.linePathWellFormed _ affected.2⟩).symm

private theorem allSelectedWholeEdgeEquiv_bottom (data : MoleculeData)
    (wf : data.WellFormed)
    (edge : (generalCutData data wf Finset.univ).incidence.Edge) :
    (generalCutData data wf Finset.univ).incidence.IsBottomEnd edge ↔
      data.incidence.IsBottomEnd (allSelectedWholeEdgeEquiv data wf edge) := by
  obtain ⟨original, rfl⟩ := (allSelectedWholeEdgeEquiv data wf).symm.surjective edge
  rw [Equiv.apply_symm_apply]
  change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic Finset.univ).IsBottomEnd
      (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic Finset.univ
        (Sum.inl ⟨original, fun affected =>
          no_affected_univ wf.linePathWellFormed _ affected.2⟩)) ↔
    data.incidence.IsBottomEnd original
  rw [RawIncidence.isBottomEnd_iff, RawIncidence.isBottomEnd_iff,
    RawIncidence.mem_endEdges, RawIncidence.mem_endEdges,
    generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports]
  rfl

private theorem free_univ (data : MoleculeData) (wf : data.WellFormed)
    (edge : (generalCutData data wf Finset.univ).incidence.Edge) :
    GeneralCutEdgeFree data wf Finset.univ edge := by
  intro port _
  exact Finset.mem_univ (data.incidence.portAtom port)

/-- The all-selected free output has precisely the original actual edges:
affected blocks are impossible, and every whole-cut component is allocated
free. This does not choose a new source measure or erase empty components. -/
def allSelectedFreeEdgeEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf Finset.univ true).incidence.Edge ≃ data.incidence.Edge :=
  (generalCutOutputEdgeEquiv data wf Finset.univ true).trans
    ((eraseTrueSubtype (fun edge => decide (GeneralCutEdgeFree data wf Finset.univ edge) = true)
      (fun edge => decide_eq_true (free_univ data wf edge))).trans
        (allSelectedWholeEdgeEquiv data wf))

/-- The actual all-selected decoder preserves the complete edge form,
not merely bond/nonbond cardinality. -/
theorem allSelectedFreeEdgeEquiv_form (data : MoleculeData) (wf : data.WellFormed)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge) :
    data.incidence.edgeForm (allSelectedFreeEdgeEquiv data wf edge) =
      (generalCutOutputData data wf Finset.univ true).incidence.edgeForm edge :=
  (allSelectedWholeEdgeEquiv_form data wf
    (generalCutOutputEdgeEquiv data wf Finset.univ true edge).val).trans
      (generalCutOutputEdgeEquiv_edgeForm data wf Finset.univ true edge)

/-- Bottom membership is reflected through the SAME actual edge decoder.
The canonical restriction supplies its true side/port relation; empty edges
remain bottom ends instead of requiring an incident port. -/
theorem allSelectedFreeEdgeEquiv_bottom (data : MoleculeData) (wf : data.WellFormed)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge) :
    (generalCutOutputData data wf Finset.univ true).incidence.IsBottomEnd edge ↔
      data.incidence.IsBottomEnd (allSelectedFreeEdgeEquiv data wf edge) := by
  have restricted := ComponentRestrictionConstruction.isBottomEnd_naming_iff
    (generalCutData_wellFormed data wf Finset.univ)
    (generalCutOutputComponents data wf Finset.univ true)
    ((componentRestrictionEdgeNaming (generalCutData data wf Finset.univ)
      (generalCutOutputComponents data wf Finset.univ true)).symm edge)
  rw [Equiv.apply_symm_apply] at restricted
  exact restricted.trans (allSelectedWholeEdgeEquiv_bottom data wf
    (generalCutOutputEdgeEquiv data wf Finset.univ true edge).val)

/-- Exact original bottom-end carrier, suitable for scalar-one Pi reindexing.
No link, fixed-top, regularity or source-law assumption is supplied. -/
def allSelectedFreeBottomEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf Finset.univ true).incidence.BottomEnd ≃
      data.incidence.BottomEnd :=
  (allSelectedFreeEdgeEquiv data wf).subtypeEquiv
    (fun edge => allSelectedFreeEdgeEquiv_bottom data wf edge)

/-- Bottom phases use exactly the all-edge decoder already constructed. -/
theorem allSelectedFreeBottomEquiv_edge (data : MoleculeData) (wf : data.WellFormed)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.BottomEnd) :
    (allSelectedFreeBottomEquiv data wf edge).val =
      allSelectedFreeEdgeEquiv data wf edge.val := rfl

/-- Deleting the unique omitted atom identifies the actual old free-output
edges PLUS the literal empty replacement summand with the WHOLE target edge
carrier. Neither possible replacement nor any old empty edge is removed. -/
def deletedFullFreeEdgeEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) :
    (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence.Edge ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} ≃ target.incidence.Edge := by
  let reduced := deletedFreeCutEdgeEquiv deletion
    (Finset.univ.erase deletion.site.atom) (Finset.notMem_erase _ _)
  have identify :
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion (Finset.univ.erase deletion.site.atom)) true).incidence.Edge ≃
        target.incidence.Edge := by
    rw [targetSelection_erase_site_eq_univ]
    exact allSelectedFreeEdgeEquiv target deletion.targetWellFormed
  exact reduced.trans identify

end

end Boltzmann.Molecule.ActualDeletedFullSelection
