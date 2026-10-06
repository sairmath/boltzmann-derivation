module

public import Boltzmann.Molecule.Cutting.Prop1218SelectedCutVisibility
public import Boltzmann.Molecule.Definition83GeneralCutComponents
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# No two distinct ov-segments after the actual general cut

On selected atoms, original same-segment connectivity lifts through the
actual cut. A nonselected atom on a segment with another atom has a live
bond port; the affected-bond selection theorem forces that original class
to be untouched. Thus actual cutting preserves the original NoTwo property.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath GeneralCutSelection
open MoleculeData.GeneralCutComponents

variable {M : RawIncidence}

/-- The actual whole general-cut incidence inherits the original NoTwo
property, including its nonselected fixed atoms. -/
theorem p1218_generalCut_noTwoOvSegments
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (A : Finset M.Atom) :
    (generalCutIncidence hpath hacyclic A).NoTwoOvSegments := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  have path : N.LinePathWellFormed := generalCutIncidence_linePathWellFormed hpath hacyclic A
  have acyclic : N.ParentAcyclic := generalCutIncidence_parentAcyclic hpath hacyclic A
  have reflect_member (p : M.Port) {a : M.Atom}
      (member : a ∈ N.segmentAtoms (N.portEdge p)) :
      a ∈ M.segmentAtoms (M.portEdge p) := by
    obtain ⟨q, owner, same⟩ := (N.mem_segmentAtoms _ a).mp member
    have classes := ActualCutClassReflection.originalClass_eq_of_same hpath hacyclic A same
    rw [ActualCutClassReflection.originalClass_port,
      ActualCutClassReflection.originalClass_port] at classes
    exact (M.mem_segmentAtoms _ a).mpr ⟨q, owner,
      (M.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val classes)⟩
  have unaffected (p : M.Port) {b : M.Atom}
      (notSelected : M.portAtom p ∉ A)
      (member : b ∈ N.segmentAtoms (N.portEdge p)) (different : b ≠ M.portAtom p) :
      ¬ OriginalClassAffected hpath A (M.maximalOvSegmentOf (M.portEdge p)) := by
    obtain ⟨r, rOwner, same, sees⟩ : ∃ r : N.Port,
        N.portAtom r = N.portAtom p ∧
        N.SameMaximalOvSegment (N.portEdge p) (N.portEdge r) ∧ N.SeesAtom r b := by
      cases side : N.portSide p with
      | bottom =>
          rcases N.seesAtom_or_serial_of_bottom path side member different with sees |
            ⟨r, owner, _, same, sees⟩
          · exact ⟨p, rfl, N.sameMaximalOvSegment_refl _, sees⟩
          · exact ⟨r, owner, same, sees⟩
      | top =>
          rcases N.seesAtom_or_serial_of_top path acyclic side member different with sees |
            ⟨r, owner, _, same, sees⟩
          · exact ⟨p, rfl, N.sameMaximalOvSegment_refl _, sees⟩
          · exact ⟨r, owner, same, sees⟩
    have currentBond : N.edgeForm (N.portEdge r) = .bond :=
      N.edgeForm_eq_bond_of_seesAtom path sees
    have oldBond : M.edgeForm (M.portEdge r) = .bond := by
      by_contra nonbond
      have inherited := generalCutRaw_inherited_portForm hpath hacyclic A r nonbond
      exact nonbond (inherited.symm.trans currentBond)
    intro affected
    have classes := ActualCutClassReflection.originalClass_eq_of_same hpath hacyclic A same
    rw [ActualCutClassReflection.originalClass_port,
      ActualCutClassReflection.originalClass_port] at classes
    have affectedR : OriginalClassAffected hpath A
        (M.maximalOvSegmentOf (M.portEdge r)) := classes ▸ affected
    let block : AffectedOriginalPortBlocks hpath A :=
      ⟨⟨M.maximalOvSegmentOf (M.portEdge r), affectedR⟩,
        affectedPortInCanonicalSegment hpath A r ⟨oldBond, affectedR⟩⟩
    have incident := generalCutRaw_portEdge_affected hpath hacyclic A block
    have namedBond : (generalCutRaw hpath hacyclic A).edgeForm
        (generalCutEdgeNaming hpath hacyclic A
          (Sum.inr ⟨block.1, affectedClassPortEdge hpath hacyclic A block.1 block.2⟩)) = .bond := by
      rw [← incident]
      exact currentBond
    have chosen := generalCutRaw_affected_bond_port_selected hpath hacyclic A
      block.1 (affectedClassPortEdge hpath hacyclic A block.1 block.2) namedBond r incident
    change M.portAtom r = M.portAtom p at rOwner
    exact notSelected (rOwner ▸ chosen)
  intro a b different e f aE bE aF bF
  obtain ⟨p, pOwner, eP⟩ := (N.mem_segmentAtoms e a).mp aE
  obtain ⟨q, qOwner, fQ⟩ := (N.mem_segmentAtoms f a).mp aF
  have aP : a ∈ N.segmentAtoms (N.portEdge p) := by rwa [← N.segmentAtoms_congr eP]
  have bP : b ∈ N.segmentAtoms (N.portEdge p) := by rwa [← N.segmentAtoms_congr eP]
  have aQ : a ∈ N.segmentAtoms (N.portEdge q) := by rwa [← N.segmentAtoms_congr fQ]
  have bQ : b ∈ N.segmentAtoms (N.portEdge q) := by rwa [← N.segmentAtoms_congr fQ]
  have oldSame := noTwo a b different (M.portEdge p) (M.portEdge q)
    (reflect_member p aP) (reflect_member p bP) (reflect_member q aQ) (reflect_member q bQ)
  have newSame : N.SameMaximalOvSegment (N.portEdge p) (N.portEdge q) := by
    by_cases chosen : a ∈ A
    · exact p1218_selectedCut_sameMaximalOvSegment hpath hacyclic A oldSame
        (pOwner ▸ chosen) (qOwner ▸ chosen)
    · have untouched := unaffected p (by change N.portAtom p ∉ A; rwa [pOwner]) bP
        (by change b ≠ N.portAtom p; rw [pOwner]; exact Ne.symm different)
      exact (ActualNestedConsumedMask.cut_sameClass_iff hpath hacyclic A p q untouched).mpr oldSame
  exact N.sameMaximalOvSegment_trans eP
    (N.sameMaximalOvSegment_trans newSame (N.sameMaximalOvSegment_symm fQ))

private theorem restriction_noTwo {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (noTwo : source.incidence.NoTwoOvSegments) : target.incidence.NoTwoOvSegments := by
  have reflect_member (e : target.incidence.Edge) (a : target.incidence.Atom)
      (member : a ∈ target.incidence.segmentAtoms e) :
      (R.atomEquiv.symm a).val ∈ source.incidence.segmentAtoms (R.edgeEquiv.symm e).val := by
    obtain ⟨p, pOwner, same⟩ := (target.incidence.mem_segmentAtoms e a).mp member
    let p0 := R.portEquiv.symm p
    have originalOwner : source.incidence.portAtom p0.val = (R.atomEquiv.symm a).val := by
      change p0.atom.val = (R.atomEquiv.symm a).val
      apply congrArg Subtype.val
      apply R.atomEquiv.injective
      rw [← R.portAtom_map, Equiv.apply_symm_apply]
      simpa only [p0, Equiv.apply_symm_apply] using pOwner
    have originalEdge : (R.edgeEquiv.symm (target.incidence.portEdge p)).val =
        source.incidence.portEdge p0.val := by
      change (R.edgeEquiv.symm (target.incidence.portEdge p)).val = p0.edge.val
      apply congrArg Subtype.val
      apply R.edgeEquiv.injective
      rw [Equiv.apply_symm_apply, ← R.portEdge_map]
      simp only [p0, Equiv.apply_symm_apply]
    have sourceSame := R.sameMaximalOvSegment_reflect same
    rw [originalEdge] at sourceSame
    exact (source.incidence.mem_segmentAtoms _ _).mpr ⟨p0.val, originalOwner, sourceSame⟩
  intro a b different e f aE bE aF bF
  have oldDifferent : (R.atomEquiv.symm a).val ≠ (R.atomEquiv.symm b).val := by
    intro equal
    exact different (R.atomEquiv.symm.injective (Subtype.ext equal))
  have oldSame := noTwo _ _ oldDifferent (R.edgeEquiv.symm e).val (R.edgeEquiv.symm f).val
    (reflect_member e a aE) (reflect_member e b bE)
    (reflect_member f a aF) (reflect_member f b bF)
  have mapped := R.sameMaximalOvSegment_map
    (R.edgeEquiv.symm e).property (R.edgeEquiv.symm f).property oldSame
  change target.incidence.SameMaximalOvSegment
    (R.edgeEquiv (R.edgeEquiv.symm e)) (R.edgeEquiv (R.edgeEquiv.symm f)) at mapped
  simpa only [Equiv.apply_symm_apply] using mapped

/-- Either actual standalone output inherits NoTwo from the original
molecule. The complete-component restriction and all of its carrier laws
are constructed internally. -/
theorem p1218_actual_output_noTwoOvSegments
    (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (generalCutOutputData data wf A side).incidence.NoTwoOvSegments :=
  restriction_noTwo (generalCutOutputRealization data wf A side)
    (p1218_generalCut_noTwoOvSegments wf.linePathWellFormed wf.parentAcyclic noTwo A)

end Boltzmann.Molecule.RawIncidence
