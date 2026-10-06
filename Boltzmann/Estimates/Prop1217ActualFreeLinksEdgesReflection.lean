module

public import Boltzmann.Estimates.Prop1217ActualOutputOriginalLink
public import Boltzmann.Molecule.ActualCutClassReflection
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.Cutting.Definition94

/-!
# Actual free links retain their literal original port meaning

Decode the actual internal link through the whole-cut component restriction.
Its bottom pair is the embedded pair of the same original raw link. Actual
same-segment connectivity reflects to the original classes of the literal
ports, including affected classes. No physical initial-link reader or
goodness certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.GeneralCutInheritedEnds

/-- A link between actual free-output port variables is the same original
link between their literal original port variables. -/
theorem q1217_actual_free_linksEdges_to_source
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∀ p q : F.incidence.Port,
      LinksEdges F.links (F.incidence.portEdge p) (F.incidence.portEdge q) →
      LinksEdges data.links (data.incidence.portEdge (ports p).val)
        (data.incidence.portEdge (ports q).val) := by
  intro F ports p q linked
  let M := data.incidence
  let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A
  let R := generalCutOutputRealization data wf A true
  let embed := generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A
  have portDecode (r : F.incidence.Port) :
      (R.edgeEquiv.symm (F.incidence.portEdge r)).val = N.portEdge (ports r).val := by
    have mapped := R.portEdge_map (R.portEquiv.symm r)
    rw [R.portEquiv.apply_symm_apply] at mapped
    exact (congrArg (fun e => (R.edgeEquiv.symm e).val) mapped).trans
      (congrArg Subtype.val (R.edgeEquiv.symm_apply_apply (R.portEquiv.symm r).edge))
  have bottomDecode (b : F.incidence.BottomEnd) :
      (R.edgeEquiv.symm b.val).val = (R.bottomEndEquiv.symm b).val.val := by
    have mapped := R.bottomEndEquiv_edge (R.bottomEndEquiv.symm b)
    rw [Equiv.apply_symm_apply] at mapped
    have decoded := congrArg (fun e => (R.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using decoded
  have inheritedClass (b : M.BottomEnd) :
      ActualCutClassReflection.originalClass wf.linePathWellFormed wf.parentAcyclic A
        (embed b).val = M.maximalOvSegmentOf b.val := by
    change ActualCutClassReflection.originalClass wf.linePathWellFormed wf.parentAcyclic A
      (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic A
        (Sum.inl (generalCutEndUntouched wf.linePathWellFormed A
          ⟨b.val, ((M.isBottomEnd_iff b.val).mp b.property).1⟩))) = _
    rw [ActualCutClassReflection.originalClass_named]
    rfl
  have sameOriginal (r : F.incidence.Port) (b : F.incidence.BottomEnd)
      (old : M.BottomEnd)
      (same : F.incidence.SameMaximalOvSegment (F.incidence.portEdge r) b.val)
      (read : (R.bottomEndEquiv.symm b).val = embed old) :
      M.SameMaximalOvSegment (M.portEdge (ports r).val) old.val := by
    have whole := R.sameMaximalOvSegment_reflect same
    rw [portDecode r, bottomDecode b, read] at whole
    have classes := ActualCutClassReflection.originalClass_eq_of_same
      wf.linePathWellFormed wf.parentAcyclic A whole
    rw [ActualCutClassReflection.originalClass_port, inheritedClass] at classes
    exact (M.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val classes)
  obtain ⟨b, c, link, hb, hc, ends, sameB, sameC⟩ := linked
  let first : F.incidence.BottomEnd := ⟨b, hb⟩
  let second : F.incidence.BottomEnd := ⟨c, hc⟩
  let oldLink := q1217_actual_output_original_link data wf A true link
  obtain ⟨oldFirst, oldSecond, oldPair⟩ :
      ∃ x y : M.BottomEnd, data.links.linkEnds oldLink = Sym2.mk x y := by
    induction h : data.links.linkEnds oldLink using Sym2.inductionOn with
    | hf x y => exact ⟨x, y, rfl⟩
  have pairs := q1217_actual_output_original_link_pair data wf A true link
  rw [ends, Sym2.map_mk, oldPair, Sym2.map_mk] at pairs
  rcases Sym2.eq_iff.mp pairs with aligned | swapped
  · exact ⟨oldFirst.val, oldSecond.val, oldLink, oldFirst.property, oldSecond.property,
      oldPair, sameOriginal p first oldFirst sameB aligned.1,
      sameOriginal q second oldSecond sameC aligned.2⟩
  · exact ⟨oldSecond.val, oldFirst.val, oldLink, oldSecond.property, oldFirst.property,
      oldPair.trans Sym2.eq_swap, sameOriginal p first oldSecond sameB swapped.1,
      sameOriginal q second oldFirst sameC swapped.2⟩

end Boltzmann.HardSphere
