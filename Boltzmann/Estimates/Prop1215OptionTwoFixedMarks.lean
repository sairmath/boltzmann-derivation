module

public import Boltzmann.Estimates.Prop1215OptionTwoFixedDegrees
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedUDGeometry

/-!
# One degree-three atom per actual fixed-output component

The retained paths avoid the unique broken segment node in the original
lower incidence forest. Two marked atoms on that segment cannot reconnect.
Literal actual-output degrees and surviving bonds transport this separation
to the genuinely constructed fixed molecule, even when it is disconnected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

variable {M : RawIncidence}

private theorem surviving_avoids_segment
    {U : M.proposition1217UD} {S : Finset M.Atom} (inside : S ⊆ U.state)
    {e : M.Edge} (broken : ¬ M.SegmentIntact S e) {x y : M.AtomIn U.lower}
    (path : M.PostCutSameComponentWithin S U.lower x y) :
    ((M.proposition1218BoundaryIncidenceGraph U).induce
      ({Sum.inr (M.maximalOvSegmentOf e)} : Set (M.AtomIn U.lower ⊕ M.MaximalOvSegment))ᶜ).Reachable
        ⟨Sum.inl x, by simp⟩ ⟨Sum.inl y, by simp⟩ := by
  classical
  let G := M.proposition1218BoundaryIncidenceGraph U
  let cut : Set (M.AtomIn U.lower ⊕ M.MaximalOvSegment) := {Sum.inr (M.maximalOvSegmentOf e)}
  let atom (a : M.AtomIn U.lower) : {v : M.AtomIn U.lower ⊕ M.MaximalOvSegment // v ∉ cut} :=
    ⟨Sum.inl a, by simp [cut]⟩
  change (G.induce cutᶜ).Reachable (atom x) (atom y)
  induction path with
  | rel u v adjacent =>
      obtain ⟨f, intact, via⟩ := adjacent
      have atoms : u.val ∈ M.segmentAtoms f ∧ v.val ∈ M.segmentAtoms f := by
        rcases via with forward | backward
        · exact M.r106_mem_segmentAtoms_of_parentVia forward
        · exact (M.r106_mem_segmentAtoms_of_parentVia backward).symm
      have outside : Sum.inr (M.maximalOvSegmentOf f) ∉ cut := by
        intro member
        have same := (p1218_boundary_segmentOf_eq f e).mp
          (Sum.inr.inj (Set.mem_singleton_iff.mp member))
        exact broken ((M.segmentIntact_congr S same).mp intact)
      let segment : {v : M.AtomIn U.lower ⊕ M.MaximalOvSegment // v ∉ cut} :=
        ⟨Sum.inr (M.maximalOvSegmentOf f), outside⟩
      have first : (G.induce cutᶜ).Adj (atom u) segment := ⟨f, rfl, intact.mono inside, atoms.1⟩
      have last : (G.induce cutᶜ).Adj segment (atom v) := ⟨f, rfl, intact.mono inside, atoms.2⟩
      exact first.reachable.trans last.reachable
  | refl u => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first last => exact first.trans last

/-- Distinct atoms of the unique incoming boundary segment lie in
different actual retained components of the source forest. -/
theorem q1215_unique_boundary_fixed_marks_separated
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (forest : M.IsForestIn hbond A) (e : M.BondEdge)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (incoming : hbond.childAtom e ∈ A)
    {a b : M.AtomIn A} (aSegment : a.val ∈ M.segmentAtoms e.val)
    (bSegment : b.val ∈ M.segmentAtoms e.val)
    (same : M.PostCutSameComponentWithin A A a b) : a = b := by
  classical
  let U : M.proposition1217UD := ⟨Finset.univ, Aᶜ, A,
    by ext a; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; exact (em (a ∈ A)).symm,
    Finset.disjoint_left.mpr (fun _ outside inside => (Finset.mem_compl.mp outside) inside)⟩
  have member : e ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
    rw [boundary]
    exact Finset.mem_singleton_self e
  have parentOutside : hbond.parentAtom e ∉ A := by
    rcases ((M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) e).mp member).1 with
      forward | backward
    · exact False.elim ((Finset.mem_sdiff.mp forward.2).2 incoming)
    · exact (Finset.mem_sdiff.mp backward.1).2
  have broken : ¬ M.SegmentIntact A e.val := fun intact =>
    parentOutside (intact (M.r106_mem_segmentAtoms_of_parentVia (hbond.parentVia_endpoints e)).1)
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro x hx y hy parent
    obtain ⟨f, parentEq, childEq⟩ := (hbond.parent_iff_exists_bondEdge x y).mp parent
    have crossing : f ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) f).mpr
      rw [← parentEq, ← childEq]
      exact ⟨Or.inl ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hy⟩⟩,
        M.segmentIntact_univ _⟩
    have equal : f = e := Finset.mem_singleton.mp (boundary ▸ crossing)
    exact (Finset.mem_compl.mp hy) (childEq.symm ▸ (equal.symm ▸ incoming))
  let cut : Set (M.AtomIn U.lower ⊕ M.MaximalOvSegment) := {Sum.inr (M.maximalOvSegmentOf e.val)}
  have first : (M.proposition1218BoundaryIncidenceGraph U).Adj
      (Sum.inl a) (Sum.inr (M.maximalOvSegmentOf e.val)) :=
    ⟨e.val, rfl, M.segmentIntact_univ _, aSegment⟩
  have last : (M.proposition1218BoundaryIncidenceGraph U).Adj
      (Sum.inl b) (Sum.inr (M.maximalOvSegmentOf e.val)) :=
    ⟨e.val, rfl, M.segmentIntact_univ _, bSegment⟩
  have crossing := Boltzmann.Combinatorics.p1218_forest_crossing_unique
    (M.proposition1218BoundaryIncidenceGraph U)
    (p1218_boundary_incidenceGraph_isAcyclic path noTwo hbond forest noReverse) cut
    (by simp [cut] : Sum.inl a ∉ cut) (by simp [cut] : Sum.inl b ∉ cut)
    (Set.mem_singleton _) (Set.mem_singleton _)
    (surviving_avoids_segment (U := U) (Finset.subset_univ A) broken same)
    (SimpleGraph.Reachable.refl _) first last
  exact Sum.inl.inj crossing.1

/-- The actual fixed output of a full incoming one-boundary forest is
a forest with degrees three or four and at most one Three mark in each
of its actual connected components. The output may be disconnected. -/
theorem q1215_option2_actual_fixed_forest_marks
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (full : data.incidence.r106IsFullIn Finset.univ A)
    (forest : data.incidence.IsForestIn hbond A) (e : data.incidence.BondEdge)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (incoming : hbond.childAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    let native := (generalCutOutputData_wellFormed data wf Aᶜ false).linePathWellFormed.bondOrientation
    fixed.incidence.IsForestIn native Finset.univ ∧
      (∀ a, fixed.incidence.degreeIn Finset.univ a = 3 ∨ fixed.incidence.degreeIn Finset.univ a = 4) ∧
      (∀ a b : fixed.incidence.AtomIn Finset.univ,
        fixed.incidence.SameBondComponentWithin Finset.univ a b →
        fixed.incidence.degreeIn Finset.univ a.val = 3 →
        fixed.incidence.degreeIn Finset.univ b.val = 3 → a = b) := by
  classical
  intro fixed native
  let F := fixed.incidence
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ false
  have retained (a : F.Atom) : (atoms a).val ∈ A := by simpa using (atoms a).property
  have degree (a : F.Atom) : F.degreeIn Finset.univ a = data.incidence.degreeIn A (atoms a).val := by
    have law := p1218_actual_fixed_degree_sdiff data wf regular A ∅ a (Finset.notMem_empty _)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  have sourceDegrees := q1215_unique_boundary_fixed_degrees wf.linePathWellFormed wf.parentAcyclic
    regular hbond A full e boundary
  have nativeForest := p1218_actual_fixed_forest data wf regular hbond A A forest
  change F.IsForestIn native (Finset.univ.filter (fun a => (atoms a).val ∈ A)) at nativeForest
  have whole : (Finset.univ.filter (fun a : F.Atom => (atoms a).val ∈ A)) = Finset.univ := by
    exact Finset.eq_univ_of_forall (fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _, retained a⟩)
  rw [whole] at nativeForest
  refine ⟨nativeForest, fun a => (degree a).symm ▸ (sourceDegrees _ (retained a)).1, ?_⟩
  have decodePath {a b : F.AtomIn Finset.univ} (chain : F.SameBondComponentWithin Finset.univ a b) :
      data.incidence.PostCutSameComponentWithin A A
        ⟨(atoms a.val).val, retained a.val⟩ ⟨(atoms b.val).val, retained b.val⟩ := by
    induction chain with
    | rel a b adjacent =>
        apply Relation.EqvGen.rel
        rcases adjacent with forward | backward
        · obtain ⟨f, intact, via⟩ :=
            (p1218_actual_fixed_parent_intact_iff data wf regular hbond A a.val b.val).mp forward
          exact ⟨f, intact, Or.inl via⟩
        · obtain ⟨f, intact, via⟩ :=
            (p1218_actual_fixed_parent_intact_iff data wf regular hbond A b.val a.val).mp backward
          exact ⟨f, intact, Or.inr via⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  intro a b same threeA threeB
  have equal := q1215_unique_boundary_fixed_marks_separated wf.linePathWellFormed noTwo hbond A forest e
    boundary incoming ((sourceDegrees _ (retained a.val)).2.mp ((degree a.val).symm.trans threeA))
    ((sourceDegrees _ (retained b.val)).2.mp ((degree b.val).symm.trans threeB)) (decodePath same)
  have sourceEqual : (atoms a.val).val = (atoms b.val).val :=
    congrArg (fun x : data.incidence.AtomIn A => x.val) equal
  exact Subtype.ext (atoms.injective (Subtype.ext sourceEqual))

end Boltzmann.HardSphere
