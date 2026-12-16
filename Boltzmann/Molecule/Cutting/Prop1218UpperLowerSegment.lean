module

public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerNormalization
public import Boltzmann.Molecule.Cutting.Prop1218StageOneSource

/-!
# The actual lower segment affected by one upper cut

The source absence of upper two-connections identifies every intact
upper-to-lower segment at the chosen upper atom. In the original lower
incidence forest, deleting that upper atom removes this segment vertex.
Surviving lower paths cannot reconnect two distinct atoms of the segment.
This is the geometric source of MAINUD (3), case (a).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Absence of the literal source two-connections leaves at most one
intact maximal segment from a given upper atom to the lower carrier. -/
theorem p1218_upper_lower_segment_unique
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (noTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p q r : M.Atom} (hp : p ∈ U.upper) (hq : q ∈ U.lower) (hr : r ∈ U.lower)
    {e f : M.Edge} (he : M.SegmentIntact U.state e) (hf : M.SegmentIntact U.state f)
    (hpe : p ∈ M.segmentAtoms e) (hqe : q ∈ M.segmentAtoms e)
    (hpf : p ∈ M.segmentAtoms f) (hrf : r ∈ M.segmentAtoms f) :
    M.SameMaximalOvSegment e f := by
  classical
  obtain ⟨s, hs, sameE, intactS, seesQ⟩ :=
    p1218_bottomPort_to_lower_of_common_segment path noTwo noReverse hp hq he hpe hqe
  obtain ⟨t, ht, sameF, intactT, seesR⟩ :=
    p1218_bottomPort_to_lower_of_common_segment path noTwo noReverse hp hr hf hpf hrf
  have lines : M.lineOfEdge (M.portEdge s) = M.lineOfEdge (M.portEdge t) := by
    by_contra different
    have source := proposition1218_sourceUpperTwoConnection_of_general noTwo
      (U := U) ⟨hp, s, hs, t, ht, different, ⟨intactS, q, hq, seesQ⟩,
        ⟨intactT, r, hr, seesR⟩⟩
    have member : p ∈ M.proposition1218SourceUpperTwoConnections U :=
      Finset.mem_filter.mpr ⟨hp, source⟩
    rw [none] at member
    exact Finset.notMem_empty p member
  have sInfo := (M.mem_bottomPortsAt p s).mp hs
  have tInfo := (M.mem_bottomPortsAt p t).mp ht
  have ports : s = t := M.port_eq_of_same_atom_side_line path acyclic
    (sInfo.1.trans tInfo.1.symm) (sInfo.2.trans tInfo.2.symm) lines
  exact M.sameMaximalOvSegment_trans (ports ▸ sameE) (M.sameMaximalOvSegment_symm sameF)

private theorem remaining_avoids_segment
    {U : M.proposition1217UD} {p : M.Atom} {e : M.Edge}
    (hp : p ∈ M.segmentAtoms e) {x y : M.AtomIn U.lower}
    (path : M.PostCutSameComponentWithin (U.state \ {p}) U.lower x y) :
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
      have original : M.SegmentIntact U.state f := intact.mono Finset.sdiff_subset
      have atoms : u.1 ∈ M.segmentAtoms f ∧ v.1 ∈ M.segmentAtoms f := by
        rcases via with forward | backward
        · exact M.r106_mem_segmentAtoms_of_parentVia forward
        · exact (M.r106_mem_segmentAtoms_of_parentVia backward).symm
      have outside : Sum.inr (M.maximalOvSegmentOf f) ∉ cut := by
        intro member
        have label : M.maximalOvSegmentOf f = M.maximalOvSegmentOf e :=
          Sum.inr.inj (Set.mem_singleton_iff.mp member)
        have same := (p1218_boundary_segmentOf_eq f e).mp label
        have hpf : p ∈ M.segmentAtoms f := (M.segmentAtoms_congr same).symm ▸ hp
        exact (Finset.mem_sdiff.mp (intact hpf)).2 (Finset.mem_singleton_self p)
      let segment : {v : M.AtomIn U.lower ⊕ M.MaximalOvSegment // v ∉ cut} :=
        ⟨Sum.inr (M.maximalOvSegmentOf f), outside⟩
      have left : (G.induce cutᶜ).Adj (atom u) segment := ⟨f, rfl, original, atoms.1⟩
      have right : (G.induce cutᶜ).Adj segment (atom v) := ⟨f, rfl, original, atoms.2⟩
      exact left.reachable.trans right.reachable
  | refl u => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- After an actual upper singleton cut, two lower neighbours in the same
remaining lower component coincide. The source lower forest and unique
upper-to-lower segment prove this, without a boundary-injection premise. -/
theorem p1218_upper_single_lower_neighbours_separated
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p : M.Atom} (hp : p ∈ U.upper) {q r : M.AtomIn U.lower}
    (qNear : M.proposition1218OvAdjacentIn U.state q.val p)
    (rNear : M.proposition1218OvAdjacentIn U.state r.val p)
    (same : M.PostCutSameComponentWithin (U.state \ {p}) U.lower q r) : q = r := by
  classical
  obtain ⟨e, he, hqe, hpe⟩ := p1218_boundary_ovAdjacent_segment qNear
  obtain ⟨f, hf, hrf, hpf⟩ := p1218_boundary_ovAdjacent_segment rNear
  have equal := p1218_upper_lower_segment_unique path acyclic noTwo noReverse none
    hp q.property r.property he hf hpe hqe hpf hrf
  have hre : r.val ∈ M.segmentAtoms e := (M.segmentAtoms_congr equal).symm ▸ hrf
  let cut : Set (M.AtomIn U.lower ⊕ M.MaximalOvSegment) := {Sum.inr (M.maximalOvSegmentOf e)}
  have outsideQ : Sum.inl q ∉ cut := by simp [cut]
  have outsideR : Sum.inl r ∉ cut := by simp [cut]
  have inside : Sum.inr (M.maximalOvSegmentOf e) ∈ cut := Set.mem_singleton _
  have adjacentQ : (M.proposition1218BoundaryIncidenceGraph U).Adj
      (Sum.inl q) (Sum.inr (M.maximalOvSegmentOf e)) := ⟨e, rfl, he, hqe⟩
  have adjacentR : (M.proposition1218BoundaryIncidenceGraph U).Adj
      (Sum.inl r) (Sum.inr (M.maximalOvSegmentOf e)) := ⟨e, rfl, he, hre⟩
  have crossing := Boltzmann.Combinatorics.p1218_forest_crossing_unique
    (M.proposition1218BoundaryIncidenceGraph U)
    (p1218_boundary_incidenceGraph_isAcyclic path noTwo hbond forest noReverse) cut
    outsideQ outsideR inside inside (remaining_avoids_segment hpe same)
    (SimpleGraph.Reachable.refl _) adjacentQ adjacentR
  exact Sum.inl.inj crossing.1

end Boltzmann.Molecule.RawIncidence
