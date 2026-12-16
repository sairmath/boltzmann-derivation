module

public import Boltzmann.Estimates.Prop1217ActualOriginalForestUpShapes
public import Boltzmann.Estimates.Prop1217ActualLinkedSegmentsGoodStep

/-!
# Actual retained forest UP produces good pieces from its original links

Choose one complete original tally by actual fixed-output execution and
literal replay. Its source-derived first-cut shapes discharge the link
argument for EVERY pair of retained linked original bottom segments on
that same tally. The physical Reduction 1 remains explicit; the source
link-pair set, variables, algorithm and original Four budget are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem bottom_segment_nonempty
    {M : RawIncidence} (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd) :
    (M.segmentAtoms e.val).Nonempty := by
  obtain ⟨_, empty | ⟨p, member, _⟩⟩ := (M.isBottomEnd_iff e.val).mp e.property
  · exact False.elim (nonempty empty)
  · have edge : M.portEdge p = e.val := (M.mem_portsOfEdge e.val p).mp member
    exact ⟨M.portAtom p, edge ▸ M.portAtom_mem_segmentAtoms p⟩

/-- Original retained geometry constructs one complete tally on which
every retained pair of distinct linked bottom segments yields a good step.
The first-cut shapes and link witnesses are conclusions of this execution. -/
theorem q1217_exists_actual_forest_linked_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.incidence.IsFull) (hbond : data.incidence.BondOrientationWellFormed)
    (S : Finset data.incidence.Atom) (forest : data.incidence.IsForestIn hbond S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S S)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ H : Finset data.incidence.Atom, H ⊆ S →
      ∀ B : Finset data.incidence.Atom, B ⊆ H →
        data.incidence.PieceIsThirtyThreeA H B → data.incidence.IsGoodPiece H B D) :
    ∃ T : data.incidence.proposition1217Tally, T.start = S ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ first second : data.incidence.BottomEnd, first ≠ second →
        data.incidence.edgeForm first.val ≠ .emptyEnd →
        data.incidence.edgeForm second.val ≠ .emptyEnd →
        data.incidence.SegmentIntact S first.val → data.incidence.SegmentIntact S second.val →
        Sym2.mk first second ∈ data.links.linkPairFinset →
        ∃ sa ∈ T.steps,
          data.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData D data.links) T) ∧
          (sa.2 ∩ (data.incidence.segmentAtoms first.val ∪
            data.incidence.segmentAtoms second.val)).Nonempty := by
  let M := data.incidence
  obtain ⟨T, start, noB, no44, budget, shapes, firstShapes⟩ :=
    q1217_exists_original_forest_up_segment_tally data wf regular noTwo full hbond S forest sourceNoTop
  refine ⟨T, start, noB, no44, budget, shapes, ?_⟩
  intro first second different firstNonempty secondNonempty firstIntact secondIntact linked
  have separate : ¬ M.SameMaximalOvSegment first.val second.val := by
    intro same
    apply different
    apply wf.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm.injective
    exact M.lineOfEdge_eq_of_sameMaximalOvSegment same
  apply q1217_actual_linked_segments_good_step wf.linePathWellFormed wf.parentAcyclic
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D data.links T first.val second.val
    (bottom_segment_nonempty first firstNonempty) (bottom_segment_nonempty second secondNonempty)
    (by rwa [start]) (by rwa [start]) separate
    ((q1217_linksEdges_bottom_iff wf.linePathWellFormed data.links first second).mpr linked)
  · intro sa member e selected intact hit
    rcases Finset.mem_insert.mp selected with equal | equal
    · subst e
      exact firstShapes sa member first firstNonempty intact hit
    · have same := Finset.mem_singleton.mp equal
      subst e
      exact firstShapes sa member second secondNonempty intact hit
  · intro H inside B inH pair
    apply reductionOne H (by rwa [← start]) B inH pair

end Boltzmann.HardSphere
