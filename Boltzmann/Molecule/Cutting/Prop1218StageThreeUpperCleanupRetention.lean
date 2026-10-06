module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupTerminal
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupStructure
public import Boltzmann.Molecule.Cutting.Prop1218PostCutComponents

/-!
# Actual good-connection retention through terminal upper cleanup

One call to the terminal cleanup producer supplies the actual removed
list, its free-cut partition and the original run. Its complete result is
retained as the first conjunct, including the exact singleton steps, their
`{2}` shapes, zero Four count and lower segment intactness equivalence.

That proved equivalence preserves lower structure and transports the
original ov-properness to the actual terminal lower layer. Every old good
UD edge has a lower endpoint on its original intact segment, so that same
segment survives the cleanup. The resulting lower degrees supply the
existing retention and surviving-bond component interpretation. Thus all
original good edges remain good and their finite count cannot decrease.
No post-cut canonical, lower no-bottom, survival or numerical retention
certificate is assumed. SELECT loss and the later source wrapper remain
separate from this producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Produce one terminal upper cleanup while preserving its whole preceding
contract and the same cuts and run. The actual lower layer remains proper,
and every old good edge remains good through surviving lower bonds. -/
theorem proposition1218_upperDegreeTwo_cleanup_exists_retaining
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {hbond : M.BondOrientationWellFormed}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      let W := U.afterFreeCut cuts.toFinset
      (M.Section15MaintrDegreeTwoRun U.upper U.state cuts W.state ∧
      cuts.Nodup ∧
      W.lower = U.lower ∧ W.upper = U.upper \ cuts.toFinset ∧
      M.NoCTopFixedEndIn W.state W.upper ∧
      (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ M.Parent a b) ∧
      (∀ a ∈ W.upper, M.degreeIn W.state a ≠ 2) ∧
      R.start = U.state ∧ R.remaining = W.state ∧
      R.steps = M.proposition1218DegreeTwoSteps U.state cuts ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧ R.fourCount = 0 ∧
      (∀ (e : M.Edge) (q : M.Atom), q ∈ U.lower → q ∈ M.segmentAtoms e →
        (M.SegmentIntact W.state e ↔ M.SegmentIntact U.state e))) ∧
      M.proposition1218StageThreeOvProper hbond W.state W.lower ∧
      M.proposition1218GoodUDConnections U ⊆ M.proposition1218GoodUDConnections W ∧
      (∀ e ∈ M.proposition1218GoodUDConnections U,
        M.proposition1218PostCutGoodUDConnection W e) ∧
      (M.proposition1218GoodUDConnections U).card ≤
        (M.proposition1218GoodUDConnections W).card := by
  classical
  obtain ⟨cuts, R, old⟩ :=
    proposition1218_upperDegreeTwo_cleanup_exists
      hpath hacyclic hreg htop hbottom U hno noTop
  let W := U.afterFreeCut cuts.toFinset
  have lower : W.lower = U.lower := old.2.2.1
  have segments : ∀ (e : M.Edge) (q : M.Atom), q ∈ U.lower →
      q ∈ M.segmentAtoms e →
      (M.SegmentIntact W.state e ↔ M.SegmentIntact U.state e) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, segments⟩ := old
    exact segments
  have preserved := p1218_lower_structure_of_intact_iff segments
  have properAfter : M.proposition1218StageThreeOvProper hbond W.state W.lower := by
    rw [lower]
    exact preserved.2.2.2 hbond proper
  have lowerDegree : ∀ q ∈ W.lower, 3 ≤ M.degreeIn W.state q := by
    intro q hq
    have degree := properAfter.2.1 q hq
    omega
  have survive (e : M.Edge) (member : e ∈ M.proposition1218GoodUDConnections U) :
      M.proposition1217IsGoodUDConnection W e := by
    have good : M.proposition1217IsGoodUDConnection U e :=
      (Finset.mem_filter.mp member).2
    obtain ⟨intact, u, _, b, hb, ends⟩ := good.1
    have afterIntact : M.SegmentIntact W.state e :=
      (segments e b hb (p1218_endpoints_mem_segmentAtoms ends).2).mpr intact
    exact proposition1218_goodUDConnection_of_intact_cut hpath hreg htop hbottom
      Finset.sdiff_subset rfl rfl lowerDegree good afterIntact
  have retained : M.proposition1218GoodUDConnections U ⊆
      M.proposition1218GoodUDConnections W := by
    intro e member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, survive e member⟩
  refine ⟨cuts, R, old, properAfter, retained, ?_, Finset.card_le_card retained⟩
  intro e member
  exact proposition1218_postCutGoodUDConnection_of_good
    hpath htop hbottom lowerDegree (survive e member)

end Boltzmann.Molecule.RawIncidence
