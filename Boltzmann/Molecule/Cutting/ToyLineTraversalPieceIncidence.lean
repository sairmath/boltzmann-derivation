module

public import Boltzmann.Molecule.Cutting.ToySortedLineTraversalPieces

/-!
# Actual traversal ports touch their original collision pieces on the correct side

An original port on a given line is located by its actual atom-list index.
The line-path serial uniqueness theorem identifies its original edge as the
lower or upper edge of that transition. The corresponding open gap then
gives the required incoming or outgoing closure germ of the same global
maximal piece. No piece carrier is truncated or replaced.

The final sorted constructor derives participation from the original local
admissibility and original per-particle jump classification. Its hypotheses
do not assume the resulting oriented incidence statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

open Boltzmann.HardSphere
open scoped NNReal

/-- The actual port at an original atom index is precisely the lower or
upper original traversal edge selected by that port's original side. -/
theorem toy_portEdge_at_atomIndex {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line)
    (index : Fin walk.atoms.length) (port : M.Port)
    (hatom : M.portAtom port = walk.atoms.get index)
    (howner : M.lineOfEdge (M.portEdge port) = line) :
    M.portEdge port = match M.portSide port with
      | .bottom => (walk.toyGapEdgeEquiv hnodup hcoverage index.castSucc).val
      | .top => (walk.toyGapEdgeEquiv hnodup hcoverage index.succ).val := by
  have hserial : M.SerialAt (walk.atoms.get index)
      (walk.toyGapEdgeEquiv hnodup hcoverage index.castSucc).val
      (walk.toyGapEdgeEquiv hnodup hcoverage index.succ).val := by
    exact walk.toy_serialAt_get index
  have hlowerOwner := (walk.toyGapEdgeEquiv hnodup hcoverage index.castSucc).property
  cases hside : M.portSide port with
  | bottom =>
      have hport : port ∈ M.bottomPortsAt (walk.atoms.get index) :=
        (M.mem_bottomPortsAt _ _).mpr ⟨hatom, hside⟩
      obtain ⟨upper, hsource⟩ := hpath.exists_serialAt_portEdge hport
      exact (M.serialAt_edges_eq_of_same_atom_line hpath howner hlowerOwner hsource hserial).1
  | top =>
      have hport : M.EdgeAtAtomOnSide (walk.atoms.get index) .top (M.portEdge port) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hatom, hside, rfl⟩
      obtain ⟨lower, hsource⟩ := hpath.exists_serialAt_of_top_incidence hport
      exact (M.serialAt_edges_eq_of_same_atom_line hpath
        (hsource.2.2.trans howner) hlowerOwner hsource hserial).2

/-- The actual gap inclusion for an original edge/piece correspondence
implies its oriented collision incidence at any actual port of this walk.
The event time and particle participation remain literal source inputs. -/
theorem toy_piece_touchesCollisionOnSide {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line)
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (horizon : ℝ≥0) (particle : Fin N) (atomTime : M.Atom → ℝ≥0)
    (hparent : ∀ parent child, M.Parent parent child → atomTime child < atomTime parent)
    (hwindow : ∀ atom ∈ walk.atoms, 0 < atomTime atom ∧ atomTime atom < horizon)
    (correspondence : {edge : M.Edge // M.lineOfEdge edge = line} ≃
      {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = particle})
    (hopen : ∀ index : Fin (walk.atoms.length + 1),
      Set.Ioo (walk.toyEventCuts atomTime horizon index.castSucc)
        (walk.toyEventCuts atomTime horizon index.succ) ⊆
        (correspondence (walk.toyGapEdgeEquiv hnodup hcoverage index)).1.1.times)
    (port : M.Port) (howner : M.lineOfEdge (M.portEdge port) = line)
    (hmem : M.portAtom port ∈ walk.atoms)
    (event : CollisionOccurrenceOn epsilon gamma horizon)
    (htime : event.time = atomTime (M.portAtom port))
    (hparticipates : ParticleParticipatesInCollisionAt epsilon gamma event.time particle) :
    (correspondence ⟨M.portEdge port, howner⟩).1.1.TouchesCollisionOnSide
      (M.portSide port) event := by
  obtain ⟨index, hread⟩ := List.mem_iff_get.mp hmem
  have htimeRead : event.time = atomTime (walk.atoms.get index) :=
    htime.trans (congrArg atomTime hread.symm)
  have hedge := walk.toy_portEdge_at_atomIndex hpath hnodup hcoverage
    index port hread.symm howner
  refine ⟨?_, ?_⟩
  · cases hside : M.portSide port with
    | bottom =>
        have hedgeEq : (⟨M.portEdge port, howner⟩ : {edge : M.Edge // M.lineOfEdge edge = line}) =
            walk.toyGapEdgeEquiv hnodup hcoverage index.castSucc := by
          apply Subtype.ext
          simpa only [hside] using hedge
        rw [hedgeEq]
        apply Or.inl
        have hgap := (walk.toyEventCuts_gap atomTime horizon hparent hwindow index.castSucc).1
        have hright : walk.toyEventCuts atomTime horizon index.castSucc.succ = event.time :=
          (walk.toyEventCuts_serialAt atomTime horizon index).2.1.trans htimeRead.symm
        apply closure_mono (show
          Set.Ioo (walk.toyEventCuts atomTime horizon index.castSucc.castSucc)
            (walk.toyEventCuts atomTime horizon index.castSucc.succ) ⊆
            (correspondence (walk.toyGapEdgeEquiv hnodup hcoverage index.castSucc)).1.1.times ∩
              Set.Iio event.time from fun _ ht => ⟨hopen index.castSucc ht, hright ▸ ht.2⟩)
        rw [closure_Ioo hgap.ne, ← hright]
        exact ⟨hgap.le, le_rfl⟩
    | top =>
        have hedgeEq : (⟨M.portEdge port, howner⟩ : {edge : M.Edge // M.lineOfEdge edge = line}) =
            walk.toyGapEdgeEquiv hnodup hcoverage index.succ := by
          apply Subtype.ext
          simpa only [hside] using hedge
        rw [hedgeEq]
        have hgap := (walk.toyEventCuts_gap atomTime horizon hparent hwindow index.succ).1
        have hleft : walk.toyEventCuts atomTime horizon index.succ.castSucc = event.time :=
          (walk.toyEventCuts_atom atomTime horizon index).trans htimeRead.symm
        apply closure_mono (show
          Set.Ioo (walk.toyEventCuts atomTime horizon index.succ.castSucc)
            (walk.toyEventCuts atomTime horizon index.succ.succ) ⊆
            (correspondence (walk.toyGapEdgeEquiv hnodup hcoverage index.succ)).1.1.times ∩
              Set.Ioi event.time from fun _ ht => ⟨hopen index.succ ht, hleft ▸ ht.1⟩)
        rw [closure_Ioo hgap.ne, ← hleft]
        exact ⟨le_rfl, hgap.le⟩
  · rw [(correspondence ⟨M.portEdge port, howner⟩).property]
    exact hparticipates

/-- The actual sorted edge/piece equivalence preserves every original
port's oriented collision incidence. Selected-end path completeness locates
the atom; the original jump classification and admissibility derive its
particle's collision participation. No incidence certificate is supplied. -/
theorem toy_sorted_exists_edgePieceEquiv_with_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (line : M.Line) {start : M.Atom}
    (walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).val start
      (hpath.lineEnds.topEndOf line).val) (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line)
    {d N : ℕ} (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (horizon : ℝ≥0) (particle : Fin N)
    (atomTime : M.Atom → ℝ≥0)
    (hparent : ∀ parent child, M.Parent parent child → atomTime child < atomTime parent)
    (hwindow : ∀ atom ∈ walk.atoms, 0 < atomTime atom ∧ atomTime atom < horizon)
    (hnoZero : (0 : ℝ) ∉ toyAffineCrossingTimes X V)
    (hnoHorizon : (horizon : ℝ) ∉ toyAffineCrossingTimes X V)
    (hadmissible : AdmissibleTrajectoryOn epsilon
      (toySortedRodTrajectory direction epsilon X V) (Set.Icc 0 horizon))
    (hEvents : ∀ time ∈ Set.Icc 0 horizon,
      VelocityDiscontinuousAt (toySortedRodTrajectory direction epsilon X V) particle time ↔
        ∃ atom ∈ walk.atoms, time = atomTime atom) :
    ∃ correspondence : {edge : M.Edge // M.lineOfEdge edge = line} ≃
        {piece : MaximalTrajectoryLinearPiece
          (toySortedRodTrajectory direction epsilon X V) horizon // piece.1.particle = particle},
      (∀ index : Fin (walk.atoms.length + 1),
        Set.Ioo (walk.toyEventCuts atomTime horizon index.castSucc)
          (walk.toyEventCuts atomTime horizon index.succ) ⊆
          (correspondence (walk.toyGapEdgeEquiv hnodup hcoverage index)).1.1.times) ∧
      (∀ index : Fin (walk.atoms.length + 1),
        Set.Ioc (walk.toyEventCuts atomTime horizon index.castSucc)
          (walk.toyEventCuts atomTime horizon index.succ) ⊆
          (correspondence (walk.toyGapEdgeEquiv hnodup hcoverage index)).1.1.times) ∧
      (0 : ℝ≥0) ∈ (correspondence (walk.toyGapEdgeEquiv hnodup hcoverage 0)).1.1.times ∧
      ∀ (port : M.Port) (howner : M.lineOfEdge (M.portEdge port) = line)
        (event : CollisionOccurrenceOn epsilon
          (toySortedRodTrajectory direction epsilon X V) horizon),
        event.time = atomTime (M.portAtom port) →
        (correspondence ⟨M.portEdge port, howner⟩).1.1.TouchesCollisionOnSide
          (M.portSide port) event := by
  obtain ⟨correspondence, hopen, hclosed, hzero⟩ :=
    walk.toy_sorted_exists_edgePieceEquiv hnodup hcoverage direction hunit epsilon hepsilon
      X V hV horizon particle atomTime hparent hwindow hnoZero hnoHorizon hadmissible hEvents
  refine ⟨correspondence, hopen, hclosed, hzero, ?_⟩
  intro port howner event htime
  have hmem : M.portAtom port ∈ walk.atoms := by
    apply List.mem_toFinset.mp
    apply M.atomsOnLine_subset_traversal_atoms hpath line walk hcoverage
    exact (M.mem_atomsOnLine _ _).mpr ⟨port, rfl, howner⟩
  have hparticipates : ParticleParticipatesInCollisionAt epsilon
      (toySortedRodTrajectory direction epsilon X V) event.time particle := by
    apply (hadmissible.toy_participates_iff_discontinuous event.time_mem_window particle).mpr
    exact (hEvents event.time event.time_mem_window).mpr ⟨M.portAtom port, hmem, htime⟩
  exact walk.toy_piece_touchesCollisionOnSide hpath hnodup hcoverage horizon particle
    atomTime hparent hwindow correspondence hopen port howner hmem event htime hparticipates

end Boltzmann.Molecule.RawIncidence.LineTraversal
