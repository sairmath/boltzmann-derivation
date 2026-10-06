module

public import Boltzmann.Molecule.Cutting.ToyLineTraversalPieceIncidence

/-!
# Original traversal pieces for an arbitrary actual trajectory

The source particle's own discontinuities are exactly the original atoms
of its original line traversal. Consequently each consecutive original
event gap has continuous velocity, even if other particles collide there.
The supplied free-flight law for a preconnected set with continuous own
velocity gives the actual gap seed. Original admissibility supplies the
participating collisions. Original endpoint regularity and actual global
piece window coverage then yield the native maximal-piece equivalence.

This theorem does not specialize to a sorted trajectory or to one block of
an appended trajectory. It does not assume an output equivalence, expected
piece count, free-flight gap certificate, or oriented incidence conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

open Boltzmann.HardSphere
open scoped NNReal

/-- Original local trajectory properties and the original per-particle
event classification construct the actual original edge/global-piece
equivalence, together with every original port's oriented collision touch.
The full global piece carriers and their actual physical particle are kept. -/
theorem toy_exists_edgePieceEquiv_of_trajectory
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (line : M.Line) {start : M.Atom}
    (walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).val start
      (hpath.lineEnds.topEndOf line).val) (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line)
    {d N : ℕ} (gamma : RawTrajectory d N) (epsilon : ℝ)
    (horizon : ℝ≥0) (particle : Fin N) (atomTime : M.Atom → ℝ≥0)
    (hparent : ∀ parent child, M.Parent parent child → atomTime child < atomTime parent)
    (hwindow : ∀ atom ∈ walk.atoms, 0 < atomTime atom ∧ atomTime atom < horizon)
    (hadmissible : AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    (hEvents : ∀ time ∈ Set.Icc 0 horizon,
      VelocityDiscontinuousAt gamma particle time ↔ ∃ atom ∈ walk.atoms, time = atomTime atom)
    (hownFlight : ∀ times : Set ℝ≥0, IsPreconnected times →
      (∀ time ∈ times, VelocityContinuousAt gamma particle time) →
      ParticleFreeFlightOn gamma particle times)
    (hposition : Continuous (trajectoryPosition gamma particle))
    (hleft : ∀ time, VelocityLeftContinuousAt gamma particle time)
    (hzeroVelocity : VelocityContinuousAt gamma particle 0)
    (hpieceWindow : ∀ piece : MaximalTrajectoryLinearPiece gamma horizon,
      piece.1.particle = particle → (piece.1.times ∩ Set.Icc 0 horizon).Nonempty) :
    ∃ correspondence : {edge : M.Edge // M.lineOfEdge edge = line} ≃
        {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = particle},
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
        (event : CollisionOccurrenceOn epsilon gamma horizon),
        event.time = atomTime (M.portAtom port) →
        (correspondence ⟨M.portEdge port, howner⟩).1.1.TouchesCollisionOnSide
          (M.portSide port) event := by
  let cuts := walk.toyEventCuts atomTime horizon
  have hcuts : StrictMono cuts := walk.toyEventCuts_strictMono atomTime horizon hparent hwindow
  have hcutWindow (index : Fin (walk.atoms.length + 2)) : cuts index ∈ Set.Icc 0 horizon := by
    refine ⟨zero_le, ?_⟩
    simpa only [cuts, walk.toyEventCuts_last] using hcuts.monotone (Fin.le_last index)
  have hgapFlight (index : Fin (walk.atoms.length + 1)) :
      ParticleFreeFlightOn gamma particle (Set.Ioo (cuts index.castSucc) (cuts index.succ)) := by
    apply hownFlight _ isPreconnected_Ioo
    intro time htime
    by_contra hjump
    have htimeWindow : time ∈ Set.Icc 0 horizon :=
      ⟨zero_le, htime.2.le.trans (hcutWindow index.succ).2⟩
    obtain ⟨atom, hmem, hevent⟩ := (hEvents time htimeWindow).mp hjump
    obtain ⟨atomIndex, hread⟩ := List.mem_iff_get.mp hmem
    have heventCut : time = cuts atomIndex.succ.castSucc := by
      dsimp only [cuts]
      rw [walk.toyEventCuts_atom, hread]
      exact hevent
    have hbefore := hcuts.lt_iff_lt.mp (heventCut ▸ htime.1)
    have hafter := hcuts.lt_iff_lt.mp (heventCut ▸ htime.2)
    have hbeforeValue : index.val < atomIndex.val + 1 := hbefore
    have hafterValue : atomIndex.val + 1 < index.val + 1 := hafter
    omega
  have hcollision (index : Fin (walk.atoms.length + 2))
      (hpositive : 0 < index.val) (hnotLast : index.val < walk.atoms.length + 1) :
      ParticleParticipatesInCollisionAt epsilon gamma (cuts index) particle := by
    apply (hadmissible.toy_participates_iff_discontinuous (hcutWindow index) particle).mpr
    apply (hEvents (cuts index) (hcutWindow index)).mpr
    let atomIndex : Fin walk.atoms.length := ⟨index.val - 1, by omega⟩
    have hindex : atomIndex.succ.castSucc = index := Fin.ext (by dsimp [atomIndex]; omega)
    refine ⟨walk.atoms.get atomIndex, List.get_mem _ atomIndex, ?_⟩
    rw [← hindex]
    exact walk.toyEventCuts_atom atomTime horizon atomIndex
  obtain ⟨pieces, hopen, hclosed, hzero⟩ :=
    toy_exists_maximalPieceEquiv_of_ordered_cuts gamma epsilon horizon particle cuts hcuts
      (walk.toyEventCuts_zero atomTime horizon) (walk.toyEventCuts_last atomTime horizon)
      hgapFlight (fun _ => hposition.continuousAt) (fun _ => hleft _)
      hposition.continuousAt hzeroVelocity hcollision hpieceWindow
  let edges := walk.toyGapEdgeEquiv hnodup hcoverage
  let correspondence := edges.symm.trans pieces
  have hcorrespondenceOpen (index : Fin (walk.atoms.length + 1)) :
      Set.Ioo (walk.toyEventCuts atomTime horizon index.castSucc)
        (walk.toyEventCuts atomTime horizon index.succ) ⊆
        (correspondence (walk.toyGapEdgeEquiv hnodup hcoverage index)).1.1.times := by
    simpa only [correspondence, edges, Equiv.trans_apply, Equiv.symm_apply_apply]
      using hopen index
  refine ⟨correspondence, hcorrespondenceOpen, ?_, ?_, ?_⟩
  · intro index
    simpa only [correspondence, edges, Equiv.trans_apply, Equiv.symm_apply_apply]
      using hclosed index
  · simpa only [correspondence, edges, Equiv.trans_apply, Equiv.symm_apply_apply] using hzero
  · intro port howner event htime
    have hmem : M.portAtom port ∈ walk.atoms := by
      apply List.mem_toFinset.mp
      apply M.atomsOnLine_subset_traversal_atoms hpath line walk hcoverage
      exact (M.mem_atomsOnLine _ _).mpr ⟨port, rfl, howner⟩
    have hparticipates : ParticleParticipatesInCollisionAt epsilon gamma event.time particle := by
      apply (hadmissible.toy_participates_iff_discontinuous event.time_mem_window particle).mpr
      exact (hEvents event.time event.time_mem_window).mpr ⟨M.portAtom port, hmem, htime⟩
    exact walk.toy_piece_touchesCollisionOnSide hpath hnodup hcoverage horizon particle
      atomTime hparent hwindow correspondence hcorrespondenceOpen port howner hmem event htime
      hparticipates

end Boltzmann.Molecule.RawIncidence.LineTraversal
