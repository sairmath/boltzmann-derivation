module

public import Boltzmann.Molecule.Cutting.ToyLineTraversalEventCuts
public import Boltzmann.Molecule.Cutting.ToySortedOrderedPieces

/-!
# Actual traversal edges and original sorted maximal pieces

An original traversal's edge list is read at precisely its original gap
index. The length identity proves only index bounds. The reverse edge map
uses the original list's `idxOf`, through the existing noduplicate-list
equivalence. Actual atom membership turns the supplied per-particle event
classification into the original event-cut classification, and the proved
sorted-piece theorem supplies all physical maximal pieces of this rank.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

open Boltzmann.HardSphere
open scoped NNReal

/-- Consecutive original atom-time gaps enumerate the actual edge-owner
fiber by reading the same natural index of the original edge list. The
inverse retains the actual original list index; no cardinality-selected
equivalence or replacement edge is used. -/
noncomputable def toyGapEdgeEquiv {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line) :
    Fin (walk.atoms.length + 1) ≃ {edge : M.Edge // M.lineOfEdge edge = line} where
  toFun index := walk.toyEdgeIndexEquiv hnodup hcoverage
    ⟨index.val, by have := walk.length_edges_eq_length_atoms_add_one; omega⟩
  invFun edge := ⟨(walk.toyEdgeIndexEquiv hnodup hcoverage |>.symm edge).val, by
    have hbound := (walk.toyEdgeIndexEquiv hnodup hcoverage |>.symm edge).isLt
    have := walk.length_edges_eq_length_atoms_add_one
    omega⟩
  left_inv index := by
    apply Fin.ext
    exact congrArg (fun original : Fin walk.edges.length => original.val)
      ((walk.toyEdgeIndexEquiv hnodup hcoverage).symm_apply_apply
        ⟨index.val, by have := walk.length_edges_eq_length_atoms_add_one; omega⟩)
  right_inv edge := (walk.toyEdgeIndexEquiv hnodup hcoverage).apply_symm_apply edge

/-- Forward gap enumeration reads the literal original edge at that same
index. The structural length identity is used only to justify the read. -/
@[simp] theorem toyGapEdgeEquiv_apply_val {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line)
    (index : Fin (walk.atoms.length + 1)) :
    (walk.toyGapEdgeEquiv hnodup hcoverage index).val =
      walk.edges.get ⟨index.val, by
        have := walk.length_edges_eq_length_atoms_add_one
        omega⟩ := rfl

/-- The inverse gap index is the original edge's actual `idxOf` in the
traversal list. It does not decode an arbitrary equal-sized carrier. -/
@[simp] theorem toyGapEdgeEquiv_symm_val {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line)
    (edge : {edge : M.Edge // M.lineOfEdge edge = line}) :
    ((walk.toyGapEdgeEquiv hnodup hcoverage).symm edge).val =
      walk.edges.idxOf edge.val := by
  classical
  rfl

/-- A complete original line traversal whose actual atoms classify this
sorted particle's jumps gives the actual edge-owner-fiber/maximal-piece
equivalence. Every original edge is sent through its actual list index and
keeps the specified physical particle. The resulting global piece contains
both its original open gap and incoming-closed gap; the first contains zero.
No expected piece or output count is an assumption. -/
theorem toy_sorted_exists_edgePieceEquiv
    {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hnodup : walk.edges.Nodup)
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
      (0 : ℝ≥0) ∈ (correspondence (walk.toyGapEdgeEquiv hnodup hcoverage 0)).1.1.times := by
  have hcuts := walk.toyEventCuts_strictMono atomTime horizon hparent hwindow
  have hCutEvents (time : ℝ≥0) (htime : time ∈ Set.Icc 0 horizon) :
      VelocityDiscontinuousAt (toySortedRodTrajectory direction epsilon X V) particle time ↔
        ∃ index : Fin (walk.atoms.length + 2),
          0 < index.val ∧ index.val < walk.atoms.length + 1 ∧
            time = walk.toyEventCuts atomTime horizon index := by
    constructor
    · intro hjump
      obtain ⟨atom, hmem, hevent⟩ := (hEvents time htime).mp hjump
      obtain ⟨index, hread⟩ := List.mem_iff_get.mp hmem
      refine ⟨index.succ.castSucc, by simp, by
        change index.val + 1 < walk.atoms.length + 1
        exact Nat.add_lt_add_right index.isLt 1, ?_⟩
      rw [walk.toyEventCuts_atom atomTime horizon index, hread]
      exact hevent
    · rintro ⟨index, hpositive, hlast, hevent⟩
      let atomIndex : Fin walk.atoms.length := ⟨index.val - 1, by omega⟩
      have hindex : atomIndex.succ.castSucc = index := Fin.ext (by dsimp [atomIndex]; omega)
      apply (hEvents time htime).mpr
      refine ⟨walk.atoms.get atomIndex, List.get_mem _ atomIndex, ?_⟩
      rw [← hindex, walk.toyEventCuts_atom atomTime horizon atomIndex] at hevent
      exact hevent
  obtain ⟨pieces, hopen, hclosed, hfirst⟩ :=
    toySortedRodTrajectory_exists_maximalPieceEquiv_of_ordered_events
      direction hunit epsilon hepsilon X V hV horizon particle
      (walk.toyEventCuts atomTime horizon) hcuts
      (walk.toyEventCuts_zero atomTime horizon) (walk.toyEventCuts_last atomTime horizon)
      hnoZero hnoHorizon hadmissible hCutEvents
  let edges := walk.toyGapEdgeEquiv hnodup hcoverage
  refine ⟨edges.symm.trans pieces, ?_, ?_, ?_⟩
  · intro index
    simpa only [edges, Equiv.trans_apply, Equiv.symm_apply_apply] using hopen index
  · intro index
    simpa only [edges, Equiv.trans_apply, Equiv.symm_apply_apply] using hclosed index
  · simpa only [edges, Equiv.trans_apply, Equiv.symm_apply_apply] using hfirst

end Boltzmann.Molecule.RawIncidence.LineTraversal
