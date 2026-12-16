module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendPieces
public import Boltzmann.Molecule.Cutting.ToyTrajectoryTranslatePieces
public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendOccurrences
public import Mathlib.Logic.Equiv.Basic

/-!
# Original particle fibers and full maximal-piece assembly

The existing append and translation equivalences are restricted to their
actual particle fibers. Native sum injections and original particle labels
are preserved. The full edge map is the existing sigma-fiber assembly of
the supplied actual line-fiber maps; it is not selected from cardinalities.
All carriers remain the original global maximal trajectory pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem castAdd_ne_natAdd {leftCount rightCount : ℕ}
    (left : Fin leftCount) (right : Fin rightCount) :
    Fin.castAdd rightCount left ≠ Fin.natAdd leftCount right := by
  intro heq
  have hvalue := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hvalue
  have := left.isLt
  omega

/-- Restricting the actual native append-piece map gives the exact fiber
of a specified left particle, carried by `Fin.castAdd`. -/
def toyAppendTrajectory_maximalPieceFiberEquiv_left
    {d leftCount rightCount : ℕ} (left : RawTrajectory d leftCount)
    (right : RawTrajectory d rightCount) (horizon : ℝ≥0) (particle : Fin leftCount) :
    {piece : MaximalTrajectoryLinearPiece left horizon // piece.1.particle = particle} ≃
      {piece : MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon //
        piece.1.particle = Fin.castAdd rightCount particle} := by
  let predicate : MaximalTrajectoryLinearPiece left horizon ⊕
      MaximalTrajectoryLinearPiece right horizon → Prop :=
    Sum.elim (fun piece => piece.1.particle = particle) (fun _ => False)
  let restricted := (toyAppendTrajectory_maximalPieceEquiv left right horizon).subtypeEquiv
    (p := predicate) (q := fun piece => piece.1.particle = Fin.castAdd rightCount particle)
    (by
      intro piece
      cases piece with
      | inl piece => simp [predicate]
      | inr piece =>
          simp only [predicate, Sum.elim_inr, false_iff,
            toyAppendTrajectory_maximalPieceEquiv_inr_particle]
          exact (castAdd_ne_natAdd particle piece.1.particle).symm)
  exact (Equiv.sumEmpty
    {piece : MaximalTrajectoryLinearPiece left horizon // piece.1.particle = particle}
    {piece : MaximalTrajectoryLinearPiece right horizon // False}).symm.trans
      (Equiv.subtypeSum.symm.trans restricted)

/-- Restricting the actual native append-piece map gives the exact fiber
of a specified right particle, carried by `Fin.natAdd`. -/
def toyAppendTrajectory_maximalPieceFiberEquiv_right
    {d leftCount rightCount : ℕ} (left : RawTrajectory d leftCount)
    (right : RawTrajectory d rightCount) (horizon : ℝ≥0) (particle : Fin rightCount) :
    {piece : MaximalTrajectoryLinearPiece right horizon // piece.1.particle = particle} ≃
      {piece : MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon //
        piece.1.particle = Fin.natAdd leftCount particle} := by
  let predicate : MaximalTrajectoryLinearPiece left horizon ⊕
      MaximalTrajectoryLinearPiece right horizon → Prop :=
    Sum.elim (fun _ => False) (fun piece => piece.1.particle = particle)
  let restricted := (toyAppendTrajectory_maximalPieceEquiv left right horizon).subtypeEquiv
    (p := predicate) (q := fun piece => piece.1.particle = Fin.natAdd leftCount particle)
    (by
      intro piece
      cases piece with
      | inl piece =>
          simp only [predicate, Sum.elim_inl, false_iff,
            toyAppendTrajectory_maximalPieceEquiv_inl_particle]
          exact castAdd_ne_natAdd piece.1.particle particle
      | inr piece => simp [predicate])
  exact (Equiv.emptySum
    {piece : MaximalTrajectoryLinearPiece left horizon // False}
    {piece : MaximalTrajectoryLinearPiece right horizon // piece.1.particle = particle}).symm.trans
      (Equiv.subtypeSum.symm.trans restricted)

/-- A constant spatial translation restricts to the same actual particle
fiber of the original maximal-piece equivalence. -/
def toyTrajectoryTranslate_maximalPieceFiberEquiv
    {d N : ℕ} (shift : Position d) (gamma : RawTrajectory d N)
    (horizon : ℝ≥0) (particle : Fin N) :
    {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = particle} ≃
      {piece : MaximalTrajectoryLinearPiece (toyTrajectoryTranslate shift gamma) horizon //
        piece.1.particle = particle} :=
  (toyTrajectoryTranslate_maximalPieceEquiv shift gamma horizon).subtypeEquiv
    (fun _ => Iff.rfl)

/-- The left fiber map is the actual original `Sum.inl` piece map. -/
@[simp] theorem toyAppendTrajectory_maximalPieceFiberEquiv_left_val
    {d leftCount rightCount : ℕ} (left : RawTrajectory d leftCount)
    (right : RawTrajectory d rightCount) (horizon : ℝ≥0) (particle : Fin leftCount)
    (piece : {piece : MaximalTrajectoryLinearPiece left horizon // piece.1.particle = particle}) :
    (toyAppendTrajectory_maximalPieceFiberEquiv_left left right horizon particle piece).val =
      toyAppendTrajectory_maximalPieceEquiv left right horizon (.inl piece.val) := rfl

/-- The right fiber map is the actual original `Sum.inr` piece map. -/
@[simp] theorem toyAppendTrajectory_maximalPieceFiberEquiv_right_val
    {d leftCount rightCount : ℕ} (left : RawTrajectory d leftCount)
    (right : RawTrajectory d rightCount) (horizon : ℝ≥0) (particle : Fin rightCount)
    (piece : {piece : MaximalTrajectoryLinearPiece right horizon // piece.1.particle = particle}) :
    (toyAppendTrajectory_maximalPieceFiberEquiv_right left right horizon particle piece).val =
      toyAppendTrajectory_maximalPieceEquiv left right horizon (.inr piece.val) := rfl

/-- The translated fiber map is the unchanged original translation map;
its established particle and full-time-carrier laws therefore apply. -/
@[simp] theorem toyTrajectoryTranslate_maximalPieceFiberEquiv_val
    {d N : ℕ} (shift : Position d) (gamma : RawTrajectory d N)
    (horizon : ℝ≥0) (particle : Fin N)
    (piece : {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = particle}) :
    (toyTrajectoryTranslate_maximalPieceFiberEquiv shift gamma horizon particle piece).val =
      toyTrajectoryTranslate_maximalPieceEquiv shift gamma horizon piece.val := rfl

/-- Assemble actual line-fiber maps using the original physical-label
equivalence and Mathlib's identity-preserving sigma-fiber assembly. The
forward map reads the given map of the edge's actual original owner. -/
def toy_edgePieceEquiv_of_line_fibers {M : RawIncidence} {d N : ℕ}
    (gamma : RawTrajectory d N) (horizon : ℝ≥0) (labels : M.Line ≃ Fin N)
    (fibers : ∀ line : M.Line, {edge : M.Edge // M.lineOfEdge edge = line} ≃
      {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = labels line}) :
    M.Edge ≃ MaximalTrajectoryLinearPiece gamma horizon :=
  Equiv.ofFiberEquiv (g := fun piece => labels.symm piece.1.particle)
    (fun line => (fibers line).trans
    (Equiv.subtypeEquivRight (fun piece => by
      show piece.1.particle = labels line ↔ labels.symm piece.1.particle = line
      constructor
      · intro heq
        rw [heq, labels.symm_apply_apply]
      · intro heq
        simpa only [labels.apply_symm_apply] using congrArg labels heq)))

/-- The assembled image is literally the supplied fiber image of the
original edge in its actual owner fiber. -/
@[simp] theorem toy_edgePieceEquiv_of_line_fibers_apply {M : RawIncidence} {d N : ℕ}
    (gamma : RawTrajectory d N) (horizon : ℝ≥0) (labels : M.Line ≃ Fin N)
    (fibers : ∀ line : M.Line, {edge : M.Edge // M.lineOfEdge edge = line} ≃
      {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = labels line})
    (edge : M.Edge) :
    toy_edgePieceEquiv_of_line_fibers gamma horizon labels fibers edge =
      (fibers (M.lineOfEdge edge) ⟨edge, rfl⟩).val := rfl

/-- The assembled piece retains the exact original edge-owner label. -/
@[simp] theorem toy_edgePieceEquiv_of_line_fibers_particle {M : RawIncidence} {d N : ℕ}
    (gamma : RawTrajectory d N) (horizon : ℝ≥0) (labels : M.Line ≃ Fin N)
    (fibers : ∀ line : M.Line, {edge : M.Edge // M.lineOfEdge edge = line} ≃
      {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = labels line})
    (edge : M.Edge) :
    (toy_edgePieceEquiv_of_line_fibers gamma horizon labels fibers edge).1.particle =
      labels (M.lineOfEdge edge) :=
  (fibers (M.lineOfEdge edge) ⟨edge, rfl⟩).property


/-- A left original piece keeps its oriented collision touch under the
actual append piece and occurrence maps. Actual disjoint velocity events
exclude a discontinuous particle in the other block at this window time. -/
theorem toyAppendTrajectory_maximalPieceEquiv_inl_touchesCollisionOnSide
    {d leftCount rightCount : ℕ} (left : RawTrajectory d leftCount)
    (right : RawTrajectory d rightCount) (epsilon : ℝ) (horizon : ℝ≥0)
    (hleft : AdmissibleTrajectoryOn epsilon left (Set.Icc 0 horizon))
    (hright : AdmissibleTrajectoryOn epsilon right (Set.Icc 0 horizon))
    (hdisjoint : Disjoint (velocityDiscontinuityTimes left ∩ Set.Icc 0 horizon)
      (velocityDiscontinuityTimes right ∩ Set.Icc 0 horizon))
    (piece : MaximalTrajectoryLinearPiece left horizon)
    (event : CollisionOccurrenceOn epsilon left horizon) (side : Side)
    (htouch : piece.1.TouchesCollisionOnSide side event) :
    (toyAppendTrajectory_maximalPieceEquiv left right horizon (.inl piece)).1.TouchesCollisionOnSide side
      (toyAppendTrajectory_collisionOccurrenceEquiv left right epsilon horizon
        hleft hright hdisjoint (.inl event)) := by
  refine ⟨htouch.1, ?_⟩
  obtain ⟨other, normal, hcollision⟩ := htouch.2
  refine ⟨Fin.castAdd rightCount other, normal,
    toyAppendTrajectory_collision_castAdd left right hcollision ?_⟩
  intro particle
  by_contra hnot
  exact Set.disjoint_left.mp hdisjoint
    ⟨⟨piece.1.particle, hcollision.discontinuities.first⟩, event.2.1⟩
    ⟨⟨particle, hnot⟩, event.2.1⟩

/-- The corresponding right original piece and event keep their oriented
collision touch under native append, with the original right-block particle
embedding and collision normal. -/
theorem toyAppendTrajectory_maximalPieceEquiv_inr_touchesCollisionOnSide
    {d leftCount rightCount : ℕ} (left : RawTrajectory d leftCount)
    (right : RawTrajectory d rightCount) (epsilon : ℝ) (horizon : ℝ≥0)
    (hleft : AdmissibleTrajectoryOn epsilon left (Set.Icc 0 horizon))
    (hright : AdmissibleTrajectoryOn epsilon right (Set.Icc 0 horizon))
    (hdisjoint : Disjoint (velocityDiscontinuityTimes left ∩ Set.Icc 0 horizon)
      (velocityDiscontinuityTimes right ∩ Set.Icc 0 horizon))
    (piece : MaximalTrajectoryLinearPiece right horizon)
    (event : CollisionOccurrenceOn epsilon right horizon) (side : Side)
    (htouch : piece.1.TouchesCollisionOnSide side event) :
    (toyAppendTrajectory_maximalPieceEquiv left right horizon (.inr piece)).1.TouchesCollisionOnSide side
      (toyAppendTrajectory_collisionOccurrenceEquiv left right epsilon horizon
        hleft hright hdisjoint (.inr event)) := by
  refine ⟨htouch.1, ?_⟩
  obtain ⟨other, normal, hcollision⟩ := htouch.2
  refine ⟨Fin.natAdd leftCount other, normal,
    toyAppendTrajectory_collision_natAdd left right hcollision ?_⟩
  intro particle
  by_contra hnot
  exact Set.disjoint_left.mp hdisjoint
    ⟨⟨particle, hnot⟩, event.2.1⟩
    ⟨⟨piece.1.particle, hcollision.discontinuities.first⟩, event.2.1⟩

/-- Constant spatial translation retains an original oriented collision
touch at the identical actual occurrence time. The supplied translated
occurrence is on the original carrier; its equality of times fixes that
occurrence uniquely, since the carrier is a subtype of NNReal time. -/
theorem toyTrajectoryTranslate_maximalPieceEquiv_touchesCollisionOnSide
    {d N : ℕ} (shift : Position d) (gamma : RawTrajectory d N)
    (epsilon : ℝ) (horizon : ℝ≥0)
    (piece : MaximalTrajectoryLinearPiece gamma horizon)
    (event : CollisionOccurrenceOn epsilon gamma horizon)
    (translatedEvent : CollisionOccurrenceOn epsilon (toyTrajectoryTranslate shift gamma) horizon)
    (htime : translatedEvent.time = event.time) (side : Side)
    (htouch : piece.1.TouchesCollisionOnSide side event) :
    (toyTrajectoryTranslate_maximalPieceEquiv shift gamma horizon piece).1.TouchesCollisionOnSide side translatedEvent := by
  constructor
  · change piece.1.ApproachesTimeFromSide side translatedEvent.time
    rw [htime]
    exact htouch.1
  · obtain ⟨other, normal, hcollision⟩ := htouch.2
    refine ⟨other, normal, ?_⟩
    change CollisionAtPair epsilon (toyTrajectoryTranslate shift gamma) translatedEvent.time
      piece.1.particle other normal
    rw [htime]
    exact (toyTrajectoryTranslate_collisionAtPair_iff shift gamma epsilon event.time
      piece.1.particle other normal).mpr hcollision

end
end Boltzmann.Molecule
