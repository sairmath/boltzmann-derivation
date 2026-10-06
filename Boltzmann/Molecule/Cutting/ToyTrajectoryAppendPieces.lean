module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppend
public import Boltzmann.Molecule.TrajectoryPieceEmbedding
public import Mathlib.Data.Fin.Embedding

/-!
# Original global maximal pieces of an appended trajectory

Each original block is the actual restriction of the native appended
trajectory along `castAdd` or `natAdd`. The existing conjugation and
particle-embedding equivalences transport its original maximal pieces,
with their complete global NNReal time carriers unchanged. Every appended
particle lies in exactly one of the two native blocks, giving an actual
sum equivalence without any cardinality argument.

No collision, admissibility, non-overlap or translation premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d leftCount rightCount : ℕ}
    (left : RawTrajectory d leftCount) (right : RawTrajectory d rightCount)
    (horizon : ℝ≥0)

private def toy_append_left_piece_range_equiv :
    MaximalTrajectoryLinearPiece left horizon ≃
      {piece : MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon //
        piece.1.particle ∈ Set.range (Fin.castAddEmb rightCount : Fin leftCount ↪ _)} :=
  (show TrajectoryConjugate left
      (fun time particle => toyAppendTrajectory left right time (Fin.castAddEmb rightCount particle))
      (Equiv.refl (Fin leftCount)) from
    fun time particle => (toyAppendTrajectory_castAdd left right time particle).symm).maximalPieceEquiv.trans
      (maximalTrajectoryLinearPieceEquivOfEmbedding (toyAppendTrajectory left right)
        (Fin.castAddEmb rightCount) horizon)

private def toy_append_right_piece_range_equiv :
    MaximalTrajectoryLinearPiece right horizon ≃
      {piece : MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon //
        piece.1.particle ∈ Set.range (Fin.natAddEmb leftCount : Fin rightCount ↪ _)} :=
  (show TrajectoryConjugate right
      (fun time particle => toyAppendTrajectory left right time (Fin.natAddEmb leftCount particle))
      (Equiv.refl (Fin rightCount)) from
    fun time particle => (toyAppendTrajectory_natAdd left right time particle).symm).maximalPieceEquiv.trans
      (maximalTrajectoryLinearPieceEquivOfEmbedding (toyAppendTrajectory left right)
        (Fin.natAddEmb leftCount) horizon)

/-- The original maximal pieces of the native appended trajectory are
exactly the sum of the two blocks' original maximal pieces. The forward
map uses the actual native particle embeddings, and the inverse uses the
original particle's unique block. Complete global time carriers are kept. -/
def toyAppendTrajectory_maximalPieceEquiv :
    (MaximalTrajectoryLinearPiece left horizon ⊕ MaximalTrajectoryLinearPiece right horizon) ≃
      MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon := by
  let leftEquiv := toy_append_left_piece_range_equiv left right horizon
  let rightEquiv := toy_append_right_piece_range_equiv left right horizon
  let forward :
      (MaximalTrajectoryLinearPiece left horizon ⊕ MaximalTrajectoryLinearPiece right horizon) →
        MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon :=
    Sum.elim (fun piece => (leftEquiv piece).1) (fun piece => (rightEquiv piece).1)
  apply Equiv.ofBijective forward
  constructor
  · intro first second heq
    rcases first with first | first <;> rcases second with second | second
    · apply congrArg Sum.inl
      apply leftEquiv.injective
      exact Subtype.ext heq
    · have hparticle := congrArg
        (fun piece : MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon =>
          piece.1.particle) heq
      change Fin.castAdd rightCount first.1.particle = Fin.natAdd leftCount second.1.particle at hparticle
      have hvalue := congrArg Fin.val hparticle
      have hbound := first.1.particle.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hvalue
      omega
    · have hparticle := congrArg
        (fun piece : MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon =>
          piece.1.particle) heq
      change Fin.natAdd leftCount first.1.particle = Fin.castAdd rightCount second.1.particle at hparticle
      have hvalue := congrArg Fin.val hparticle
      have hbound := second.1.particle.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hvalue
      omega
    · apply congrArg Sum.inr
      apply rightEquiv.injective
      exact Subtype.ext heq
  · intro piece
    have hleft (particle : Fin leftCount)
        (hparticle : piece.1.particle = Fin.castAdd rightCount particle) :
        ∃ source, forward source = piece := by
      let ranged : {piece : MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon //
          piece.1.particle ∈ Set.range (Fin.castAddEmb rightCount : Fin leftCount ↪ _)} :=
        ⟨piece, ⟨particle, hparticle.symm⟩⟩
      refine ⟨Sum.inl (leftEquiv.symm ranged), ?_⟩
      exact congrArg Subtype.val (leftEquiv.apply_symm_apply ranged)
    have hright (particle : Fin rightCount)
        (hparticle : piece.1.particle = Fin.natAdd leftCount particle) :
        ∃ source, forward source = piece := by
      let ranged : {piece : MaximalTrajectoryLinearPiece (toyAppendTrajectory left right) horizon //
          piece.1.particle ∈ Set.range (Fin.natAddEmb leftCount : Fin rightCount ↪ _)} :=
        ⟨piece, ⟨particle, hparticle.symm⟩⟩
      refine ⟨Sum.inr (rightEquiv.symm ranged), ?_⟩
      exact congrArg Subtype.val (rightEquiv.apply_symm_apply ranged)
    exact Fin.addCases (motive := fun particle =>
      piece.1.particle = particle → ∃ source, forward source = piece)
      hleft hright piece.1.particle rfl

/-- A left piece keeps its entire original global NNReal time carrier. -/
@[simp] theorem toyAppendTrajectory_maximalPieceEquiv_inl_times
    (piece : MaximalTrajectoryLinearPiece left horizon) :
    ((toyAppendTrajectory_maximalPieceEquiv left right horizon (Sum.inl piece)).1.times) =
      piece.1.times := rfl

/-- A right piece keeps its entire original global NNReal time carrier. -/
@[simp] theorem toyAppendTrajectory_maximalPieceEquiv_inr_times
    (piece : MaximalTrajectoryLinearPiece right horizon) :
    ((toyAppendTrajectory_maximalPieceEquiv left right horizon (Sum.inr piece)).1.times) =
      piece.1.times := rfl

/-- A left piece's original particle is carried by native `Fin.castAdd`. -/
@[simp] theorem toyAppendTrajectory_maximalPieceEquiv_inl_particle
    (piece : MaximalTrajectoryLinearPiece left horizon) :
    ((toyAppendTrajectory_maximalPieceEquiv left right horizon (Sum.inl piece)).1.particle) =
      Fin.castAdd rightCount piece.1.particle := rfl

/-- A right piece's original particle is carried by native `Fin.natAdd`. -/
@[simp] theorem toyAppendTrajectory_maximalPieceEquiv_inr_particle
    (piece : MaximalTrajectoryLinearPiece right horizon) :
    ((toyAppendTrajectory_maximalPieceEquiv left right horizon (Sum.inr piece)).1.particle) =
      Fin.natAdd leftCount piece.1.particle := rfl

end

end Boltzmann.Molecule
