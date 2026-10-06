module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryTranslate
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Original maximal trajectory pieces under a constant spatial translation

The original free-flight equivalence transports each existing piece with
unchanged particle and complete global time carrier. Pulling back any
proposed extension proves native maximality in each direction. The horizon
is retained only through the original closure-meets-horizon condition.

The existing particle-relabeling `TrajectoryConjugate` transport requires
pointwise equality of phases and therefore does not express a nonzero
spatial translation. This equivalence instead reuses the proved translation
of the original free-flight predicate; no alternative piece notion is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- Constant translation gives an explicit equivalence of the original
maximal pieces, retaining each original particle and its entire global
time carrier, including carriers meeting the horizon only in their closure. -/
noncomputable def toyTrajectoryTranslate_maximalPieceEquiv
    {d N : ℕ} (shift : Position d) (gamma : RawTrajectory d N) (horizon : ℝ≥0) :
    MaximalTrajectoryLinearPiece gamma horizon ≃
      MaximalTrajectoryLinearPiece (toyTrajectoryTranslate shift gamma) horizon where
  toFun piece :=
    ⟨{ particle := piece.1.particle
       times := piece.1.times
       nonempty := piece.1.nonempty
       ordConnected := piece.1.ordConnected
       closureMeetsHorizon := piece.1.closureMeetsHorizon
       freeFlight := (toyTrajectoryTranslate_freeFlight_iff shift gamma
         piece.1.particle piece.1.times).mpr piece.1.freeFlight }, by
      apply (TrajectoryLinearPiece.isMaximal_iff _).mpr
      intro larger hcontained
      let original : TrajectoryLinearPiece gamma horizon :=
        { particle := larger.particle
          times := larger.times
          nonempty := larger.nonempty
          ordConnected := larger.ordConnected
          closureMeetsHorizon := larger.closureMeetsHorizon
          freeFlight := (toyTrajectoryTranslate_freeFlight_iff shift gamma
            larger.particle larger.times).mp larger.freeFlight }
      exact ((TrajectoryLinearPiece.isMaximal_iff piece.1).mp piece.2) original
        ⟨hcontained.1, hcontained.2⟩⟩
  invFun piece :=
    ⟨{ particle := piece.1.particle
       times := piece.1.times
       nonempty := piece.1.nonempty
       ordConnected := piece.1.ordConnected
       closureMeetsHorizon := piece.1.closureMeetsHorizon
       freeFlight := (toyTrajectoryTranslate_freeFlight_iff shift gamma
         piece.1.particle piece.1.times).mp piece.1.freeFlight }, by
      apply (TrajectoryLinearPiece.isMaximal_iff _).mpr
      intro larger hcontained
      let translated : TrajectoryLinearPiece (toyTrajectoryTranslate shift gamma) horizon :=
        { particle := larger.particle
          times := larger.times
          nonempty := larger.nonempty
          ordConnected := larger.ordConnected
          closureMeetsHorizon := larger.closureMeetsHorizon
          freeFlight := (toyTrajectoryTranslate_freeFlight_iff shift gamma
            larger.particle larger.times).mpr larger.freeFlight }
      exact ((TrajectoryLinearPiece.isMaximal_iff piece.1).mp piece.2) translated
        ⟨hcontained.1, hcontained.2⟩⟩
  left_inv _ := Subtype.ext (TrajectoryLinearPiece.ext rfl rfl)
  right_inv _ := Subtype.ext (TrajectoryLinearPiece.ext rfl rfl)

/-- The equivalence preserves the literal original particle label. -/
@[simp] theorem toyTrajectoryTranslate_maximalPieceEquiv_particle
    {d N : ℕ} (shift : Position d) (gamma : RawTrajectory d N) (horizon : ℝ≥0)
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (toyTrajectoryTranslate_maximalPieceEquiv shift gamma horizon piece).1.particle =
      piece.1.particle := rfl

/-- The equivalence preserves the full original time set, without any
intersection with or clipping at the horizon. -/
@[simp] theorem toyTrajectoryTranslate_maximalPieceEquiv_times
    {d N : ℕ} (shift : Position d) (gamma : RawTrajectory d N) (horizon : ℝ≥0)
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (toyTrajectoryTranslate_maximalPieceEquiv shift gamma horizon piece).1.times =
      piece.1.times := rfl

end Boltzmann.Molecule
