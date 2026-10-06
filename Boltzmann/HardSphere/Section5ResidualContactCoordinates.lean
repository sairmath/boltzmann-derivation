module

public import Boltzmann.Molecule.Definition317GeometricGateNormalForm
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.StrictPrefixCollisionLocality

/-!
# Literal query and collision readers for whole residual contacts

An initial-past residual itself forces positive time. The already proved
positive ceiling band expresses each such original query as an unchanged
positive partial piece time, including grid ties. Equal CLOSED physical
histories transfer collisions only strictly before their common horizon;
no terminal outgoing germ is inferred from an incoming endpoint value.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

/-- A genuine already-past atom in the residual excludes query zero. -/
theorem section5_initialPastResidual_query_pos
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (labels : NormalizedLineLabeling data.incidence)
    (actual : AssociatedTopologicalReduction data epsilon gamma tau)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (residual : InitialPastResidual labels actual query pair) : 0 < query := by
  obtain ⟨_completed, _geometry, atom, _ready, _onPair, _initial, past⟩ := residual
  have before : actual.events.eventTime atom < query := by
    simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
      Finset.mem_univ, true_and] using past
  exact lt_of_le_of_lt zero_le before

/-- Every positive query in the original horizon has its original piece
and positive partial duration. Positive grid ties belong to their ending
piece; the width and physical query are not altered. -/
theorem section5_exists_originalPiece_partialQuery
    (ell : ℕ) (tau : PositiveLayerWidth) (query : ℝ≥0)
    (positive : 0 < query) (bounded : query ≤ (ell : ℝ≥0) * tau.1) :
    ∃ (piece : PositiveCumulantLayerIndex ell) (localQuery : ℝ≥0),
      0 < localQuery ∧ localQuery ≤ tau.1 ∧
        query = localQuery + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 := by
  have band := InPrescribedPositiveLayerBand.ceil tau.1 query tau.2 positive
  have indexBound : ⌈query / tau.1⌉₊ ≤ ell :=
    Nat.ceil_le.mpr ((div_le_iff₀ tau.2).mpr bounded)
  let piece : PositiveCumulantLayerIndex ell :=
    ⟨⌈query / tau.1⌉₊, Finset.mem_Icc.mpr ⟨band.1, indexBound⟩⟩
  let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  have lower : start < query := band.2.1
  have finish : tau.1 + start = (piece.1 : ℝ≥0) * tau.1 := by
    calc
      tau.1 + start = ((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (piece.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1]
  refine ⟨piece, query - start, tsub_pos_iff_lt.mpr lower, ?_, (tsub_add_cancel_of_le lower.le).symm⟩
  apply tsub_le_iff_right.mpr
  rw [finish]
  exact band.2.2

/-- Exact physical relabeling of a closed history transports the SAME
unordered collision pair strictly before the horizon. No admissibility
or governing-law premise is needed for this local phase-germ statement. -/
theorem section5_collision_of_closed_physical_reader
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {delta : RawTrajectory d K}
    (particles : Fin N ≃ Fin K) (horizon : ℝ≥0)
    (same : ∀ time ≤ horizon, ∀ particle, gamma time particle = delta time (particles particle))
    (query : ℝ≥0) (before : query < horizon) (pair : DistinctParticlePair N)
    (collision : ParticlePairCollisionAt epsilon gamma query pair) :
    ParticlePairCollisionAt epsilon delta query (distinctLabelPairCongr particles pair) := by
  let mapped := finiteLabelTrajectoryEquiv particles gamma
  have conjugacy : TrajectoryConjugate gamma mapped particles := by
    intro time particle
    change gamma time particle = gamma time (particles.symm (particles particle))
    rw [Equiv.symm_apply_apply]
  have shared : TrajectoryPrefixEquivalent horizon mapped delta := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time bounded
    funext particle
    change gamma time (particles.symm particle) = delta time particle
    simpa only [Equiv.apply_symm_apply] using same time bounded (particles.symm particle)
  obtain ⟨first, second, normal, pairEq, event⟩ := collision
  refine ⟨particles first, particles second, normal, ?_, ?_⟩
  · change Sym2.map particles pair.1 = _
    rw [pairEq, Sym2.map_mk]
  · exact (shared.collisionAtPair_iff_of_lt before epsilon (particles first) (particles second) normal).mp
      ((conjugacy.collisionAtPair_iff epsilon query first second normal).mp event)

end
end Boltzmann.HardSphere
