module

public import Boltzmann.HardSphere.Section5GeometricPieceOperators

/-!
# Read the full-coordinate geometric piece operator in original coordinates

The complete raw fiber is equivalent to the existing original piece
fiber with every complementary coordinate fixed to the actual output.
The exact input density and geometric support survive that equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricOperatorReadback
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5GeometricSourceStages Section5GeometricFlowInjection Section5GeometricPieceOperators
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- Insert all original piece coordinates, retaining the supplied ambient
configuration on the exact complementary particle set. -/
def insertConfiguration {d K N : ℕ} (embedding : Fin K ↪ Fin N)
    (localInput : Configuration d K) (ambient : Configuration d N) : Configuration d N :=
  fun particle => if present : particle ∈ range embedding then
    localInput ((Equiv.ofInjective embedding embedding.injective).symm ⟨particle, present⟩)
  else ambient particle

private theorem insert_on {d K N : ℕ} (embedding : Fin K ↪ Fin N)
    (localInput : Configuration d K) (ambient : Configuration d N) (particle : Fin K) :
    insertConfiguration embedding localInput ambient (embedding particle) = localInput particle := by
  rw [insertConfiguration, dite_eq_left ⟨particle, rfl⟩]
  exact congrArg localInput ((Equiv.ofInjective embedding embedding.injective).symm_apply_apply particle)

private theorem project_insert {d K N : ℕ} (embedding : Fin K ↪ Fin N)
    (localInput : Configuration d K) (ambient : Configuration d N) :
    (fun particle => insertConfiguration embedding localInput ambient (embedding particle)) = localInput := by
  funext particle
  exact insert_on embedding localInput ambient particle

private theorem insert_project {d K N : ℕ} (embedding : Fin K ↪ Fin N)
    (initial output : Configuration d N)
    (outside : ∀ particle, particle ∉ range embedding → initial particle = output particle) :
    insertConfiguration embedding (fun particle => initial (embedding particle)) output = initial := by
  funext particle
  by_cases present : particle ∈ range embedding
  · obtain ⟨original, rfl⟩ := present
    exact insert_on embedding _ output original
  · exact (dite_eq_right present).trans (outside particle present).symm

variable {data : MoleculeData} (deleted : AllODeletedCMolecule data)
  (labels : NormalizedLineLabeling data.incidence)
  {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (query : ℝ≥0)
  (embedding : Fin data.incidence.lineCount ↪ Fin N)
  (output : Configuration d N)

private theorem fiber_project
    (initial : Configuration d N)
    (atOutput : injectedFlow deleted labels hd positive tau query embedding initial = output) :
    geometricAllOTrajectory deleted labels hd positive tau
      (fun particle => initial (embedding particle)) query =
      (fun particle => output (embedding particle)) := by
  funext particle
  exact (injectedFlow_on deleted labels hd positive tau query embedding initial particle).symm.trans
    (congrFun atOutput (embedding particle))

private theorem fiber_insert
    (localInput : Configuration d data.incidence.lineCount)
    (atOutput : geometricAllOTrajectory deleted labels hd positive tau localInput query =
      (fun particle => output (embedding particle))) :
    injectedFlow deleted labels hd positive tau query embedding
      (insertConfiguration embedding localInput output) = output := by
  funext particle
  by_cases present : particle ∈ range embedding
  · obtain ⟨original, rfl⟩ := present
    rw [injectedFlow_on, project_insert, atOutput]
  · change (if present : particle ∈ range embedding then _ else
      insertConfiguration embedding localInput output particle) = output particle
    rw [dite_eq_right present, insertConfiguration, dite_eq_right present]

private theorem fiber_reconstruct
    (initial : Configuration d N)
    (atOutput : injectedFlow deleted labels hd positive tau query embedding initial = output) :
    insertConfiguration embedding (fun particle => initial (embedding particle)) output = initial := by
  apply insert_project
  intro particle absent
  have unchanged : injectedFlow deleted labels hd positive tau query embedding initial particle = initial particle :=
    dite_eq_right absent
  exact unchanged.symm.trans (congrFun atOutput particle)

private def fiberEquiv :
    {initial // injectedFlow deleted labels hd positive tau query embedding initial = output} ≃
      {localInput // geometricAllOTrajectory deleted labels hd positive tau localInput query =
        (fun particle => output (embedding particle))} where
  toFun initial := ⟨(fun particle => initial.1 (embedding particle)),
    fiber_project deleted labels hd positive tau query embedding output initial.1 initial.2⟩
  invFun localInput := ⟨insertConfiguration embedding localInput.1 output,
    fiber_insert deleted labels hd positive tau query embedding output localInput.1 localInput.2⟩
  left_inv initial := Subtype.ext
    (fiber_reconstruct deleted labels hd positive tau query embedding output initial.1 initial.2)
  right_inv localInput := Subtype.ext (project_insert embedding localInput.1 output)

private theorem injectedOperator_readback
    (density : Configuration d N → ℝ) :
    (∑' initial : {initial // injectedFlow deleted labels hd positive tau query embedding initial = output},
      ((fun phases => fun particle => phases (embedding particle)) ⁻¹'
        geometricReductionSupport deleted labels hd positive tau).indicator density initial.1) =
    ∑' localInput : {localInput // geometricAllOTrajectory deleted labels hd positive tau localInput query =
      (fun particle => output (embedding particle))},
      (geometricReductionSupport deleted labels hd positive tau).indicator
        (fun phases => density (insertConfiguration embedding phases output)) localInput.1 := by
  rw [← (fiberEquiv deleted labels hd positive tau query embedding output).tsum_eq
    (fun localInput => (geometricReductionSupport deleted labels hd positive tau).indicator
      (fun phases => density (insertConfiguration embedding phases output)) localInput.1)]
  apply tsum_congr
  intro initial
  change ((fun phases => fun particle => phases (embedding particle)) ⁻¹'
      geometricReductionSupport deleted labels hd positive tau).indicator density initial.1 =
    (geometricReductionSupport deleted labels hd positive tau).indicator
      (fun phases => density (insertConfiguration embedding phases output))
      (fun particle => initial.1 (embedding particle))
  rw [Set.indicator_apply, Set.indicator_apply]
  split
  · rename_i supported
    change (fun particle => initial.1 (embedding particle)) ∈
      geometricReductionSupport deleted labels hd positive tau at supported
    rw [ite_eq_left supported]
    exact congrArg density
      (fiber_reconstruct deleted labels hd positive tau query embedding output initial.1 initial.2).symm
  · rename_i unsupported
    change (fun particle => initial.1 (embedding particle)) ∉
      geometricReductionSupport deleted labels hd positive tau at unsupported
    rw [ite_eq_right unsupported]

/-- The full-coordinate piece operator is exactly the existing geometric
unsigned operator on the original piece, with the actual output's
complement fixed and the original density inserted in those coordinates.
This is a pointwise raw-fiber identity; no integral assumption is used. -/
theorem pieceUnsignedOperator_readback
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ)
    (output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    pieceUnsignedOperator sequence piece deleted labels pieceLabels hd positive tau density output =
      geometricUnsignedOperator deleted pieceLabels hd positive tau
        (fun phases => density (insertConfiguration (pieceEmbedding sequence piece labels pieceLabels) phases output))
        (fun particle => output (pieceEmbedding sequence piece labels pieceLabels particle)) := by
  have horizon : associatedTransportTime (sequence.pieces piece).1.data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount, (sequence.piece_singleLayer piece).1,
      (sequence.piece_singleLayer piece).2, Nat.sub_self, Nat.zero_add, Nat.cast_one, one_mul]
  unfold geometricUnsignedOperator
  rw [horizon]
  exact injectedOperator_readback deleted pieceLabels hd positive tau tau.1
    (pieceEmbedding sequence piece labels pieceLabels) output density

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricOperatorReadback
