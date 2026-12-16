module

public import Boltzmann.HardSphere.Section5GeometricSourceStages
public import Boltzmann.HardSphere.AlexanderModifiedFiniteFibers

/-!
# Actual unsigned source-piece operators on the original full configuration

Each map updates the complete original occurrence carrier with its genuine
geometric mixed flow and leaves the other coordinates fixed. The indicator is the
existence of an actual ORIGINAL mixed reduction with the original labels.
All full-coordinate raw fibers are finite by the physical backward decoder,
including the exceptional stationary fallback. No supplied finite-fiber or
universal-summability field is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricPieceOperators
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5GeometricSourceStages Section5GeometricFlowInjection
open Definition322323GeometricDynamicsIntegral Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

private theorem finite_injected_selected_fiber
    {data : MoleculeData}
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (governing : ModifiedGoverningProperty d data.incidence.lineCount epsilon)
    (embedding : Fin data.incidence.lineCount ↪ Fin N)
    (update : Configuration d N → Configuration d N)
    (updated : ∀ phases particle, update phases (embedding particle) =
      (alexanderModifiedDynamicsRegularRealization hd positive
        governing).trajectory
        (fun p => phases (embedding p)) query particle)
    (unchanged : ∀ phases particle, particle ∉ range embedding → update phases particle = phases particle)
    (output : Configuration d N) :
    {initial | update initial = output}.Finite := by
  let selected : Fin N → Prop := fun particle => particle ∈ range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => PhasePoint d) selected
  letI : Fintype (range embedding) := Subtype.fintype selected
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft
    (fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm
  letI : Fintype {p : Fin N // ¬selected p} := Subtype.fintype (fun p => ¬selected p)
  letI : MeasureSpace ({p : Fin N // ¬selected p} → PhasePoint d) := MeasureSpace.pi
  letI : MeasureSpace (Configuration d data.incidence.lineCount × ({p : Fin N // ¬selected p} → PhasePoint d)) :=
    Measure.prod.measureSpace
  let chart := split.trans (rename.prodCongr (MeasurableEquiv.refl ({p : Fin N // ¬selected p} → PhasePoint d)))
  have first (phases : Configuration d N) (particle : Fin data.incidence.lineCount) :
      (chart phases).1 particle = phases (embedding particle) := by
    have read := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm ((split phases).1) (index particle)
    rw [Equiv.symm_apply_apply] at read
    exact read
  have chartUpdated (phases : Configuration d N) : chart (update phases) =
      ((alexanderModifiedDynamicsRegularRealization hd positive
        governing).trajectory (chart phases).1 query, (chart phases).2) := by
    apply Prod.ext
    · funext particle
      rw [first, updated]
      have inputEq : (fun p => phases (embedding p)) = (chart phases).1 := by
        funext p
        exact (first phases p).symm
      rw [inputEq]
    · funext particle
      exact unchanged phases particle.1 particle.2
  have finiteLocal := finite_fiber_alexanderModifiedFlow hd positive
    governing query (chart output).1
  have finiteProduct := finiteLocal.prod (finite_singleton (chart output).2)
  apply (Set.Finite.preimage chart.injective.injOn finiteProduct).subset
  intro initial atOutput
  change (chart initial).1 ∈ {z | (alexanderModifiedDynamicsRegularRealization hd positive
      governing).flowMap query z = (chart output).1} ∧
    (chart initial).2 ∈ {(chart output).2}
  have result := chartUpdated initial
  rw [atOutput] at result
  exact ⟨(congrArg Prod.fst result).symm, (congrArg Prod.snd result).symm⟩

/-- Every complete raw fiber of the actual geometric particle update
is finite, by the physical backward decoder and unchanged complement. -/
theorem finite_injectedFlow_fiber
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (query : ℝ≥0)
    (embedding : Fin data.incidence.lineCount ↪ Fin N)
    (output : Configuration d N) :
    {initial | injectedFlow deleted labels hd positive tau query embedding initial = output}.Finite := by
  apply finite_injected_selected_fiber hd positive query
    (allOGeometricGoverning deleted labels tau) embedding
    (injectedFlow deleted labels hd positive tau query embedding) _ _ output
  · intro phases particle
    have result := injectedFlow_on deleted labels hd positive tau query embedding phases particle
    rw [geometricAllOTrajectory_eq] at result
    exact result
  · intro phases particle absent
    exact dite_eq_right absent

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The genuine geometric update of each original piece has finite
complete raw fibers, including exceptional stationary fallback inputs. -/
theorem finite_pieceFlow_fiber
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    {initial | pieceFlow sequence piece deleted labels pieceLabels hd positive tau initial = output}.Finite :=
  finite_injectedFlow_fiber deleted pieceLabels hd positive tau tau.1
    (pieceEmbedding sequence piece labels pieceLabels) output

/-- The EXISTING original geometric support evaluated on the complete
physical piece projection of a full ambient configuration. -/
def pieceSupport
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    Set (Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :=
  (fun phases => fun particle => phases (pieceEmbedding sequence piece labels pieceLabels particle)) ⁻¹'
    geometricReductionSupport deleted pieceLabels hd positive tau

/-- Full-coordinate geometric mixed piece operator, retaining all actual
raw preimages and the original geometric reduction-support indicator. -/
def pieceUnsignedOperator
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ)
    (output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) : ℝ :=
  ∑' initial : {initial // pieceFlow sequence piece deleted labels pieceLabels hd positive tau initial = output},
    (pieceSupport sequence piece deleted labels pieceLabels hd positive tau).indicator density initial.1

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricPieceOperators
