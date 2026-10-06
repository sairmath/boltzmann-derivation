module

public import Boltzmann.Molecule.Section5ActualLayerReplayAE
public import Boltzmann.Molecule.Section5ActualLifespanShears
public import Boltzmann.Molecule.AllParticleLineLifespanCoverage

/-!
# The actual ordered layer-flow composition with the literal outer shears

Locked source: (5.93)--(5.94), arXiv:2408.07818v3, pp.58--59.
The constructed map applies the existing T1, the selected native layer
replay flows in increasing physical layer order, and the existing T2.
Only the complete occurring-line carrier is updated at a layer; all other
physical particles retain their current phase. The final root sentinel
keeps its original positive-part shear duration.

The composition proof follows each actual line's clamped lifespan clock.
All-line nonempty lifespan is explicit, including atom-free lines. It is
already derived for the actual splice by its source qualification; it is
not inferred from the weaker atom-only lifespan law. This module retains
the C-only actual source boundary and does not identify mixed sources,
sharp-D operator sums or the unresolved Footnote-6 geometric oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private def layerAtIndex (data : MoleculeData) (lowest : data.layers.bounds.ellLo = 1)
    (index : Fin data.layers.bounds.ellHi) : AtomLayer data.layers.bounds :=
  ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private def nativeLayerMap {d : ℕ} {data : MoleculeData} (wf : data.WellFormed)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (layer : AtomLayer data.layers.bounds)
    (labels : NormalizedLineLabeling (data.layerCutMoleculeData wf layer).incidence)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d data.incidence.lineCount) : Configuration d data.incidence.lineCount :=
  fun particle => if occurs : ambientLabels.symm particle ∈ data.layers.linesOccurringAt layer then
    let embedding := MoleculeData.Section5LayerCutGoverning.particleEmbedding data wf layer labels ambientLabels
    ((alexanderModifiedDynamicsRegularRealization hd positive (section5CausalReplayGoverning labels)).trajectory
      (fun localParticle => phases (embedding localParticle))) tau.1
      (labels (data.layerCutLineEquivIdentity layer ⟨ambientLabels.symm particle, occurs⟩))
  else phases particle

/-- The literal right side of (5.94), with selected actual native layer
flows, the genuine complete particle inclusions, and the original T1/T2. -/
def equation594NativeLayerReplayComposition
    {d : ℕ} {data : MoleculeData} (wf : data.WellFormed)
    (lowest : data.layers.bounds.ellLo = 1)
    (ambientLabels : NormalizedLineLabeling data.incidence)
    (labels : ∀ layer : AtomLayer data.layers.bounds,
      NormalizedLineLabeling (data.layerCutMoleculeData wf layer).incidence)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d data.incidence.lineCount) : Configuration d data.incidence.lineCount :=
  equation593FinalShear ambientLabels (tau.1 : ℝ)
    ((List.ofFn (fun index : Fin data.layers.bounds.ellHi =>
      nativeLayerMap wf ambientLabels (layerAtIndex data lowest index)
        (labels (layerAtIndex data lowest index)) hd positive tau)).foldl
          (fun phases flow => flow phases)
          (equation593InitialShearMeasurableEquiv ambientLabels (tau.1 : ℝ) initial))

private def frontierIndex (data : MoleculeData) (line : data.incidence.Line) (count : ℕ) : ℕ :=
  min (max count ((data.layers.startLayer line).1 - 1))
    (min (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi)

private theorem frontierIndex_zero {data : MoleculeData}
    (coverage : data.layers.AllParticleLinesHaveNonemptyLifespan) (line : data.incidence.Line) :
    frontierIndex data line 0 = (data.layers.startLayer line).1 - 1 := by
  have ordered := (FinishLayer.contains_iff_le_endpointIndex _ _).mp (coverage line)
  have upper := AtomLayer.le_upper (data.layers.startLayer line)
  unfold frontierIndex
  omega

private theorem frontierIndex_last (data : MoleculeData) (line : data.incidence.Line) :
    frontierIndex data line data.layers.bounds.ellHi =
      min (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi := by
  unfold frontierIndex
  omega

private theorem frontierIndex_at_occurring {data : MoleculeData}
    (lowest : data.layers.bounds.ellLo = 1) (index : Fin data.layers.bounds.ellHi)
    (line : data.incidence.Line)
    (occurs : line ∈ data.layers.linesOccurringAt (layerAtIndex data lowest index)) :
    frontierIndex data line index.1 = index.1 ∧
      frontierIndex data line (index.1 + 1) = index.1 + 1 := by
  have bounds := (data.layers.mem_linesOccurringAt _ line).mp occurs
  unfold LayerData.LineOccursAt at bounds
  rw [FinishLayer.contains_iff_le_endpointIndex] at bounds
  change (data.layers.startLayer line).1 ≤ index.1 + 1 ∧
    index.1 + 1 ≤ (data.layers.finishLayer line).endpointIndex at bounds
  unfold frontierIndex
  omega

private theorem frontierIndex_outside {data : MoleculeData}
    (lowest : data.layers.bounds.ellLo = 1) (index : Fin data.layers.bounds.ellHi)
    (line : data.incidence.Line)
    (outside : line ∉ data.layers.linesOccurringAt (layerAtIndex data lowest index)) :
    frontierIndex data line index.1 = frontierIndex data line (index.1 + 1) := by
  have bounds : ¬ ((data.layers.startLayer line).1 ≤ index.1 + 1 ∧
      index.1 + 1 ≤ (data.layers.finishLayer line).endpointIndex) := by
    intro inside
    apply outside
    apply (data.layers.mem_linesOccurringAt _ line).mpr
    exact ⟨inside.1, (FinishLayer.contains_iff_le_endpointIndex _ _).mpr inside.2⟩
  unfold frontierIndex
  omega

private theorem composition_of_actual_layers
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
    (lowest : data.layers.bounds.ellLo = 1)
    (coverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (labels : ∀ layer : AtomLayer data.layers.bounds,
      NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence)
    (selected : ∀ (layer : AtomLayer data.layers.bounds),
      let start : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
      let embedding := MoleculeData.Section5LayerCutGoverning.particleEmbedding
        data r.moleculeWellFormed layer (labels layer) r.lineParticleEquiv
      ∀ time ≤ tau.1, ∀ particle,
        ((alexanderModifiedDynamicsRegularRealization r.dimension_at_least_two r.epsilon_pos
          (section5CausalReplayGoverning (labels layer))).trajectory
            (fun particle => gamma start (embedding particle))) time particle =
              gamma (time + start) (embedding particle)) :
    equation594NativeLayerReplayComposition r.moleculeWellFormed lowest r.lineParticleEquiv labels
      r.dimension_at_least_two r.epsilon_pos tau (gamma 0) = gamma (associatedTransportTime data tau.1) := by
  let state (count : ℕ) : Configuration d data.incidence.lineCount :=
    fun particle => gamma ((frontierIndex data (r.lineParticleEquiv.symm particle) count : ℕ) * tau.1) particle
  let maps (index : Fin data.layers.bounds.ellHi) :=
    nativeLayerMap r.moleculeWellFormed r.lineParticleEquiv (layerAtIndex data lowest index)
      (labels (layerAtIndex data lowest index)) r.dimension_at_least_two r.epsilon_pos tau
  have step (index : Fin data.layers.bounds.ellHi) : maps index (state index.1) = state (index.1 + 1) := by
    funext particle
    obtain ⟨line, rfl⟩ := r.lineParticleEquiv.surjective particle
    let layer := layerAtIndex data lowest index
    let embedding := MoleculeData.Section5LayerCutGoverning.particleEmbedding
      data r.moleculeWellFormed layer (labels layer) r.lineParticleEquiv
    by_cases occurs : line ∈ data.layers.linesOccurringAt layer
    · have inputs : (fun particle => state index.1 (embedding particle)) =
          (fun particle => gamma (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1)
            (embedding particle)) := by
        funext particle
        let original := (data.layerCutLineEquivIdentity layer).symm ((labels layer).symm particle)
        have included : embedding particle = r.lineParticleEquiv original.1 := rfl
        change gamma ((frontierIndex data (r.lineParticleEquiv.symm (embedding particle)) index.1 : ℕ) * tau.1)
          (embedding particle) = _
        rw [included, Equiv.symm_apply_apply, (frontierIndex_at_occurring lowest index original.1 original.2).1]
        have current : layer.1 - data.layers.bounds.ellLo = index.1 := by
          change index.1 + 1 - data.layers.bounds.ellLo = index.1
          omega
        rw [current]
      change nativeLayerMap r.moleculeWellFormed r.lineParticleEquiv layer (labels layer)
        r.dimension_at_least_two r.epsilon_pos tau (state index.1) (r.lineParticleEquiv line) = _
      simp only [nativeLayerMap, Equiv.symm_apply_apply, dite_eq_left occurs]
      rw [inputs, selected layer tau.1 le_rfl,
        MoleculeData.Section5LayerCutGoverning.particleEmbedding_apply_line]
      change gamma (tau.1 + ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1)
        (r.lineParticleEquiv line) =
          gamma ((frontierIndex data (r.lineParticleEquiv.symm (r.lineParticleEquiv line))
            (index.1 + 1) : ℕ) * tau.1) (r.lineParticleEquiv line)
      rw [Equiv.symm_apply_apply, (frontierIndex_at_occurring lowest index line occurs).2]
      apply congrArg (fun time : ℝ≥0 => gamma time (r.lineParticleEquiv line))
      have current : layer.1 - data.layers.bounds.ellLo = index.1 := by
        change index.1 + 1 - data.layers.bounds.ellLo = index.1
        omega
      rw [current, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    · change nativeLayerMap r.moleculeWellFormed r.lineParticleEquiv layer (labels layer)
        r.dimension_at_least_two r.epsilon_pos tau (state index.1) (r.lineParticleEquiv line) = _
      simp only [nativeLayerMap, Equiv.symm_apply_apply, dite_eq_right occurs]
      change gamma ((frontierIndex data (r.lineParticleEquiv.symm (r.lineParticleEquiv line)) index.1 : ℕ) * tau.1)
        (r.lineParticleEquiv line) = _
      simp only [state, Equiv.symm_apply_apply, frontierIndex_outside lowest index line occurs]
  have initial : equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0) = state 0 := by
    funext particle
    obtain ⟨line, rfl⟩ := r.lineParticleEquiv.surjective particle
    change Kinetic.freeTransport
      (equation593InitialShearDuration data (tau.1 : ℝ)
        (r.lineParticleEquiv.symm (r.lineParticleEquiv line))) (gamma 0 (r.lineParticleEquiv line)) = _
    simp only [state, Equiv.symm_apply_apply, frontierIndex_zero coverage]
    exact (r.actualReduction_initial_and_final_lifespan_shears lowest domain line).1.symm
  have fold (count : ℕ) (bounded : count ≤ data.layers.bounds.ellHi) :
      (List.ofFn (fun index : Fin count => maps ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)).foldl
        (fun phases flow => flow phases)
        (equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0)) = state count := by
    induction count with
    | zero => simpa only [List.ofFn_zero, List.foldl_nil] using initial
    | succ count ih =>
        rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        change maps ⟨count, by omega⟩
          ((List.ofFn (fun index : Fin count => maps ⟨index.1, Nat.lt_of_lt_of_le index.2 (by omega)⟩)).foldl
            (fun phases flow => flow phases)
            (equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0))) = _
        rw [ih (by omega)]
        exact step ⟨count, by omega⟩
  change equation593FinalShear r.lineParticleEquiv (tau.1 : ℝ)
    ((List.ofFn maps).foldl (fun phases flow => flow phases)
      (equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0))) = _
  have all : (List.ofFn maps).foldl (fun phases flow => flow phases)
      (equation593InitialShearMeasurableEquiv r.lineParticleEquiv (tau.1 : ℝ) (gamma 0)) =
        state data.layers.bounds.ellHi := by
    simpa only using fold data.layers.bounds.ellHi le_rfl
  rw [all]
  funext particle
  obtain ⟨line, rfl⟩ := r.lineParticleEquiv.surjective particle
  change Kinetic.freeTransport
    (equation593FinalShearDuration data (tau.1 : ℝ)
      (r.lineParticleEquiv.symm (r.lineParticleEquiv line))) _ = _
  simp only [state, Equiv.symm_apply_apply, frontierIndex_last]
  exact (r.actualReduction_initial_and_final_lifespan_shears lowest domain line).2.symm

/-- On one original ALL-initial conull set, the literal T2 / ordered native
layer flows / T1 composition equals the same certified source's true final
configuration whenever its actual C-reduction satisfies the original strict
D and complete lifespan conditions. This is the physical identity (5.94)
for this explicit causal replay route, before mixed-source identification. -/
theorem ae_actualCertifiedReduction_equation594_nativeLayerComposition
    {d : ℕ} (data : MoleculeData) (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (onlyC : data.IsCMolecule)
    (lowest : data.layers.bounds.ellLo = 1)
    (coverage : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon)
        (source : ModifiedDynamicsCertificate epsilon Pro initial)
        (r : AssociatedTopologicalReduction data epsilon source.trajectory tau.1),
        r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau →
        ∀ labels : ∀ layer : AtomLayer data.layers.bounds,
          NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence,
          equation594NativeLayerReplayComposition r.moleculeWellFormed lowest r.lineParticleEquiv labels
            r.dimension_at_least_two r.epsilon_pos tau initial =
              source.trajectory (associatedTransportTime data tau.1) := by
  filter_upwards [ae_actualCertifiedReduction_all_nativeLayer_selectedReplay data hd positive tau onlyC]
    with initial selected
  intro Pro source r domain labels
  have actual := composition_of_actual_layers r lowest coverage domain labels
    (fun layer => selected Pro source r domain layer (labels layer))
  rwa [source.initial] at actual

end
end Boltzmann.Molecule
