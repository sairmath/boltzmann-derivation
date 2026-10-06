module

public import Boltzmann.HardSphere.Section5CausalAEComponentComparison

/-!
# Actual partial dynamics and the literal Definition 5.3 molecule event

Every particle subset uses the actual regular Alexander representative of
Chapter 4's causal particle-count rule. One full-configuration conull set
supplies genuine certificates for all subsets and all observation times.
The raw representatives retain their existing exceptional fallback.

The molecule event below is the literal Definition 5.3 condition, including
Footnote 7's prohibition of every unrepresented precollision. It is a
condition on the selected trajectory, not an assertion that every truncated
trajectory satisfies that condition. No initial-configuration partition,
interaction multiplier, or total certified realization is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ)

/-- The actual regular realization on a literal particle subset. Its
certificates are required only outside its genuine exceptional set. -/
def subsetRealization (lambda : Definition51ParticleSubset N) :
    ModifiedDynamicsRegularRealization epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma :
        ModifiedGoverningProperty d (Fintype.card (Definition51SubsetLabel lambda)) epsilon) :=
  alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)

/-- The actual subset trajectory in the canonical finite particle chart. -/
def subsetRawTrajectory (lambda : Definition51ParticleSubset N)
    (initial : Definition51PartialConfiguration d lambda) :
    RawTrajectory d (Fintype.card (Definition51SubsetLabel lambda)) :=
  (subsetRealization hd positive Lambda Gamma lambda).trajectory
    (definition51SubsetConfigurationEquiv d lambda initial)

/-- The same actual trajectory in the paper's literal subset labels. -/
def partialTrajectory (lambda : Definition51ParticleSubset N)
    (initial : Definition51PartialConfiguration d lambda) :
    ℝ≥0 → Definition51PartialConfiguration d lambda :=
  fun time => (definition51SubsetConfigurationEquiv d lambda).symm
    (subsetRawTrajectory hd positive Lambda Gamma lambda initial time)

/-- The selected raw subset representative starts at the given input,
including on its exceptional fallback. -/
theorem subsetRawTrajectory_zero (lambda : Definition51ParticleSubset N)
    (initial : Definition51PartialConfiguration d lambda) :
    subsetRawTrajectory hd positive Lambda Gamma lambda initial 0 =
      definition51SubsetConfigurationEquiv d lambda initial :=
  (subsetRealization hd positive Lambda Gamma lambda).trajectory_zero _

/-- Disjoint actual subset dynamics act coordinatewise; coordinates outside
the selected union are frozen, as in Definition 5.1(3). -/
def ambientComposedPartialFlowMap {k : ℕ}
    (subsets : Definition51DisjointParticleSubsets N k) (time : ℝ≥0) :
    Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
  fun initial label => by
    classical
    by_cases active : ∃ index : Fin k, label ∈ subsets.subset index
    · let index := Classical.choose active
      exact partialTrajectory hd positive Lambda Gamma (subsets.subset index)
        (definition51RestrictConfiguration (subsets.subset index) initial) time
        ⟨label, Classical.choose_spec active⟩
    · exact initial label

/-- On each selected block the composition is exactly its own actual
subset trajectory, independently of the choice used in its definition. -/
theorem ambientComposedPartialFlowMap_apply_mem {k : ℕ}
    (subsets : Definition51DisjointParticleSubsets N k) (time : ℝ≥0)
    (initial : Definition51FullConfiguration d N) (index : Fin k)
    (label : Definition46ParticleLabel N) (member : label ∈ subsets.subset index) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma subsets time initial label =
      partialTrajectory hd positive Lambda Gamma (subsets.subset index)
        (definition51RestrictConfiguration (subsets.subset index) initial) time ⟨label, member⟩ := by
  classical
  rw [ambientComposedPartialFlowMap]
  split
  next active =>
    have chosen_eq : Classical.choose active = index :=
      subsets.index_unique (Classical.choose_spec active) member
    subst index
    rfl
  next inactive => exact False.elim (inactive ⟨index, member⟩)

/-- The full ambient product starts at the actual original input. -/
theorem ambientComposedPartialFlowMap_zero {k : ℕ}
    (subsets : Definition51DisjointParticleSubsets N k)
    (initial : Definition51FullConfiguration d N) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma subsets 0 initial = initial := by
  funext label
  unfold ambientComposedPartialFlowMap
  split
  next active =>
    simp only [partialTrajectory, subsetRawTrajectory_zero, Equiv.symm_apply_apply,
      definition51RestrictConfiguration]
  next inactive => rfl

include positive in
/-- One full-initial conull set puts the original full configuration and
ALL canonical subset inputs outside the actual Alexander exceptional sets. -/
theorem ae_allSubsetInitials_good :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      definition51FullConfigurationEquiv d N initial ∉
        alexanderDynamicalExceptionalSet d N epsilon ∧
      ∀ lambda : Definition51ParticleSubset N,
        definition51SubsetConfigurationEquiv d lambda
            (definition51RestrictConfiguration lambda initial) ∉
          alexanderDynamicalExceptionalSet d
            (Fintype.card (Definition51SubsetLabel lambda)) epsilon := by
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  have regularAE (M : ℕ) :
      ∀ᵐ Z : Boltzmann.Configuration d M ∂volume,
        Z ∉ alexanderDynamicalExceptionalSet d M epsilon :=
    measure_eq_zero_iff_ae_notMem.mp (volume_alexanderDynamicalExceptionalSet positive)
  have fullAE := (measurePreserving_definition51FullConfigurationEquiv
    d N).quasiMeasurePreserving.ae (regularAE N)
  have subsetsAE : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ lambda : Definition51ParticleSubset N,
        definition51SubsetConfigurationEquiv d lambda
            (definition51RestrictConfiguration lambda initial) ∉
          alexanderDynamicalExceptionalSet d
            (Fintype.card (Definition51SubsetLabel lambda)) epsilon := by
    rw [ae_all_iff]
    intro lambda
    letI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d lambda)) := by
      rw [volume_pi]
      exact Measure.pi.sigmaFinite _
    letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) := by
      rw [volume_pi]
      exact Measure.pi.sigmaFinite _
    have split := (measurePreserving_definition51SplitConfigurationMeasurableEquiv
      d lambda).quasiMeasurePreserving
    have selected := MeasureTheory.QuasiMeasurePreserving.fst split
    have composed := (measurePreserving_definition51SubsetConfigurationEquiv
      d lambda).quasiMeasurePreserving.comp selected
    simpa only [Function.comp_def, definition51SplitConfigurationMeasurableEquiv_apply,
      definition51SplitConfiguration, Equiv.coe_fn_mk] using
      composed.ae (regularAE (Fintype.card (Definition51SubsetLabel lambda)))
  exact fullAE.and subsetsAE

/-- On ONE full-initial conull set, every subset has a genuine certificate
whose trajectory is exactly the selected raw trajectory, regular at ALL
observation times. Neither a total certificate family nor flow equality is
supplied as an input. -/
theorem ae_allSubset_certificates :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ lambda : Definition51ParticleSubset N,
        ∃ certificate : ModifiedDynamicsCertificate epsilon
            (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
            (definition51SubsetConfigurationEquiv d lambda
              (definition51RestrictConfiguration lambda initial)),
          certificate.trajectory = subsetRawTrajectory hd positive Lambda Gamma lambda
            (definition51RestrictConfiguration lambda initial) ∧
          ∀ query : ℝ≥0, RegularTrajectoryOn epsilon certificate.trajectory query := by
  filter_upwards [ae_allSubsetInitials_good (N := N) positive] with initial good
  intro lambda
  let realization := subsetRealization hd positive Lambda Gamma lambda
  let certificate := realization.certificate _ (good.2 lambda)
  refine ⟨certificate, ?_, ?_⟩
  · exact (realization.extendTrajectory_eq_certificate (fun point _ => point) (good.2 lambda)).symm
  · intro query
    exact certificate.regularTrajectoryOn_of_notMem_exceptional (good.2 lambda) query

/-- The actual partial trajectory written in the molecule's own particle
line chart; no new dynamics or certificate choice is introduced. -/
def moleculePartialTrajectory {ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) :
    RawTrajectory d M.data.incidence.lineCount :=
  fun time => (finiteLabelConfigurationEquiv M.lineToSubsetIndexEquiv).symm
    (subsetRawTrajectory hd positive Lambda Gamma M.particleSet
      (definition51RestrictConfiguration M.particleSet initial) time)

/-- Initial values in the molecule chart are the literal restricted input. -/
theorem moleculePartialTrajectory_zero {ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (initial : Definition51FullConfiguration d N) :
    moleculePartialTrajectory hd positive Lambda Gamma M initial 0 =
      (finiteLabelConfigurationEquiv M.lineToSubsetIndexEquiv).symm
        (definition51SubsetConfigurationEquiv d M.particleSet
          (definition51RestrictConfiguration M.particleSet initial)) := by
  rw [moleculePartialTrajectory, subsetRawTrajectory_zero]

/-- The literal Definition 5.3(1) witness parameterized by its actual
trajectory. The last field is exactly Footnote 7, without a truncated-gate
antecedent and without any claim that truncation automatically supplies it. -/
structure MoleculeReductionWitness {ell : ℕ} (tau : ℝ≥0)
    (M : Definition53OneLayerCMolecule N ell)
    (gamma : RawTrajectory d M.data.incidence.lineCount) where
  reduction : AssociatedTopologicalReduction M.data epsilon gamma tau
  particleLines : Definition53ReductionMatchesParticleLines M reduction
  noUnexpectedPrecollisions : ∀ (time : ℝ≥0)
      (pair : DistinctParticlePair M.data.incidence.lineCount),
    time ∈ Set.Icc 0 tau → ParticlePairPrecollisionalAt epsilon gamma time pair →
      Definition53PrecollisionRepresentedByMolecule M reduction time pair

/-- Original Definition 5.3(1) as a condition on a specified trajectory. -/
def MoleculeEvent {ell : ℕ} (tau : ℝ≥0) (M : Definition53OneLayerCMolecule N ell)
    (gamma : RawTrajectory d M.data.incidence.lineCount) : Prop :=
  Nonempty (MoleculeReductionWitness (epsilon := epsilon) tau M gamma)

/-- The literal original event evaluated on the actual subset dynamics.
This definition does not assert the equation-(5.2) partition producer. -/
def actualMoleculeEvent {ell : ℕ} (tau : ℝ≥0) (M : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) : Prop :=
  MoleculeEvent (epsilon := epsilon) tau M
    (moleculePartialTrajectory hd positive Lambda Gamma M initial)

end
end Boltzmann.HardSphere.Section5ActualAE
