module

public import Boltzmann.HardSphere.Section5PhysicalCreatedCarrierConstruction
public import Boltzmann.HardSphere.Section5PhysicalCreatedIndicatorReadback
public import Boltzmann.HardSphere.Section5PhysicalClusterProductTrajectory

/-!
# Original physical coordinates of the actual created cluster product

The existing created geometric boundary is exactly the canonical boundary
used by the mixed-reduction producer. Its physical-label chart reads the
same actual product at every time and preserves complete physical volume.
These are coordinate identities, with no flow comparison hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem exact_ambient_unique
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (first second : Definition57ExactAmbientRealization N M) : first = second := by
  have included (left right : Definition57ExactAmbientRealization N M) :
      left.particleSet ⊆ right.particleSet := by
    intro label member
    obtain ⟨line, named⟩ := left.lineLabelEquiv.surjective ⟨label, member⟩
    have same : (right.lineLabelEquiv line).1 = label := by
      apply Subtype.ext
      exact (right.label_eq line).trans
        ((left.label_eq line).symm.trans (congrArg (fun value => value.1.1) named))
    exact same ▸ (right.lineLabelEquiv line).2
  have sets := Finset.Subset.antisymm (included first second) (included second first)
  cases first with
  | mk firstSet firstLabels firstRead =>
    cases second with
    | mk secondSet secondLabels secondRead =>
      dsimp only at sets
      subst secondSet
      have labels : firstLabels = secondLabels := by
        apply Equiv.ext
        intro line
        apply Subtype.ext
        apply Subtype.ext
        exact (firstRead line).trans (secondRead line).symm
      subst secondLabels
      rfl

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)

/-- The EXISTING physical created boundary is precisely the canonical
mixed-reduction boundary, with its own actual deletion and original labels. -/
theorem definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels
    (bounds : ∀ line : target.1.data.incidence.Line, target.1.labels line ∈ Finset.Icc 1 N) :
    (definition510PhysicalCreatedCanonicalCarrierBoundary target).toExactBoundary =
      definition57ExactCanonicalCarrierBoundary_of_labels
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        (definition510PhysicalCreatedCanonicalCarrierBoundary target).clusters.globalDeletion
        bounds target.1.labels.injective := by
  have ambient := exact_ambient_unique
    (definition510Equation525PhysicalCreatedTargetExactAmbientRealization target)
    (definition57ExactCanonicalAmbientRealization
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) bounds target.1.labels.injective)
  unfold Definition510Equation525PhysicalCreatedCarrierBoundary.toExactBoundary
  rw [ambient]
  rfl

/-- The existing complete physical-label input chart preserves volume. -/
theorem measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv (d : ℕ) :
    MeasurePreserving (definition510PhysicalCreatedCanonicalInputEquiv target d) := by
  unfold definition510PhysicalCreatedCanonicalInputEquiv
  exact volume_measurePreserving_piCongrLeft _ _

/-- The existing chart reads exactly the original label of each line. -/
theorem definition510PhysicalCreatedCanonicalInputEquiv_apply_line
    (d : ℕ) (initial : Definition51FullConfiguration d N) (line : target.1.data.incidence.Line) :
    definition510PhysicalCreatedCanonicalInputEquiv target d initial (Identity.equivFin line) =
      initial ((definition510Equation525PhysicalCreatedTargetExactAmbientRealization target).lineLabelEquiv line).1 := by
  let ambient := definition510Equation525PhysicalCreatedTargetExactAmbientRealization target
  let labels : Fin target.1.data.incidence.lineCount ≃ Definition46ParticleLabel N :=
    (Identity.equivFin.symm.trans ambient.lineLabelEquiv).trans
      { toFun := Subtype.val
        invFun := fun label => ⟨label, by
          rw [definition510Equation525PhysicalCreatedTargetExactAmbientRealization_particleSet]
          exact Finset.mem_univ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin target.1.data.incidence.lineCount => PhasePoint d)
    labels.symm initial (labels (Identity.equivFin line))
  rw [labels.symm_apply_apply] at read
  apply read.trans
  exact congrArg (fun current : target.1.data.incidence.Line => initial (ambient.lineLabelEquiv current).1)
    ((Identity.equivFin : target.1.data.incidence.Line ≃ Fin target.1.data.incidence.lineCount).symm_apply_apply line)

/-- The original chart of the SAME ambient product is its original-line
trajectory at every time, including zero and the terminal endpoint. -/
theorem definition510PhysicalCreatedCanonicalInputEquiv_clusterProduct
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0) :
    definition510PhysicalCreatedCanonicalInputEquiv target d
        (definition51AmbientComposedPartialFlowMap truncated.partialDynamics
          (definition57PhysicalClusterSubsets
            (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
            boundary.toExactBoundary) time initial) =
      definition57PhysicalClusterProductTrajectory
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        boundary.toExactBoundary truncated initial time := by
  funext particle
  obtain ⟨line, rfl⟩ := (Identity.equivFin : target.1.data.incidence.Line ≃
    Fin target.1.data.incidence.lineCount).surjective particle
  rw [definition510PhysicalCreatedCanonicalInputEquiv_apply_line]
  unfold definition57PhysicalClusterProductTrajectory
  exact congrArg (fun current : target.1.data.incidence.Line =>
    definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        boundary.toExactBoundary) time initial
      ((definition510Equation525PhysicalCreatedTargetExactAmbientRealization target).lineLabelEquiv current).1)
    ((Identity.equivFin : target.1.data.incidence.Line ≃ Fin target.1.data.incidence.lineCount).symm_apply_apply line).symm

/-- The SAME product starts at the existing complete physical input chart. -/
theorem definition510PhysicalCreatedClusterProduct_zero
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target)
    (initial : Definition51FullConfiguration d N) :
    definition57PhysicalClusterProductTrajectory
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        boundary.toExactBoundary truncated initial 0 =
      definition510PhysicalCreatedCanonicalInputEquiv target d initial := by
  rw [← definition510PhysicalCreatedCanonicalInputEquiv_clusterProduct]
  rw [definition51AmbientComposedPartialFlowMap_zero]

end
end Boltzmann.HardSphere
