module

public import Boltzmann.HardSphere.ExactPenroseEquation517ComplementCarrier
public import Boltzmann.HardSphere.ExactPenroseEquation510
public import Boltzmann.HardSphere.PartialDynamicsDisjointOperators

/-!
# Physical retained and complementary carriers for equation (5.17)

Equation (5.17) uses two disjoint physical particle sets: `p(M)` for the
retained molecule and `[N] \ p(M)` for the complementary truncated flow.
This file packages the exact retained representatives on the one-layer and
ambient carriers used by equations (5.10) and (5.29), and proves that the
discarded molecule constructed from an equation-(5.26) fiber occupies the
literal complementary particle set.

The final section gives the exact full-configuration flow map and linear
fiber-sum operator denoted by `S_[N]\p(M)^(Lambda,Gamma)` in (5.17).
Universal summability is an explicit input to the linear-operator wrapper;
it is not inferred from the finite particle carrier.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Retained representatives on exact one-layer carriers -/

/-- A retained regular equation-(5.17) index on Definition 5.7's exact
one-layer molecule carrier. -/
def Definition510Equation517RegularRetainedIndex.toOneLayerMolecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters) : Definition57OneLayerMolecule ell where
  molecule := retained.1
  layer_positive := retained.2.1.1.1
  lowestLayer_eq := retained.2.1.1.2.1.1
  highestLayer_eq := retained.2.1.1.2.1.2

@[simp]
theorem Definition510Equation517RegularRetainedIndex.toOneLayerMolecule_molecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters) :
    retained.toOneLayerMolecule.molecule = retained.1 :=
  rfl

/-- A retained error equation-(5.17) index on the same one-layer carrier.
The saturated-component clause remains part of the index predicate. -/
def Definition510Equation517ErrorRetainedIndex.toOneLayerMolecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) : Definition57OneLayerMolecule ell where
  molecule := retained.1
  layer_positive := retained.2.1.1.1
  lowestLayer_eq := retained.2.1.1.2.1.1
  highestLayer_eq := retained.2.1.1.2.1.2

@[simp]
theorem Definition510Equation517ErrorRetainedIndex.toOneLayerMolecule_molecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    retained.toOneLayerMolecule.molecule = retained.1 :=
  rfl

/-! ## Exact ambient realizations of the retained particle set -/

/-- The physical labels of a regular retained representative give the exact
ambient realization required by the equation-(5.10) carrier boundary. -/
def Definition510Equation517RegularRetainedIndex.toExactAmbientRealization
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters) :
    Definition57ExactAmbientRealization N retained.toOneLayerMolecule where
  particleSet :=
    definition510Equation517LabeledMoleculeParticleSubset N retained.1
  lineLabelEquiv :=
    definition510Equation517LabeledMoleculeLineLabelEquiv
      retained.1 retained.2.2
  label_eq := fun _ ↦ rfl

@[simp]
theorem Definition510Equation517RegularRetainedIndex.toExactAmbientRealization_particleSet
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters) :
    retained.toExactAmbientRealization.particleSet =
      definition510Equation517LabeledMoleculeParticleSubset N retained.1 :=
  rfl

@[simp]
theorem Definition510Equation517RegularRetainedIndex.toExactAmbientRealization_label_value
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters)
    (line : retained.1.data.incidence.Line) :
    (retained.toExactAmbientRealization.lineLabelEquiv line).1.1 =
      retained.1.labels line :=
  rfl

/-- The corresponding exact ambient realization for an error retained
representative. -/
def Definition510Equation517ErrorRetainedIndex.toExactAmbientRealization
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition57ExactAmbientRealization N retained.toOneLayerMolecule where
  particleSet :=
    definition510Equation517LabeledMoleculeParticleSubset N retained.1
  lineLabelEquiv :=
    definition510Equation517LabeledMoleculeLineLabelEquiv
      retained.1 retained.2.2
  label_eq := fun _ ↦ rfl

@[simp]
theorem Definition510Equation517ErrorRetainedIndex.toExactAmbientRealization_particleSet
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    retained.toExactAmbientRealization.particleSet =
      definition510Equation517LabeledMoleculeParticleSubset N retained.1 :=
  rfl

@[simp]
theorem Definition510Equation517ErrorRetainedIndex.toExactAmbientRealization_label_value
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters)
    (line : retained.1.data.incidence.Line) :
    (retained.toExactAmbientRealization.lineLabelEquiv line).1.1 =
      retained.1.labels line :=
  rfl

/-! ## Exact retained/complement partition -/

/-- The literal complement `[N] \ p(M)` associated with a labeled retained
molecule.  The subtraction is inside the one-based label carrier `[N]`. -/
def definition510Equation517ComplementParticleSubset
    (N : ℕ) (retained : LabeledMolecule) : Definition51ParticleSubset N :=
  Finset.univ \
    definition510Equation517LabeledMoleculeParticleSubset N retained

@[simp]
theorem mem_definition510Equation517ComplementParticleSubset_iff
    {N : ℕ} (retained : LabeledMolecule)
    (label : Definition46ParticleLabel N) :
    label ∈ definition510Equation517ComplementParticleSubset N retained ↔
      label.1 ∉ retained.labels.labelSet := by
  simp [definition510Equation517ComplementParticleSubset]

/-- A discarded complement over a regular retained index occupies exactly
the physical particle set `[N] \ p(M)`. -/
theorem Definition510Equation517DiscardedComplementFiber.regular_particleSet_eq_complement
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1) :
    (discarded.toOneLayerCMolecule
        retained.toOneLayerMolecule.layer_positive).particleSet =
      definition510Equation517ComplementParticleSubset N retained.1 :=
  discarded.toOneLayerCMolecule_particleSet_eq_compl
    retained.toOneLayerMolecule.layer_positive

/-- The retained and discarded physical particle sets in the regular branch
are disjoint. -/
theorem Definition510Equation517DiscardedComplementFiber.regular_particleSets_disjoint
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1) :
    Disjoint retained.toExactAmbientRealization.particleSet
      (discarded.toOneLayerCMolecule
        retained.toOneLayerMolecule.layer_positive).particleSet := by
  rw [retained.toExactAmbientRealization_particleSet,
    discarded.regular_particleSet_eq_complement retained]
  exact Finset.disjoint_sdiff

/-- The retained and discarded physical particle sets in the regular branch
cover all of `[N]`. -/
theorem Definition510Equation517DiscardedComplementFiber.regular_particleSets_cover
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1) :
    retained.toExactAmbientRealization.particleSet ∪
        (discarded.toOneLayerCMolecule
          retained.toOneLayerMolecule.layer_positive).particleSet =
      Finset.univ := by
  rw [retained.toExactAmbientRealization_particleSet,
    discarded.regular_particleSet_eq_complement retained,
    definition510Equation517ComplementParticleSubset]
  exact Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- The same literal complement identity for the error retained branch. -/
theorem Definition510Equation517DiscardedComplementFiber.error_particleSet_eq_complement
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1) :
    (discarded.toOneLayerCMolecule
        retained.toOneLayerMolecule.layer_positive).particleSet =
      definition510Equation517ComplementParticleSubset N retained.1 :=
  discarded.toOneLayerCMolecule_particleSet_eq_compl
    retained.toOneLayerMolecule.layer_positive

/-- The retained and discarded particle sets in the error branch are
disjoint. -/
theorem Definition510Equation517DiscardedComplementFiber.error_particleSets_disjoint
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1) :
    Disjoint retained.toExactAmbientRealization.particleSet
      (discarded.toOneLayerCMolecule
        retained.toOneLayerMolecule.layer_positive).particleSet := by
  rw [retained.toExactAmbientRealization_particleSet,
    discarded.error_particleSet_eq_complement retained]
  exact Finset.disjoint_sdiff

/-- The retained and discarded particle sets in the error branch cover all
of `[N]`. -/
theorem Definition510Equation517DiscardedComplementFiber.error_particleSets_cover
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1) :
    retained.toExactAmbientRealization.particleSet ∪
        (discarded.toOneLayerCMolecule
          retained.toOneLayerMolecule.layer_positive).particleSet =
      Finset.univ := by
  rw [retained.toExactAmbientRealization_particleSet,
    discarded.error_particleSet_eq_complement retained,
    definition510Equation517ComplementParticleSubset]
  exact Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-! ## The exact complementary truncated-flow operator -/

/-- The full-configuration point map denoted by
`H_[N]\p(M)^(Lambda,Gamma)(t)`: only complementary coordinates evolve. -/
def definition510Equation517ComplementFlowMap
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : LabeledMolecule) (time : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  definition51ExtendedPartialFlowMap truncated.partialDynamics
    (definition510Equation517ComplementParticleSubset N retained) time

/-- For a regular retained index, the complementary flow is literally the
partial flow on the particle set carried by every discarded fiber element. -/
theorem definition510Equation517ComplementFlowMap_eq_regularDiscardedParticleSet
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {parameters : Definition57Parameters}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1)
    (time : ℝ≥0) :
    definition510Equation517ComplementFlowMap
        truncated retained.1 time =
      definition51ExtendedPartialFlowMap truncated.partialDynamics
        (discarded.toOneLayerCMolecule
          retained.toOneLayerMolecule.layer_positive).particleSet time := by
  rw [discarded.regular_particleSet_eq_complement retained]
  rfl

/-- The analogous exact particle-set identification for the error branch. -/
theorem definition510Equation517ComplementFlowMap_eq_errorDiscardedParticleSet
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {parameters : Definition57Parameters}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1)
    (time : ℝ≥0) :
    definition510Equation517ComplementFlowMap
        truncated retained.1 time =
      definition51ExtendedPartialFlowMap truncated.partialDynamics
        (discarded.toOneLayerCMolecule
          retained.toOneLayerMolecule.layer_positive).particleSet time := by
  rw [discarded.error_particleSet_eq_complement retained]
  rfl

/-- Universal signed-fiber summability for the complementary partial flow.
This is the analytic input needed to expose it as a linear endomorphism on
all real-valued densities. -/
def Definition510Equation517ComplementFlowUniversallySummable
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : LabeledMolecule) (time : ℝ≥0) : Prop :=
  Definition55FlowUniversallySummable
    (definition510Equation517ComplementFlowMap truncated retained time)

/-- The exact linear fiber-sum operator
`S_[N]\p(M)^(Lambda,Gamma)(t)` on the common ambient phase carrier. -/
def definition510Equation517ComplementFlowLinearOperator
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : LabeledMolecule) (time : ℝ≥0)
    (summable : Definition510Equation517ComplementFlowUniversallySummable
      truncated retained time) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition55FlowLinearOperator
    (definition510Equation517ComplementFlowMap truncated retained time)
    summable

@[simp]
theorem definition510Equation517ComplementFlowLinearOperator_apply
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : LabeledMolecule) (time : ℝ≥0)
    (summable : Definition510Equation517ComplementFlowUniversallySummable
      truncated retained time)
    (f : Definition57Function (Definition51FullConfiguration d N)) :
    definition510Equation517ComplementFlowLinearOperator
        truncated retained time summable f =
      definition55FlowOperator
        (definition510Equation517ComplementFlowMap truncated retained time)
        f (summable f) :=
  rfl

end

end Boltzmann.HardSphere
