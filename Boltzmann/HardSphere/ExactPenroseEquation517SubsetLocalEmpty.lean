module

public import Boltzmann.HardSphere.ExactPenroseEquation517SubsetLocalLemma56

/-!
# The empty active-subset branch in equation (5.17)

If the retained molecule already uses every ambient particle label, its
complementary particle set is empty.  Definition 5.1 then evolves no
coordinate: the extended partial flow is the identity map at every time.

This file proves the corresponding fiber-sum statement without assuming
injectivity, measure preservation, or universal summability of a physical
nonempty flow.  An identity map has a singleton fiber, so its signed fiber
sum is universally summable and its linear operator is literally the
identity operator.

The construction of an empty labeled C-molecule and the uniqueness of the
zero-component family are separate carrier questions and are not asserted
here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-! ## Identity-flow fiber sums -/

/-- The fiber of the identity point map over one output is a subsingleton. -/
theorem definition510Equation517IdentityFlowPreimage_subsingleton
    {X : Type*} (output : X) :
    Subsingleton (Definition55FlowPreimage (id : X → X) output) := by
  constructor
  intro first second
  apply Subtype.ext
  exact first.2.trans second.2.symm

/-- Every real-valued fiber sum of the identity point map converges because
the fiber contains exactly one input. -/
theorem definition510Equation517IdentityFlowUniversallySummable
    {X : Type*} :
    Definition55FlowUniversallySummable (id : X → X) := by
  intro f output
  letI : Subsingleton
      (Definition55FlowPreimage (id : X → X) output) :=
    definition510Equation517IdentityFlowPreimage_subsingleton output
  exact Summable.of_finite

/-- The honest linear fiber-sum operator of the identity point map is the
identity linear operator on real-valued functions. -/
theorem definition510Equation517IdentityFlowLinearOperator_eq_id
    {X : Type*} :
    definition55FlowLinearOperator (id : X → X)
        definition510Equation517IdentityFlowUniversallySummable =
      LinearMap.id := by
  apply LinearMap.ext
  intro f
  funext output
  rw [definition55FlowLinearOperator_apply,
    definition55FlowOperator_eq_tsum, tsum_subtype]
  rw [tsum_eq_single output]
  · simp [definition55FlowPreimageSet]
  · intro other hne
    simp [definition55FlowPreimageSet, hne]

/-! ## Empty subset-local dynamics -/

/-- Extending a partial flow on the empty particle set freezes every ambient
coordinate, at every elapsed time. -/
theorem definition510Equation517SubsetLocalFlowMap_empty
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0) :
    definition510Equation517SubsetLocalFlowMap truncated ∅ time = id := by
  funext z0 label
  exact definition51ExtendedPartialFlowMap_apply_not_mem
    truncated.partialDynamics ∅ time z0 label (by simp)

/-- Universal signed-fiber summability is automatic on the empty active
subset because its extended point map is the identity. -/
theorem definition510Equation517SubsetLocalFlowUniversallySummable_empty
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0) :
    Definition510Equation517SubsetLocalFlowUniversallySummable
      truncated ∅ time := by
  rw [Definition510Equation517SubsetLocalFlowUniversallySummable,
    definition510Equation517SubsetLocalFlowMap_empty]
  exact definition510Equation517IdentityFlowUniversallySummable

/-- The subset-local flow operator for no active particles is literally the
identity on ambient densities. -/
theorem definition510Equation517SubsetLocalFlowLinearOperator_empty
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0) :
    definition510Equation517SubsetLocalFlowLinearOperator
        truncated ∅ time
          (definition510Equation517SubsetLocalFlowUniversallySummable_empty
            truncated time) =
      LinearMap.id := by
  change definition55FlowLinearOperator
      (definition510Equation517SubsetLocalFlowMap truncated ∅ time)
        (definition510Equation517SubsetLocalFlowUniversallySummable_empty
          truncated time) = LinearMap.id
  calc
    definition55FlowLinearOperator
        (definition510Equation517SubsetLocalFlowMap truncated ∅ time)
          (definition510Equation517SubsetLocalFlowUniversallySummable_empty
            truncated time) =
        definition55FlowLinearOperator (id :
          Definition51FullConfiguration d N →
            Definition51FullConfiguration d N)
          definition510Equation517IdentityFlowUniversallySummable :=
      definition55FlowLinearOperator_eq_of_flow_eq
        (definition510Equation517SubsetLocalFlowMap_empty truncated time)
        (definition510Equation517SubsetLocalFlowUniversallySummable_empty
          truncated time)
        definition510Equation517IdentityFlowUniversallySummable
    _ = LinearMap.id :=
      definition510Equation517IdentityFlowLinearOperator_eq_id

/-! ## Zero-component products -/

/-- An indexed local family with zero components can cover only the empty
active particle set. -/
theorem Definition510Equation517SubsetLocalIndexedComponentFamily.active_eq_empty_of_zero
    {N ell : ℕ} {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := 0) IsComponent) :
    active = ∅ := by
  rw [← family.particleSubsets_cover]
  simp

/-- The ambient product of zero component partial flows is the identity. -/
theorem definition510Equation517SubsetLocalComponentPartialProductFlowMap_zero
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := 0) IsComponent)
    (time : ℝ≥0) :
    definition510Equation517SubsetLocalComponentPartialProductFlowMap
        truncated family time = id := by
  funext z0 label
  apply
    definition510Equation517SubsetLocalComponentPartialProductFlowMap_apply_not_mem
  rw [family.active_eq_empty_of_zero]
  simp

/-- The ambient product of zero certified molecule-prescribed component
flows is the identity, independently of the supplied empty family of
predicate-indexed certificates. -/
theorem definition510Equation517SubsetLocalMoleculeProductFlowMap_zero
    {d N ell : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := 0) IsComponent}
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed)
    (time : ℝ≥0) :
    definition510Equation517SubsetLocalMoleculeProductFlowMap
        prescribed time = id := by
  funext z0 label
  apply
    definition510Equation517SubsetLocalMoleculeProductFlowMap_apply_not_mem
  rw [family.active_eq_empty_of_zero]
  simp

/-- Universal signed-fiber summability of the zero-component partial-flow
product follows from its exact identity point map. -/
theorem definition510Equation517SubsetLocalComponentPartialProductUniversallySummable_zero
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := 0) IsComponent)
    (time : ℝ≥0) :
    Definition55FlowUniversallySummable
      (definition510Equation517SubsetLocalComponentPartialProductFlowMap
        truncated family time) := by
  rw [definition510Equation517SubsetLocalComponentPartialProductFlowMap_zero]
  exact definition510Equation517IdentityFlowUniversallySummable

/-- The honest linear transport associated with the zero-component partial-
flow product is the identity operator. -/
theorem definition510Equation517SubsetLocalComponentPartialProductLinearOperator_zero
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := 0) IsComponent)
    (time : ℝ≥0) :
    definition55FlowLinearOperator
        (definition510Equation517SubsetLocalComponentPartialProductFlowMap
          truncated family time)
        (definition510Equation517SubsetLocalComponentPartialProductUniversallySummable_zero
          truncated family time) =
      LinearMap.id := by
  calc
    definition55FlowLinearOperator
        (definition510Equation517SubsetLocalComponentPartialProductFlowMap
          truncated family time)
        (definition510Equation517SubsetLocalComponentPartialProductUniversallySummable_zero
          truncated family time) =
        definition55FlowLinearOperator (id :
          Definition51FullConfiguration d N →
            Definition51FullConfiguration d N)
          definition510Equation517IdentityFlowUniversallySummable :=
      definition55FlowLinearOperator_eq_of_flow_eq
        (definition510Equation517SubsetLocalComponentPartialProductFlowMap_zero
          truncated family time)
        (definition510Equation517SubsetLocalComponentPartialProductUniversallySummable_zero
          truncated family time)
        definition510Equation517IdentityFlowUniversallySummable
    _ = LinearMap.id :=
      definition510Equation517IdentityFlowLinearOperator_eq_id

/-- Universal signed-fiber summability of the zero-component molecule-flow
product also follows from its exact identity point map. -/
theorem definition510Equation517SubsetLocalMoleculeProductUniversallySummable_zero
    {d N ell : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := 0) IsComponent}
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed)
    (time : ℝ≥0) :
    Definition55FlowUniversallySummable
      (definition510Equation517SubsetLocalMoleculeProductFlowMap
        prescribed time) := by
  rw [definition510Equation517SubsetLocalMoleculeProductFlowMap_zero]
  exact definition510Equation517IdentityFlowUniversallySummable

/-- The honest linear transport associated with the zero-component
molecule-product point map is the identity operator. -/
theorem definition510Equation517SubsetLocalMoleculeProductLinearOperator_zero
    {d N ell : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := 0) IsComponent}
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed)
    (time : ℝ≥0) :
    definition55FlowLinearOperator
        (definition510Equation517SubsetLocalMoleculeProductFlowMap
          prescribed time)
        (definition510Equation517SubsetLocalMoleculeProductUniversallySummable_zero
          prescribed time) =
      LinearMap.id := by
  calc
    definition55FlowLinearOperator
        (definition510Equation517SubsetLocalMoleculeProductFlowMap
          prescribed time)
        (definition510Equation517SubsetLocalMoleculeProductUniversallySummable_zero
          prescribed time) =
        definition55FlowLinearOperator (id :
          Definition51FullConfiguration d N →
            Definition51FullConfiguration d N)
          definition510Equation517IdentityFlowUniversallySummable :=
      definition55FlowLinearOperator_eq_of_flow_eq
        (definition510Equation517SubsetLocalMoleculeProductFlowMap_zero
          prescribed time)
        (definition510Equation517SubsetLocalMoleculeProductUniversallySummable_zero
          prescribed time)
        definition510Equation517IdentityFlowUniversallySummable
    _ = LinearMap.id :=
      definition510Equation517IdentityFlowLinearOperator_eq_id

/-! ## The full-retained specialization -/

/-- If a retained molecule uses every physical label in `[N]`, its literal
complement inside the ambient particle carrier is empty. -/
theorem definition510Equation517ComplementParticleSubset_eq_empty_of_labelSet_eq
    {N : ℕ} (retained : Boltzmann.Molecule.LabeledMolecule)
    (labels_eq : retained.labels.labelSet = Finset.Icc 1 N) :
    definition510Equation517ComplementParticleSubset N retained = ∅ := by
  ext label
  simp [definition510Equation517ComplementParticleSubset,
    definition510Equation517LabeledMoleculeParticleSubset,
    labels_eq]

/-- The complementary point map is the identity when the retained molecule
already carries all ambient labels. -/
theorem definition510Equation517ComplementFlowMap_eq_id_of_labelSet_eq
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Boltzmann.Molecule.LabeledMolecule)
    (labels_eq : retained.labels.labelSet = Finset.Icc 1 N)
    (time : ℝ≥0) :
    definition510Equation517ComplementFlowMap truncated retained time = id := by
  rw [definition510Equation517ComplementFlowMap,
    definition510Equation517ComplementParticleSubset_eq_empty_of_labelSet_eq
      retained labels_eq]
  funext z0 label
  exact definition51ExtendedPartialFlowMap_apply_not_mem
    truncated.partialDynamics ∅ time z0 label (by simp)

/-- Universal fiber summability of the complementary flow follows without a
physical analytic premise in the full-retained branch. -/
theorem definition510Equation517ComplementFlowUniversallySummable_of_labelSet_eq
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Boltzmann.Molecule.LabeledMolecule)
    (labels_eq : retained.labels.labelSet = Finset.Icc 1 N)
    (time : ℝ≥0) :
    Definition510Equation517ComplementFlowUniversallySummable
      truncated retained time := by
  rw [Definition510Equation517ComplementFlowUniversallySummable,
    definition510Equation517ComplementFlowMap_eq_id_of_labelSet_eq
      truncated retained labels_eq time]
  exact definition510Equation517IdentityFlowUniversallySummable

/-- In the full-retained branch, the complementary transport operator is
the identity on ambient densities. -/
theorem definition510Equation517ComplementFlowLinearOperator_eq_id_of_labelSet_eq
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Boltzmann.Molecule.LabeledMolecule)
    (labels_eq : retained.labels.labelSet = Finset.Icc 1 N)
    (time : ℝ≥0) :
    definition510Equation517ComplementFlowLinearOperator
        truncated retained time
          (definition510Equation517ComplementFlowUniversallySummable_of_labelSet_eq
            truncated retained labels_eq time) =
      LinearMap.id := by
  change definition55FlowLinearOperator
      (definition510Equation517ComplementFlowMap truncated retained time)
        (definition510Equation517ComplementFlowUniversallySummable_of_labelSet_eq
          truncated retained labels_eq time) = LinearMap.id
  calc
    definition55FlowLinearOperator
        (definition510Equation517ComplementFlowMap truncated retained time)
          (definition510Equation517ComplementFlowUniversallySummable_of_labelSet_eq
            truncated retained labels_eq time) =
        definition55FlowLinearOperator (id :
          Definition51FullConfiguration d N →
            Definition51FullConfiguration d N)
          definition510Equation517IdentityFlowUniversallySummable :=
      definition55FlowLinearOperator_eq_of_flow_eq
        (definition510Equation517ComplementFlowMap_eq_id_of_labelSet_eq
          truncated retained labels_eq time)
        (definition510Equation517ComplementFlowUniversallySummable_of_labelSet_eq
          truncated retained labels_eq time)
        definition510Equation517IdentityFlowUniversallySummable
    _ = LinearMap.id :=
      definition510Equation517IdentityFlowLinearOperator_eq_id

end

end Boltzmann.HardSphere
