module

public import Boltzmann.HardSphere.Remark513Equation532Definition57GlobalCollisionBound
public import Boltzmann.HardSphere.Remark513Equation532FixedCountRawCountReduction

/-!
# Finiteness of the regular Definition-5.11 quotient

The common exact Definition-5.7 conditions already supply every ingredient
used by the finite-code argument for regular representatives.  At fixed
particle count, the exact cluster bounds give the global collision-atom
bound, the cluster forest gives the remaining raw-count bounds, and canonical
Remark-5.13 normalization covers the quotient fiber by the generic bounded
single-layer code.

For the complete quotient, every component contains a root line, every
component contains strictly fewer than `Lambda` exact clusters, and every
cluster contains at most `Lambda` particle lines.  Thus the particle count is
bounded by `s * Lambda * Lambda`, and the finite fixed-count fibers assemble
into a finite quotient.  No error-component saturation condition or
positivity assumption is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Normalized fixed-count representatives -/

private abbrev RegularNormalizedFixedParticleCount
    (parameters : Definition57Parameters) (ell s p : ℕ) :=
  {M : Definition57ExactF parameters ell s //
    M.1.data.incidence.particleLineNumber = p ∧
      Remark513NormalizedLabelSet M.1}

private def regularNormalizedFixedParticleCountToClass
    (parameters : Definition57Parameters) (ell s p : ℕ) :
    RegularNormalizedFixedParticleCount parameters ell s p →
      {moleculeClass : Definition511F parameters ell s //
        definition537Definition511FParticleCount moleculeClass = p} :=
  fun M ↦ ⟨definition511FClass parameters ell s M.1, by
    rw [definition537Definition511FParticleCount_mk]
    exact M.2.1⟩

private theorem regularNormalizedFixedParticleCountToClass_surjective
    (parameters : Definition57Parameters) (ell s p : ℕ) :
    Function.Surjective
      (regularNormalizedFixedParticleCountToClass parameters ell s p) := by
  rintro ⟨moleculeClass, particleCount_eq⟩
  obtain ⟨representative, rfl⟩ := Quotient.exists_rep moleculeClass
  let normalized :=
    definition57ExactFRemark513NormalizedRepresentative
      parameters ell s representative
  have representativeCount :
      representative.1.data.incidence.particleLineNumber = p := by
    change representative.1.data.incidence.particleLineNumber = p at particleCount_eq
    exact particleCount_eq
  let source : RegularNormalizedFixedParticleCount parameters ell s p :=
    ⟨normalized, representativeCount,
      definition57ExactFRemark513NormalizedRepresentative_isNormalized
        parameters ell s representative⟩
  refine ⟨source, ?_⟩
  apply Subtype.ext
  exact definition511FClass_normalizedRepresentative
    parameters ell s representative

private theorem regularNormalizedFixedParticleCount_finite
    (parameters : Definition57Parameters) (ell s p : ℕ) :
    Finite (RegularNormalizedFixedParticleCount parameters ell s p) := by
  let collisionBound := p * (parameters.Lambda + parameters.Gamma)
  let atomBound := collisionBound + p
  let edgeBound := 4 * (collisionBound + p) + p
  let portBound := 4 * (collisionBound + p)
  let lineBound := p
  let linkBound := Nat.choose (p + 1) 2
  letI : Finite (BoundedSingleLayerNormalizedLabeledMolecule
      atomBound edgeBound portBound lineBound linkBound ell p) :=
    boundedSingleLayerNormalizedLabeledMolecule_finite
      atomBound edgeBound portBound lineBound linkBound ell p
  let encode : RegularNormalizedFixedParticleCount parameters ell s p →
      BoundedSingleLayerNormalizedLabeledMolecule
        atomBound edgeBound portBound lineBound linkBound ell p :=
    fun M ↦ ⟨M.1.1, by
      have collisionAtomsLe :
          M.1.1.data.incidence.collisionAtoms.card ≤ collisionBound := by
        exact definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma
          parameters M.1.1 p M.2.1 M.1.2.1.2.2.2.2.1
      exact definition57Exact_fixedParticle_rawCountBounds_of_collisionAtoms_le
        M.1.1 p collisionBound M.2.1 M.1.2.1.2.2.2.2.2
          collisionAtomsLe,
      M.1.2.1.2.1, M.2.1, M.2.2⟩
  exact Finite.of_injective encode (by
    intro first second equal
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun M ↦ M.1) equal)

private theorem definition511F_fixedParticleCount_finite
    {parameters : Definition57Parameters} {ell s p : ℕ} :
    Finite
      {moleculeClass : Definition511F parameters ell s //
        definition537Definition511FParticleCount moleculeClass = p} := by
  letI : Finite (RegularNormalizedFixedParticleCount parameters ell s p) :=
    regularNormalizedFixedParticleCount_finite parameters ell s p
  exact Finite.of_surjective
    (regularNormalizedFixedParticleCountToClass parameters ell s p)
    (regularNormalizedFixedParticleCountToClass_surjective
      parameters ell s p)

/-! ## The regular particle-count cap -/

private theorem card_le_card_mul_of_fiber_le_regular
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (bound : ℕ)
    (fiber_le : ∀ b : β, Fintype.card {a : α // f a = b} ≤ bound) :
    Fintype.card α ≤ Fintype.card β * bound := by
  classical
  calc
    Fintype.card α =
        Fintype.card (Σ b : β, {a : α // f a = b}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = ∑ b : β, Fintype.card {a : α // f a = b} :=
      Fintype.card_sigma
    _ ≤ ∑ _b : β, bound := by
      exact Finset.sum_le_sum fun b _hb ↦ fiber_le b
    _ = Fintype.card β * bound := by simp

private theorem definition57ExactF_particleLineNumber_le
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactF parameters ell s) :
    M.1.data.incidence.particleLineNumber ≤
      s * parameters.Lambda * parameters.Lambda := by
  classical
  letI : Fintype (Definition57ExactComponent M.1) := Fintype.ofFinite _
  let componentRoot : Definition57ExactComponent M.1 →
      RootLine M.1.data.layers := fun component ↦
    ⟨Classical.choose (M.2.1.2.2.2.1 component),
      (Classical.choose_spec (M.2.1.2.2.2.1 component)).1⟩
  have componentRoot_owner (component : Definition57ExactComponent M.1) :
      definition57ExactComponentOfLine M.1 (componentRoot component).1 =
        component :=
    (Classical.choose_spec (M.2.1.2.2.2.1 component)).2
  have componentRoot_injective : Function.Injective componentRoot := by
    intro first second equal
    rw [← componentRoot_owner first, ← componentRoot_owner second,
      congrArg Subtype.val equal]
  have component_card_le_root_card :
      Fintype.card (Definition57ExactComponent M.1) ≤
        Fintype.card (RootLine M.1.data.layers) :=
    Fintype.card_le_of_injective componentRoot componentRoot_injective
  have component_card_le_s :
      Fintype.card (Definition57ExactComponent M.1) ≤ s := by
    calc
      Fintype.card (Definition57ExactComponent M.1) ≤
          Fintype.card (RootLine M.1.data.layers) :=
        component_card_le_root_card
      _ = M.1.data.layers.rootLineNumber :=
        fintypeCard_rootLine M.1.data.layers
      _ = (M.1.labels.rootLabelSet M.1.data.layers).card := by
        rw [LineLabeling.card_rootLabelSet]
      _ = (Finset.Icc 1 s).card :=
        congrArg Finset.card M.2.1.2.2.1
      _ = s := by simp
  have cluster_fiber_card_le (component : Definition57ExactComponent M.1) :
      Fintype.card {cluster : Definition57ExactCluster M.1 //
        definition57ExactComponentOfCluster M.1 cluster = component} ≤
          parameters.Lambda := by
    have card_eq : Fintype.card {cluster : Definition57ExactCluster M.1 //
        definition57ExactComponentOfCluster M.1 cluster = component} =
        definition57ExactComponentClusterNumber M.1 component := by
      rw [Fintype.card_subtype]
      rfl
    rw [card_eq]
    exact (M.2.2 component).le
  have cluster_card_le :
      Fintype.card (Definition57ExactCluster M.1) ≤
        Fintype.card (Definition57ExactComponent M.1) * parameters.Lambda :=
    card_le_card_mul_of_fiber_le_regular
      (definition57ExactComponentOfCluster M.1) parameters.Lambda
      cluster_fiber_card_le
  have line_fiber_card_le (cluster : Definition57ExactCluster M.1) :
      Fintype.card {line : M.1.data.incidence.Line //
        definition57ExactClusterOfLine M.1 line = cluster} ≤
          parameters.Lambda := by
    have card_eq : Fintype.card {line : M.1.data.incidence.Line //
        definition57ExactClusterOfLine M.1 line = cluster} =
        definition57ExactClusterParticleNumber M.1 cluster := by
      rw [Fintype.card_subtype]
      rfl
    rw [card_eq]
    exact (M.2.1.2.2.2.2.1 cluster).1
  have line_card_le :
      Fintype.card M.1.data.incidence.Line ≤
        Fintype.card (Definition57ExactCluster M.1) * parameters.Lambda :=
    card_le_card_mul_of_fiber_le_regular
      (definition57ExactClusterOfLine M.1) parameters.Lambda
      line_fiber_card_le
  calc
    M.1.data.incidence.particleLineNumber =
        Fintype.card M.1.data.incidence.Line :=
      (fintypeCard_line M.1.data.incidence).symm
    _ ≤ Fintype.card (Definition57ExactCluster M.1) * parameters.Lambda :=
      line_card_le
    _ ≤ (Fintype.card (Definition57ExactComponent M.1) *
          parameters.Lambda) * parameters.Lambda :=
      Nat.mul_le_mul_right parameters.Lambda cluster_card_le
    _ ≤ (s * parameters.Lambda) * parameters.Lambda :=
      Nat.mul_le_mul_right parameters.Lambda
        (Nat.mul_le_mul_right parameters.Lambda component_card_le_s)

private theorem definition537Definition511FParticleCount_le
    {parameters : Definition57Parameters} {ell s : ℕ}
    (moleculeClass : Definition511F parameters ell s) :
    definition537Definition511FParticleCount moleculeClass ≤
      s * parameters.Lambda * parameters.Lambda := by
  refine Quotient.inductionOn moleculeClass ?_
  intro representative
  exact definition57ExactF_particleLineNumber_le representative

private theorem definition511F_finite_of_bounded_particleCount_fibers
    {parameters : Definition57Parameters} {ell s : ℕ}
    (particleCountBound : ℕ)
    (particleCount_le : ∀ moleculeClass : Definition511F parameters ell s,
      definition537Definition511FParticleCount moleculeClass ≤
        particleCountBound)
    (fiberFinite : ∀ (p : ℕ), p ≤ particleCountBound → Finite
      {moleculeClass : Definition511F parameters ell s //
        definition537Definition511FParticleCount moleculeClass = p}) :
    Finite (Definition511F parameters ell s) := by
  let boundedFiber :=
    Σ p : Fin (particleCountBound + 1),
      {moleculeClass : Definition511F parameters ell s //
        definition537Definition511FParticleCount moleculeClass = p.1}
  letI (p : Fin (particleCountBound + 1)) : Finite
      {moleculeClass : Definition511F parameters ell s //
        definition537Definition511FParticleCount moleculeClass = p.1} :=
    fiberFinite p.1 (Nat.le_of_lt_succ p.isLt)
  letI : Finite boundedFiber := inferInstance
  let encode : Definition511F parameters ell s → boundedFiber :=
    fun moleculeClass ↦
      ⟨⟨definition537Definition511FParticleCount moleculeClass,
          Nat.lt_succ_of_le (particleCount_le moleculeClass)⟩,
        ⟨moleculeClass, rfl⟩⟩
  exact Finite.of_injective encode (by
    intro first second equal
    exact congrArg (fun indexed : boundedFiber ↦ indexed.2.1) equal)

/-! ## Complete regular quotient -/

/-- The complete regular Definition-5.11 quotient is finite.  This uses only
the exact common Definition-5.7 conditions and the regular strict component
bound; it does not pass through the error representative subtype. -/
theorem definition511F_finite
    {parameters : Definition57Parameters} {ell s : ℕ} :
    Finite (Definition511F parameters ell s) := by
  apply definition511F_finite_of_bounded_particleCount_fibers
    (s * parameters.Lambda * parameters.Lambda)
    definition537Definition511FParticleCount_le
  intro p _particleCountLe
  exact definition511F_fixedParticleCount_finite

end

end Boltzmann.HardSphere
