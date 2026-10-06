module

public import Boltzmann.HardSphere.TruncatedDomain

/-!
# Partial dynamics

This file formalizes paper Definition 5.1.  The paper fixes the literal
one-based particle set `[N]`, chooses `lambda subset [N]`, and evolves only
the particles in `lambda` according to the same modified-dynamics rule.  The
remaining coordinates are frozen when the partial flow is extended to the
full configuration.

An arbitrary history-dependent governing property does not come with a
canonical restriction operation to every particle subset.  Therefore the
source phrase “the same evolution rule” is represented by one explicit
family of governing properties, indexed by all subsets of `[N]`, together
with a certified realization for every member of that family.  This file
does not assert existence of such a family for an arbitrary governing
property.

Both sums in equation (5.1) are represented literally as sums over fibers of
the partial flow map.  Signed or otherwise general infinite sums carry an
explicit summability premise, as in the existing formalization of equation
(3.4); this prevents Lean's fallback value for a nonsummable `tsum` from
silently changing the definition.  The composition of partial dynamics on
pairwise disjoint particle subsets is the coordinatewise product of their
flow maps, exactly as in Definition 5.1(3).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped ENNReal NNReal

noncomputable section

/-! ## Literal subsets of `[N]` and their configurations -/

/-- A particle subset `lambda subset [N]`, with the paper's literal
one-based labels. -/
abbrev Definition51ParticleSubset (N : ℕ) :=
  Finset (Definition46ParticleLabel N)

/-- The label carrier belonging to a selected particle subset `lambda`. -/
abbrev Definition51SubsetLabel {N : ℕ}
    (lambda : Definition51ParticleSubset N) :=
  {label : Definition46ParticleLabel N // label ∈ lambda}

/-- The label carrier in the complement `lambda^c` inside `[N]`. -/
abbrev Definition51ComplementLabel {N : ℕ}
    (lambda : Definition51ParticleSubset N) :=
  {label : Definition46ParticleLabel N // label ∉ lambda}

/-- The partial configuration `z_lambda = (z_j)_{j in lambda}`. -/
abbrev Definition51PartialConfiguration (d : ℕ) {N : ℕ}
    (lambda : Definition51ParticleSubset N) :=
  FiniteLabelConfiguration d (Definition51SubsetLabel lambda)

/-- A full configuration with the paper's literal one-based labels `[N]`. -/
abbrev Definition51FullConfiguration (d N : ℕ) :=
  FiniteLabelConfiguration d (Definition46ParticleLabel N)

/-- Exact relabeling between the paper's one-based full configuration and
the existing zero-based `Configuration d N` used by Definitions 3.15, 4.1,
and 4.3. -/
def definition51FullConfigurationEquiv (d N : ℕ) :
    Definition51FullConfiguration d N ≃ Boltzmann.Configuration d N :=
  finiteLabelConfigurationEquiv (definition46ParticleLabelEquivFin N)

@[simp]
theorem definition51FullConfigurationEquiv_apply
    {d N : ℕ} (z : Definition51FullConfiguration d N) (i : Fin N) :
    definition51FullConfigurationEquiv d N z i =
      z ((definition46ParticleLabelEquivFin N).symm i) :=
  rfl

/-- The complementary configuration `z_{lambda^c}`. -/
abbrev Definition51ComplementConfiguration (d : ℕ) {N : ℕ}
    (lambda : Definition51ParticleSubset N) :=
  FiniteLabelConfiguration d (Definition51ComplementLabel lambda)

/-- Restrict a full configuration to the selected coordinates `lambda`. -/
def definition51RestrictConfiguration {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (z : Definition51FullConfiguration d N) :
    Definition51PartialConfiguration d lambda :=
  fun label => z label.1

/-- Restrict a full configuration to the complementary coordinates. -/
def definition51RestrictComplementConfiguration {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (z : Definition51FullConfiguration d N) :
    Definition51ComplementConfiguration d lambda :=
  fun label => z label.1

/-- Exact splitting of a full configuration as `(z_lambda,z_{lambda^c})`. -/
def definition51SplitConfiguration {d N : ℕ}
    (lambda : Definition51ParticleSubset N) :
    Definition51FullConfiguration d N ≃
      Definition51PartialConfiguration d lambda ×
        Definition51ComplementConfiguration d lambda where
  toFun z :=
    (definition51RestrictConfiguration lambda z,
      definition51RestrictComplementConfiguration lambda z)
  invFun parts label := by
    classical
    by_cases hlabel : label ∈ lambda
    · exact parts.1 ⟨label, hlabel⟩
    · exact parts.2 ⟨label, hlabel⟩
  left_inv z := by
    funext label
    classical
    by_cases hlabel : label ∈ lambda <;>
      simp [definition51RestrictConfiguration,
        definition51RestrictComplementConfiguration, hlabel]
  right_inv parts := by
    apply Prod.ext
    · funext label
      have hlabel : label.1 ∈ lambda := label.2
      simp [definition51RestrictConfiguration, hlabel]
    · funext label
      have hlabel : label.1 ∉ lambda := label.2
      simp [definition51RestrictComplementConfiguration, hlabel]

/-- Merge selected and complementary coordinates back into a full
configuration. -/
def definition51MergeConfiguration {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (z : Definition51PartialConfiguration d lambda)
    (zComplement : Definition51ComplementConfiguration d lambda) :
    Definition51FullConfiguration d N :=
  (definition51SplitConfiguration lambda).symm (z, zComplement)

@[simp]
theorem definition51MergeConfiguration_apply_mem {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (z : Definition51PartialConfiguration d lambda)
    (zComplement : Definition51ComplementConfiguration d lambda)
    (label : Definition46ParticleLabel N) (hlabel : label ∈ lambda) :
    definition51MergeConfiguration lambda z zComplement label =
      z ⟨label, hlabel⟩ := by
  simp [definition51MergeConfiguration, definition51SplitConfiguration,
    hlabel]

@[simp]
theorem definition51MergeConfiguration_apply_not_mem {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (z : Definition51PartialConfiguration d lambda)
    (zComplement : Definition51ComplementConfiguration d lambda)
    (label : Definition46ParticleLabel N) (hlabel : label ∉ lambda) :
    definition51MergeConfiguration lambda z zComplement label =
      zComplement ⟨label, hlabel⟩ := by
  simp [definition51MergeConfiguration, definition51SplitConfiguration,
    hlabel]

@[simp]
theorem definition51Merge_restrictConfiguration {d N : ℕ}
    (lambda : Definition51ParticleSubset N)
    (z : Definition51FullConfiguration d N) :
    definition51MergeConfiguration lambda
      (definition51RestrictConfiguration lambda z)
      (definition51RestrictComplementConfiguration lambda z) = z :=
  (definition51SplitConfiguration lambda).symm_apply_apply z

/-! ## Certified partial dynamics and partial flow maps -/

/-- The canonical zero-based enumeration used to feed a subset configuration
to the existing Definition-3.15 modified-dynamics interface. -/
def definition51SubsetConfigurationEquiv (d : ℕ) {N : ℕ}
    (lambda : Definition51ParticleSubset N) :
    Definition51PartialConfiguration d lambda ≃
      Boltzmann.Configuration d
        (Fintype.card (Definition51SubsetLabel lambda)) :=
  canonicalFiniteLabelConfigurationEquiv d
    (Definition51SubsetLabel lambda)

/-- One source evolution rule interpreted on every particle subset.  The
single family is the explicit formal counterpart of “the same evolution
rule, taking into account only particles in `lambda`”. -/
abbrev Definition51ModifiedEvolutionRule (d N : ℕ) (epsilon : ℝ) :=
  (lambda : Definition51ParticleSubset N) →
    ModifiedGoverningProperty d
      (Fintype.card (Definition51SubsetLabel lambda)) epsilon

/-- A certified realization of the selected evolution rule on every subset
of `[N]`.  Existence is data, not a consequence claimed by Definition 5.1. -/
structure Definition51PartialDynamicsRealization
    (d N : ℕ) (epsilon : ℝ)
    (rule : Definition51ModifiedEvolutionRule d N epsilon) where
  realization : (lambda : Definition51ParticleSubset N) →
    ModifiedDynamicsRealization epsilon (rule lambda)

/-- The selected Definition-3.15 certificate underlying one partial
trajectory, after canonical enumeration of `lambda`. -/
def definition51PartialDynamicsCertificate
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51PartialConfiguration d lambda) :
    ModifiedDynamicsCertificate epsilon (rule lambda)
      (definition51SubsetConfigurationEquiv d lambda z0) :=
  (family.realization lambda).certificate
    (definition51SubsetConfigurationEquiv d lambda z0)

/-- Definition 5.1(1): the partial trajectory `z_lambda(t)`, obtained by
evolving only the labels in `lambda` from `z_lambda^0`. -/
def definition51PartialTrajectory
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51PartialConfiguration d lambda) :
    ℝ≥0 → Definition51PartialConfiguration d lambda :=
  fun t => (definition51SubsetConfigurationEquiv d lambda).symm
    ((definition51PartialDynamicsCertificate family lambda z0).trajectory t)

/-- Definition 5.1(2)'s partial flow map
`H_lambda(t)(z_lambda^0)=z_lambda(t)`. -/
def definition51PartialFlowMap
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0) :
    Definition51PartialConfiguration d lambda →
      Definition51PartialConfiguration d lambda :=
  fun z0 => definition51PartialTrajectory family lambda z0 t

@[simp]
theorem definition51PartialFlowMap_apply
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    (z0 : Definition51PartialConfiguration d lambda) :
    definition51PartialFlowMap family lambda t z0 =
      definition51PartialTrajectory family lambda z0 t :=
  rfl

@[simp]
theorem definition51PartialTrajectory_zero
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51PartialConfiguration d lambda) :
    definition51PartialTrajectory family lambda z0 0 = z0 := by
  rw [definition51PartialTrajectory,
    (definition51PartialDynamicsCertificate family lambda z0).initial]
  exact (definition51SubsetConfigurationEquiv d lambda).symm_apply_apply z0

@[simp]
theorem definition51PartialFlowMap_zero
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51PartialConfiguration d lambda) :
    definition51PartialFlowMap family lambda 0 z0 = z0 :=
  definition51PartialTrajectory_zero family lambda z0

/-- Definition 5.1(2)'s extension of `H_lambda(t)` to a full configuration:
the selected coordinates evolve and every coordinate in `lambda^c` remains
at its initial value. -/
def definition51ExtendedPartialFlowMap
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  fun z0 => definition51MergeConfiguration lambda
    (definition51PartialFlowMap family lambda t
      (definition51RestrictConfiguration lambda z0))
    (definition51RestrictComplementConfiguration lambda z0)

@[simp]
theorem definition51ExtendedPartialFlowMap_apply_mem
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    (z0 : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (hlabel : label ∈ lambda) :
    definition51ExtendedPartialFlowMap family lambda t z0 label =
      definition51PartialFlowMap family lambda t
        (definition51RestrictConfiguration lambda z0) ⟨label, hlabel⟩ := by
  simp [definition51ExtendedPartialFlowMap, hlabel]

@[simp]
theorem definition51ExtendedPartialFlowMap_apply_not_mem
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    (z0 : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (hlabel : label ∉ lambda) :
    definition51ExtendedPartialFlowMap family lambda t z0 label = z0 label := by
  simp [definition51ExtendedPartialFlowMap,
    definition51RestrictComplementConfiguration, hlabel]

@[simp]
theorem definition51ExtendedPartialFlowMap_zero
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51FullConfiguration d N) :
    definition51ExtendedPartialFlowMap family lambda 0 z0 = z0 := by
  simp [definition51ExtendedPartialFlowMap,
    definition51Merge_restrictConfiguration]

/-! ## The two flow operators in equation (5.1) -/

/-- The fiber of `H_lambda(t)` over a partial final configuration. -/
def definition51PartialFlowPreimageSet
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    (z : Definition51PartialConfiguration d lambda) :
    Set (Definition51PartialConfiguration d lambda) :=
  {z0 | definition51PartialFlowMap family lambda t z0 = z}

/-- One initial partial configuration in the displayed fiber of (5.1). -/
abbrev Definition51PartialFlowPreimage
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    (z : Definition51PartialConfiguration d lambda) :=
  {z0 : Definition51PartialConfiguration d lambda //
    z0 ∈ definition51PartialFlowPreimageSet family lambda t z}

@[simp]
theorem mem_definition51PartialFlowPreimageSet_iff
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {family : Definition51PartialDynamicsRealization d N epsilon rule}
    {lambda : Definition51ParticleSubset N} {t : ℝ≥0}
    {z z0 : Definition51PartialConfiguration d lambda} :
    z0 ∈ definition51PartialFlowPreimageSet family lambda t z ↔
      definition51PartialFlowMap family lambda t z0 = z :=
  Iff.rfl

/-- Explicit convergence of every signed/general fiber sum in the first
display of equation (5.1). -/
def Definition51PartialFlowFiberSummable
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Definition51PartialConfiguration d lambda → E) : Prop :=
  ∀ z : Definition51PartialConfiguration d lambda,
    Summable (fun z0 : Definition51PartialFlowPreimage family lambda t z =>
      f z0.1)

/-- The first formula in equation (5.1): the partial flow operator acting on
a function of `z_lambda`. -/
noncomputable def definition51PartialFlowOperator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Definition51PartialConfiguration d lambda → E)
    (_summable : Definition51PartialFlowFiberSummable family lambda t f)
    (z : Definition51PartialConfiguration d lambda) : E :=
  ∑' z0 : Definition51PartialFlowPreimage family lambda t z, f z0.1

/-- The first equality in equation (5.1), exposed verbatim for rewriting. -/
theorem definition51PartialFlowOperator_eq_tsum
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Definition51PartialConfiguration d lambda → E)
    (summable : Definition51PartialFlowFiberSummable family lambda t f)
    (z : Definition51PartialConfiguration d lambda) :
    definition51PartialFlowOperator family lambda t f summable z =
      ∑' z0 : Definition51PartialFlowPreimage family lambda t z, f z0.1 :=
  rfl

/-- Explicit convergence of the second fiber sum in equation (5.1).  The
complementary coordinates are fixed at their displayed final values. -/
def Definition51AmbientPartialFlowFiberSummable
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Definition51FullConfiguration d N → E) : Prop :=
  ∀ z : Definition51FullConfiguration d N,
    Summable (fun zLambda0 : Definition51PartialFlowPreimage family lambda t
        (definition51RestrictConfiguration lambda z) =>
      f (definition51MergeConfiguration lambda zLambda0.1
        (definition51RestrictComplementConfiguration lambda z)))

/-- The second formula in equation (5.1): `S_lambda(t)` acting on a function
of all `N` coordinates while holding `z_{lambda^c}` fixed. -/
noncomputable def definition51AmbientPartialFlowOperator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Definition51FullConfiguration d N → E)
    (_summable : Definition51AmbientPartialFlowFiberSummable
      family lambda t f)
    (z : Definition51FullConfiguration d N) : E :=
  ∑' zLambda0 : Definition51PartialFlowPreimage family lambda t
      (definition51RestrictConfiguration lambda z),
    f (definition51MergeConfiguration lambda zLambda0.1
      (definition51RestrictComplementConfiguration lambda z))

/-- The second equality in equation (5.1), exposed verbatim for rewriting. -/
theorem definition51AmbientPartialFlowOperator_eq_tsum
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (lambda : Definition51ParticleSubset N) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Definition51FullConfiguration d N → E)
    (summable : Definition51AmbientPartialFlowFiberSummable
      family lambda t f)
    (z : Definition51FullConfiguration d N) :
    definition51AmbientPartialFlowOperator family lambda t f summable z =
      ∑' zLambda0 : Definition51PartialFlowPreimage family lambda t
          (definition51RestrictConfiguration lambda z),
        f (definition51MergeConfiguration lambda zLambda0.1
          (definition51RestrictComplementConfiguration lambda z)) :=
  rfl

/-! ## Full and initial-segment notation -/

/-- The subset `[N]` itself.  Definition 5.1(1) calls its partial dynamics
the full dynamics. -/
def definition51FullParticleSubset (N : ℕ) : Definition51ParticleSubset N :=
  Finset.univ

/-- The full flow, expressed through the paper's extension convention. -/
def definition51FullFlowMap
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  definition51ExtendedPartialFlowMap family
    (definition51FullParticleSubset N) t

/-- Compatibility with the particular modified dynamics `z(t)` fixed before
Definition 5.1.  It states, after the exact one-based/zero-based relabeling,
that the member `lambda=[N]` of the partial family is the given full flow.
This is an application-specific obligation rather than an automatic theorem
for an arbitrary history-dependent governing rule. -/
def Definition51AgreesWithGivenFullDynamics
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    {fullRule : ModifiedGoverningProperty d N epsilon}
    (fullRealization : ModifiedDynamicsRealization epsilon fullRule) : Prop :=
  ∀ (t : ℝ≥0) (z0 : Definition51FullConfiguration d N),
    definition51FullConfigurationEquiv d N
        (definition51FullFlowMap family t z0) =
      modifiedFlowMap fullRealization t
        (definition51FullConfigurationEquiv d N z0)

@[simp]
theorem definition51FullFlowMap_zero
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (z0 : Definition51FullConfiguration d N) :
    definition51FullFlowMap family 0 z0 = z0 :=
  definition51ExtendedPartialFlowMap_zero family
    (definition51FullParticleSubset N) z0

/-- The literal initial segment `[s]` inside `[N]`.  Under the source
condition `s <= N`, this is exactly `{1,...,s}`. -/
def definition51InitialSegmentParticleSubset (N s : ℕ) :
    Definition51ParticleSubset N :=
  Finset.univ.filter fun label => label.1 ≤ s

@[simp]
theorem mem_definition51InitialSegmentParticleSubset_iff
    {N s : ℕ} (label : Definition46ParticleLabel N) :
    label ∈ definition51InitialSegmentParticleSubset N s ↔ label.1 ≤ s := by
  simp [definition51InitialSegmentParticleSubset]

/-- Under the source condition `s <= N`, labels in the selected initial
segment are exactly the literal one-based labels `[s]`. -/
def definition51InitialSegmentLabelEquiv {N s : ℕ} (hs : s ≤ N) :
    Definition51SubsetLabel
        (definition51InitialSegmentParticleSubset N s) ≃
      Definition46ParticleLabel s where
  toFun label :=
    ⟨label.1.1, by
      have hN := Finset.mem_Icc.mp label.1.2
      have hupper :=
        (mem_definition51InitialSegmentParticleSubset_iff label.1).mp label.2
      exact Finset.mem_Icc.mpr ⟨hN.1, hupper⟩⟩
  invFun label :=
    ⟨⟨label.1, by
        have hlabel := Finset.mem_Icc.mp label.2
        exact Finset.mem_Icc.mpr ⟨hlabel.1, hlabel.2.trans hs⟩⟩, by
      rw [mem_definition51InitialSegmentParticleSubset_iff]
      exact (Finset.mem_Icc.mp label.2).2⟩
  left_inv label := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv label := by
    apply Subtype.ext
    rfl

/-- The literal initial segment `[s]` contains exactly `s` particles. -/
theorem definition51InitialSegmentParticleSubset_card
    {N s : ℕ} (hs : s ≤ N) :
    (definition51InitialSegmentParticleSubset N s).card = s := by
  letI : Fintype (Definition46ParticleLabel s) :=
    Fintype.ofEquiv (Fin s) (definition46ParticleLabelEquivFin s).symm
  rw [← Fintype.card_coe]
  calc
    Fintype.card
        (Definition51SubsetLabel
          (definition51InitialSegmentParticleSubset N s)) =
        Fintype.card (Definition46ParticleLabel s) :=
      Fintype.card_congr (definition51InitialSegmentLabelEquiv hs)
    _ = s := by
      change Fintype.card {label : ℕ // label ∈ Finset.Icc 1 s} = s
      rw [Fintype.card_coe]
      simp

/-- The configuration denoted `z_s` in the final sentence of Definition
5.1(2), using the literal first `s` labels in `[N]`. -/
abbrev Definition51InitialSegmentConfiguration
    (d N s : ℕ) (_hs : s ≤ N) :=
  Definition51PartialConfiguration d
    (definition51InitialSegmentParticleSubset N s)

/-- The flow map denoted `H_s(t)` when `lambda=[s]`. -/
def definition51InitialSegmentFlowMap
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (s : ℕ) (hs : s ≤ N) (t : ℝ≥0) :
    Definition51InitialSegmentConfiguration d N s hs →
      Definition51InitialSegmentConfiguration d N s hs :=
  definition51PartialFlowMap family
    (definition51InitialSegmentParticleSubset N s) t

/-- The flow operator denoted `S_s(t)` when `lambda=[s]`. -/
noncomputable def definition51InitialSegmentFlowOperator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (s : ℕ) (hs : s ≤ N) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Definition51InitialSegmentConfiguration d N s hs → E)
    (summable : Definition51PartialFlowFiberSummable family
      (definition51InitialSegmentParticleSubset N s) t f) :
    Definition51InitialSegmentConfiguration d N s hs → E :=
  definition51PartialFlowOperator family
    (definition51InitialSegmentParticleSubset N s) t f summable

/-! ## Composition on disjoint particle subsets -/

/-- A finite family `(lambda_1,...,lambda_k)` of pairwise disjoint particle
subsets, exactly the hypothesis in Definition 5.1(3). -/
structure Definition51DisjointParticleSubsets (N k : ℕ) where
  subset : Fin k → Definition51ParticleSubset N
  pairwise_disjoint : ∀ i j : Fin k, i ≠ j → Disjoint (subset i) (subset j)

namespace Definition51DisjointParticleSubsets

/-- A particle label belongs to at most one member of a pairwise disjoint
family. -/
theorem index_unique {N k : ℕ}
    (subsets : Definition51DisjointParticleSubsets N k)
    {i j : Fin k} {label : Definition46ParticleLabel N}
    (hi : label ∈ subsets.subset i) (hj : label ∈ subsets.subset j) :
    i = j := by
  by_contra hne
  exact (Finset.disjoint_left.mp (subsets.pairwise_disjoint i j hne)) hi hj

end Definition51DisjointParticleSubsets

/-- The product configuration space for the selected disjoint subsets. -/
abbrev Definition51ComposedPartialConfiguration
    (d : ℕ) {N k : ℕ}
    (subsets : Definition51DisjointParticleSubsets N k) :=
  (j : Fin k) → Definition51PartialConfiguration d (subsets.subset j)

/-- Definition 5.1(3): the composition of partial dynamics is specified by
the product flow map `prod_j H_{lambda_j}(t)`. -/
def definition51ComposedPartialFlowMap
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k) (t : ℝ≥0) :
    Definition51ComposedPartialConfiguration d subsets →
      Definition51ComposedPartialConfiguration d subsets :=
  fun z0 j => definition51PartialFlowMap family (subsets.subset j) t (z0 j)

@[simp]
theorem definition51ComposedPartialFlowMap_apply
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k) (t : ℝ≥0)
    (z0 : Definition51ComposedPartialConfiguration d subsets) (j : Fin k) :
    definition51ComposedPartialFlowMap family subsets t z0 j =
      definition51PartialFlowMap family (subsets.subset j) t (z0 j) :=
  rfl

@[simp]
theorem definition51ComposedPartialFlowMap_zero
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k)
    (z0 : Definition51ComposedPartialConfiguration d subsets) :
    definition51ComposedPartialFlowMap family subsets 0 z0 = z0 := by
  funext j
  exact definition51PartialFlowMap_zero family (subsets.subset j) (z0 j)

/-- The same product flow on the ambient `[N]` configuration: every label
inside one selected block follows that block's partial flow, and every label
outside their union is frozen.  Pairwise disjointness makes the selected
block unique. -/
def definition51AmbientComposedPartialFlowMap
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k) (t : ℝ≥0) :
    Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
  fun z0 label => by
    classical
    by_cases hactive : ∃ j : Fin k, label ∈ subsets.subset j
    · let j : Fin k := Classical.choose hactive
      have hlabel : label ∈ subsets.subset j := Classical.choose_spec hactive
      exact definition51PartialFlowMap family (subsets.subset j) t
        (definition51RestrictConfiguration (subsets.subset j) z0)
        ⟨label, hlabel⟩
    · exact z0 label

@[simp]
theorem definition51AmbientComposedPartialFlowMap_apply_mem
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k) (t : ℝ≥0)
    (z0 : Definition51FullConfiguration d N)
    (j : Fin k) (label : Definition46ParticleLabel N)
    (hlabel : label ∈ subsets.subset j) :
    definition51AmbientComposedPartialFlowMap family subsets t z0 label =
      definition51PartialFlowMap family (subsets.subset j) t
        (definition51RestrictConfiguration (subsets.subset j) z0)
        ⟨label, hlabel⟩ := by
  classical
  rw [definition51AmbientComposedPartialFlowMap]
  split
  next hactive =>
    let chosen : Fin k := Classical.choose hactive
    have hchosen : label ∈ subsets.subset chosen :=
      Classical.choose_spec hactive
    have hchosen_eq : chosen = j := subsets.index_unique hchosen hlabel
    subst j
    rfl
  next hnotActive =>
    exact False.elim (hnotActive ⟨j, hlabel⟩)

@[simp]
theorem definition51AmbientComposedPartialFlowMap_apply_not_mem
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k) (t : ℝ≥0)
    (z0 : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N)
    (hlabel : ∀ j : Fin k, label ∉ subsets.subset j) :
    definition51AmbientComposedPartialFlowMap family subsets t z0 label =
      z0 label := by
  classical
  rw [definition51AmbientComposedPartialFlowMap]
  split
  · next hactive =>
      obtain ⟨j, hj⟩ := hactive
      exact False.elim (hlabel j hj)
  · rfl

@[simp]
theorem definition51AmbientComposedPartialFlowMap_zero
    {d N k : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (subsets : Definition51DisjointParticleSubsets N k)
    (z0 : Definition51FullConfiguration d N) :
    definition51AmbientComposedPartialFlowMap family subsets 0 z0 = z0 := by
  funext label
  classical
  by_cases hactive : ∃ j : Fin k, label ∈ subsets.subset j
  · obtain ⟨j, hlabel⟩ := hactive
    rw [definition51AmbientComposedPartialFlowMap_apply_mem
      family subsets 0 z0 j label hlabel]
    exact congrFun
      (definition51PartialFlowMap_zero family (subsets.subset j)
        (definition51RestrictConfiguration (subsets.subset j) z0))
      ⟨label, hlabel⟩
  · apply definition51AmbientComposedPartialFlowMap_apply_not_mem
    intro j hlabel
    exact hactive ⟨j, hlabel⟩

end

end Boltzmann.HardSphere
