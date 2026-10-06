module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.HardSphere.TruncatedDynamics
public import Mathlib.Order.Partition.Finpartition

/-!
# The truncated and error domains and their comparison dynamics

This file formalizes paper Definition 4.6, equations (4.5)-(4.7), and the
source statement of Proposition 4.7.  The
truncated domain is stated in the same partition form as (4.5): for some
`k in [1:N]`, the literal one-based particle-label set `[N]` is partitioned
into `k` nonempty blocks `lambda_j`; the connected components of the unique
C-molecule reduction of the E-trajectory on `[0,tau]` correspond bijectively
to those blocks; every block has cardinality at most `Lambda`; and every
corresponding component has recollision number at most `Gamma`.

The unique history-local C-reduction still crosses the explicit semantic
boundary isolated in `TruncatedDynamics.lean`.  Consequently the context
below requires a semantically certified Definition-4.3 reduction interface
and a supplied E-dynamics realization.  Neither existence of that interface
nor existence of the total E-realization is asserted in this file.

The paper uses one-based labels `[N]`, whereas modified dynamics uses `Fin N`.
Both carriers and their exact equivalence are public below; equation (4.5)
is expressed on the literal one-based carrier.  No ordered enumeration of
the blocks is introduced: `Finpartition` represents the unordered member of
`P_N^k` printed in the source.

Proposition 4.7's trajectory coincidence is recorded below as an explicit
named proposition.  It is not derivable from the current certificates alone:
the paper's proof uses monotonicity of the C-reduction cluster bounds over all
prefixes of the E-history and uniqueness/comparison of the E- and T-dynamics.
Neither semantic theorem has yet been formalized.  Conditional on the exact
trajectory-coincidence proposition, both flow-operator conclusions are proved
from the fiber-sum definition (3.4); summability remains an explicit input
because `modifiedFlowOperator` deliberately exposes that analytic boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Literal one-based particle labels -/

/-- The paper's one-based particle-label carrier `[N] = {1, ..., N}`. -/
abbrev Definition46ParticleLabel (N : ℕ) :=
  {label : ℕ // label ∈ Finset.Icc 1 N}

/-- The zero-based physical particle `i : Fin N` has paper label `i+1`. -/
def definition46FinToParticleLabel {N : ℕ} (particle : Fin N) :
    Definition46ParticleLabel N :=
  ⟨particle.1 + 1, by
    simp only [Finset.mem_Icc]
    omega⟩

/-- Exact one-based/zero-based relabeling used at the Definition-4.6
boundary. -/
def definition46ParticleLabelEquivFin (N : ℕ) :
    Definition46ParticleLabel N ≃ Fin N where
  toFun label := ⟨label.1 - 1, by
    have hlabel := Finset.mem_Icc.mp label.2
    omega⟩
  invFun := definition46FinToParticleLabel
  left_inv label := by
    apply Subtype.ext
    have hlabel := Finset.mem_Icc.mp label.2
    simp only [definition46FinToParticleLabel]
    omega
  right_inv particle := by
    apply Fin.ext
    simp only [definition46FinToParticleLabel]
    omega

@[simp]
theorem definition46ParticleLabelEquivFin_symm_apply {N : ℕ}
    (particle : Fin N) :
    (definition46ParticleLabelEquivFin N).symm particle =
      definition46FinToParticleLabel particle :=
  rfl

/-! ## The source partition `P_N^k` -/

/-- An unordered partition of the literal label set `[N]` into exactly `k`
nonempty blocks.  This is the source object denoted by an element of
`P_N^k` in equation (4.5). -/
structure Definition46PaperParticlePartition (N k : ℕ) where
  partition :
    Finpartition (Finset.univ : Finset (Definition46ParticleLabel N))
  partCount_eq : partition.parts.card = k

namespace Definition46PaperParticlePartition

/-- Every block in a paper particle partition is nonempty. -/
theorem part_nonempty {N k : ℕ}
    (paperPartition : Definition46PaperParticlePartition N k)
    {block : Finset (Definition46ParticleLabel N)}
    (hblock : block ∈ paperPartition.partition.parts) : block.Nonempty := by
  exact Finset.nonempty_iff_ne_empty.mpr
    (paperPartition.partition.ne_bot hblock)

end Definition46PaperParticlePartition

/-! ## Components and their physical label sets -/

/-- The literal one-based set `p(M_j)` of physical particles in one selected
C-molecule component. -/
def definition46ComponentParticleLabels {N : ℕ}
    (view : Definition43CMoleculePrefixView N)
    (component : view.Component) :
    Finset (Definition46ParticleLabel N) := by
  classical
  exact Finset.univ.filter fun label =>
    view.componentOfParticle (definition46ParticleLabelEquivFin N label) =
      component

@[simp]
theorem mem_definition46ComponentParticleLabels {N : ℕ}
    (view : Definition43CMoleculePrefixView N)
    (component : view.Component)
    (label : Definition46ParticleLabel N) :
    label ∈ definition46ComponentParticleLabels view component ↔
      view.componentOfParticle (definition46ParticleLabelEquivFin N label) =
        component := by
  classical
  simp [definition46ComponentParticleLabels]

/-- In the zero-layer Footnote-6 branch, the literal one-based particle set
of each isolated component is a singleton. -/
theorem definition46ZeroLayerComponentParticleLabels_card
    {N : ℕ} (component : Fin N) :
    (definition46ComponentParticleLabels
      (.zeroLayer : Definition43CMoleculePrefixView N) component).card = 1 := by
  let target : Finset (Fin N) := {component}
  calc
    (definition46ComponentParticleLabels
      (.zeroLayer : Definition43CMoleculePrefixView N) component).card =
        target.card := by
      apply Finset.card_bij
        (fun label _ => definition46ParticleLabelEquivFin N label)
      · intro label hlabel
        rw [Finset.mem_singleton]
        exact (mem_definition46ComponentParticleLabels
          (.zeroLayer : Definition43CMoleculePrefixView N)
          component label).mp hlabel
      · intro first _ second _ heq
        exact (definition46ParticleLabelEquivFin N).injective heq
      · intro particle hparticle
        have hparticle_eq : particle = component := by
          simpa [target] using hparticle
        subst particle
        let label := (definition46ParticleLabelEquivFin N).symm component
        refine ⟨label, ?_, ?_⟩
        · rw [mem_definition46ComponentParticleLabels]
          exact (definition46ParticleLabelEquivFin N).apply_symm_apply component
        · exact (definition46ParticleLabelEquivFin N).apply_symm_apply component
    _ = 1 := by simp [target]

/-- For a positive C-molecule view, literal paper labels in a component are
in exact bijection with the molecule particle lines in that component. -/
theorem definition46PositiveComponentParticleLabels_card
    {N : ℕ} (positive : Definition43PositiveCMoleculePrefixView N)
    (component : positive.data.incidence.MoleculeComponent) :
    (definition46ComponentParticleLabels
        (.positiveLayers positive) component).card =
      positive.data.incidence.moleculeComponentParticleLineNumber
        positive.wellFormed.lineEndWellFormed component := by
  change
    (definition46ComponentParticleLabels (.positiveLayers positive)
      component).card =
    (positive.data.incidence.moleculeComponentLines
      positive.wellFormed.lineEndWellFormed component).card
  apply Finset.card_bij
    (fun label _ => positive.particleLabelEquiv.symm
      (definition46ParticleLabelEquivFin N label))
  · intro label hlabel
    rw [positive.data.incidence.mem_moleculeComponentLines]
    exact (mem_definition46ComponentParticleLabels
      (.positiveLayers positive) component label).mp hlabel
  · intro first _ second _ heq
    apply (definition46ParticleLabelEquivFin N).injective
    simpa using congrArg positive.particleLabelEquiv heq
  · intro line hline
    let label : Definition46ParticleLabel N :=
      (definition46ParticleLabelEquivFin N).symm
        (positive.particleLabelEquiv line)
    have hlabel_apply : definition46ParticleLabelEquivFin N label =
        positive.particleLabelEquiv line :=
      (definition46ParticleLabelEquivFin N).apply_symm_apply _
    refine ⟨label, ?_, ?_⟩
    · rw [mem_definition46ComponentParticleLabels]
      change positive.data.incidence.moleculeComponentOfLine
        positive.wellFormed.lineEndWellFormed
        (positive.particleLabelEquiv.symm
          (definition46ParticleLabelEquivFin N label)) = component
      rw [hlabel_apply, positive.particleLabelEquiv.symm_apply_apply]
      simpa using hline
    · apply positive.particleLabelEquiv.injective
      rw [positive.particleLabelEquiv.apply_symm_apply, hlabel_apply]

/-- The cardinality `|p(M_j)|` in equation (4.5) is exactly the
particle-line count `|M_j|_p` used in Proposition 4.5(5) and downstream. -/
theorem definition46ComponentParticleLabels_card_eq_particleLineNumber
    {N : ℕ} (view : Definition43CMoleculePrefixView N)
    (component : view.Component) :
    (definition46ComponentParticleLabels view component).card =
      view.componentParticleLineNumber component := by
  cases view with
  | zeroLayer =>
      exact definition46ZeroLayerComponentParticleLabels_card component
  | positiveLayers positive =>
      exact definition46PositiveComponentParticleLabels_card positive component

/-- Equation (4.5)'s complete witness for one selected C-reduction view.

`componentEquiv` identifies the components `M_j` with the unordered blocks
`lambda_j`.  `particleLabels_map` is the literal equality
`p(M_j) = lambda_j`; the final two fields are exactly
`|lambda_j| <= Lambda` and `rho(M_j) <= Gamma`. -/
structure Definition46ClusterPartitionWitness
    {N : ℕ} (Lambda Gamma : ℕ)
    (view : Definition43CMoleculePrefixView N) where
  k : ℕ
  k_mem : k ∈ Finset.Icc 1 N
  paperPartition : Definition46PaperParticlePartition N k
  componentEquiv :
    view.Component ≃
      {block : Finset (Definition46ParticleLabel N) //
        block ∈ paperPartition.partition.parts}
  particleLabels_map : ∀ component,
    definition46ComponentParticleLabels view component =
      (componentEquiv component).1
  part_size_le :
    ∀ block ∈ paperPartition.partition.parts, block.card ≤ Lambda
  recollisionNumber_le : ∀ component,
    view.componentRecollisionNumber component ≤ (Gamma : ℤ)

namespace Definition46ClusterPartitionWitness

/-- Every component's literal physical-particle set has the exact source
cardinality bound. -/
theorem componentParticleLabels_card_le
    {N Lambda Gamma : ℕ} {view : Definition43CMoleculePrefixView N}
    (witness : Definition46ClusterPartitionWitness Lambda Gamma view)
    (component : view.Component) :
    (definition46ComponentParticleLabels view component).card ≤ Lambda := by
  rw [witness.particleLabels_map component]
  exact witness.part_size_le (witness.componentEquiv component).1
    (witness.componentEquiv component).2

/-- Equation (4.5)'s block bound is precisely the particle-line cluster
bound, not the unsubscripted atom count from Definition 3.6. -/
theorem componentParticleLineNumber_le
    {N Lambda Gamma : ℕ} {view : Definition43CMoleculePrefixView N}
    (witness : Definition46ClusterPartitionWitness Lambda Gamma view)
    (component : view.Component) :
    view.componentParticleLineNumber component ≤ Lambda := by
  rw [← definition46ComponentParticleLabels_card_eq_particleLineNumber]
  exact witness.componentParticleLabels_card_le component

/-- The witness retains equation (4.5)'s exact component recollision
threshold. -/
theorem componentRecollisionNumber_le
    {N Lambda Gamma : ℕ} {view : Definition43CMoleculePrefixView N}
    (witness : Definition46ClusterPartitionWitness Lambda Gamma view)
    (component : view.Component) :
    view.componentRecollisionNumber component ≤ (Gamma : ℤ) :=
  witness.recollisionNumber_le component

end Definition46ClusterPartitionWitness

/-! ## E-history and the selected C-reduction -/

/-- The exact external inputs needed to read Definition 4.6 in the current
formalization: a semantically certified history-local C-reduction interface
and a supplied total E-dynamics realization. -/
structure Definition46Context
    (d N : ℕ) (epsilon : ℝ) (tau : ℝ≥0) (Lambda Gamma : ℕ) where
  truncation : SemanticallyCertifiedDefinition43TruncationContext
    d N epsilon tau Lambda Gamma
  extendedRealization : ExtendedDynamicsRealization d N epsilon

/-- The admissible E-history on the literal interval `[0,tau]` starting at
`z0`. -/
def definition46ExtendedHistory
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) :
    AdmissibleHistory d N epsilon tau :=
  (context.extendedRealization.certificate z0).history tau

/-- The selected unique C-molecule reduction of the E-history on `[0,tau]`,
relative to the explicit semantic interface. -/
def definition46ExtendedReductionView
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) :
    Definition43CMoleculePrefixView N :=
  context.truncation.toDefinition43TruncationContext.reductionOracle.selected
    tau (definition46ExtendedHistory context z0)

/-! ## Equations (4.5)-(4.6) -/

/-- Membership in the truncated domain `D_N^(Lambda,Gamma)` of equation
(4.5), retaining its existential union over `k` and `P_N^k`. -/
def Definition46TruncatedDomainMembership
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) : Prop :=
  Nonempty (Definition46ClusterPartitionWitness Lambda Gamma
    (definition46ExtendedReductionView context z0))

/-- Paper equation (4.5): the truncated domain as a set of ambient initial
configurations. -/
def definition46TruncatedDomain
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma) :
    Set (Boltzmann.Configuration d N) :=
  {z0 | Definition46TruncatedDomainMembership context z0}

@[simp]
theorem mem_definition46TruncatedDomain_iff
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) :
    z0 ∈ definition46TruncatedDomain context ↔
      Definition46TruncatedDomainMembership context z0 :=
  Iff.rfl

/-- Membership in the truncated domain gives the exact particle-line and
recollision bounds for every component of the selected E-reduction at the
final time `tau`.  This is the direct content of equation (4.5); no prefix
monotonicity is used. -/
theorem definition46TruncatedDomainMembership_finalClusterBounds
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N)
    (membership : Definition46TruncatedDomainMembership context z0) :
    Definition43SelectedClusterBounds .particleLineCount
      context.truncation.toDefinition43TruncationContext tau
      ((context.extendedRealization.certificate z0).history tau) := by
  rcases membership with ⟨witness⟩
  change ∀ component : (definition46ExtendedReductionView context z0).Component,
    (definition46ExtendedReductionView context z0).componentParticleLineNumber
          component ≤ Lambda ∧
      (definition46ExtendedReductionView context z0).componentRecollisionNumber
          component ≤ (Gamma : ℤ)
  intro component
  exact ⟨witness.componentParticleLineNumber_le component,
    witness.componentRecollisionNumber_le component⟩

/-- The all-prefix cluster-bound assertion used in the first paragraph of
the proof of Proposition 4.7.  Equation (4.5) directly supplies only its
`t = tau` instance above.  Deriving this predicate requires the still-open
monotonicity/time-consistency theory for semantic C-reductions. -/
def Definition46ExtendedPrefixClusterBounds
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) : Prop :=
  ∀ t : ℝ≥0, t ∈ Set.Icc 0 tau →
    Definition43SelectedClusterBounds .particleLineCount
      context.truncation.toDefinition43TruncationContext t
      ((context.extendedRealization.certificate z0).history t)

/-- The exact missing final-to-prefix implication in the paper's
Proposition-4.7 proof.  It is a named semantic target, not a theorem claimed
by this file. -/
def Definition46FinalBoundsImplyPrefixBoundsClaim
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma) : Prop :=
  ∀ z0 : Boltzmann.Configuration d N,
    Definition46TruncatedDomainMembership context z0 →
      Definition46ExtendedPrefixClusterBounds context z0

/-- Paper equation (4.6): the error domain is exactly the complement of the
truncated domain in the full ambient configuration space. -/
def definition46ErrorDomain
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma) :
    Set (Boltzmann.Configuration d N) :=
  (definition46TruncatedDomain context)ᶜ

@[simp]
theorem mem_definition46ErrorDomain_iff
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) :
    z0 ∈ definition46ErrorDomain context ↔
      z0 ∉ definition46TruncatedDomain context :=
  Iff.rfl

/-- The indicator `1_{D_N^(Lambda,Gamma)}` used immediately after equation
(4.6). -/
noncomputable def definition46TruncatedDomainIndicator
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) : ℝ := by
  classical
  exact if z0 ∈ definition46TruncatedDomain context then 1 else 0

/-- The indicator `1_{E_N^(Lambda,Gamma)}` used immediately after equation
(4.6). -/
noncomputable def definition46ErrorDomainIndicator
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) : ℝ := by
  classical
  exact if z0 ∈ definition46ErrorDomain context then 1 else 0

/-- The exact indicator identity printed after equation (4.6). -/
theorem definition46ErrorDomainIndicator_eq_one_sub
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) :
    definition46ErrorDomainIndicator context z0 =
      1 - definition46TruncatedDomainIndicator context z0 := by
  classical
  by_cases h : z0 ∈ definition46TruncatedDomain context
  · have hError : z0 ∉ definition46ErrorDomain context := by
      simpa [definition46ErrorDomain] using h
    simp [definition46ErrorDomainIndicator,
      definition46TruncatedDomainIndicator, h, hError]
  · have hError : z0 ∈ definition46ErrorDomain context := by
      simpa [definition46ErrorDomain] using h
    simp [definition46ErrorDomainIndicator,
      definition46TruncatedDomainIndicator, h, hError]

/-! ## Proposition 4.7 -/

/-- Pointwise meaning of “`f` is supported in
`D_N^(Lambda,Gamma)`” used in Proposition 4.7: `f` vanishes off that
domain.  This avoids introducing a stronger topological-closure condition. -/
def Definition46SupportedInTruncatedDomain
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {E : Type*} [Zero E]
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (f : Boltzmann.Configuration d N → E) : Prop :=
  ∀ z0 : Boltzmann.Configuration d N,
    z0 ∉ definition46TruncatedDomain context → f z0 = 0

/-- Multiplication by `1_{D_N^(Lambda,Gamma)}` for an arbitrary zero-valued
codomain.  For real-valued functions this is literally the pointwise product
with `definition46TruncatedDomainIndicator`, as proved below. -/
noncomputable def definition46TruncatedDomainRestriction
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {E : Type*} [Zero E]
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (f : Boltzmann.Configuration d N → E) :
    Boltzmann.Configuration d N → E :=
  (definition46TruncatedDomain context).indicator f

/-- Multiplication by the truncated-domain indicator has support in the
truncated domain in the exact pointwise sense above. -/
theorem definition46TruncatedDomainRestriction_supported
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {E : Type*} [Zero E]
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (f : Boltzmann.Configuration d N → E) :
    Definition46SupportedInTruncatedDomain context
      (definition46TruncatedDomainRestriction context f) := by
  intro z0 hnotMem
  exact Set.indicator_of_notMem hnotMem f

/-- For real-valued functions, the restriction above is exactly the printed
pointwise product `1_D * f`. -/
theorem definition46TruncatedDomainRestriction_eq_indicator_mul
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (f : Boltzmann.Configuration d N → ℝ)
    (z0 : Boltzmann.Configuration d N) :
    definition46TruncatedDomainRestriction context f z0 =
      definition46TruncatedDomainIndicator context z0 * f z0 := by
  classical
  by_cases h : z0 ∈ definition46TruncatedDomain context
  · simp [definition46TruncatedDomainRestriction,
      definition46TruncatedDomainIndicator, h]
  · simp [definition46TruncatedDomainRestriction,
      definition46TruncatedDomainIndicator, h]

/-- The source-exact dynamical content of Proposition 4.7, using the
particle-line reading required by Proposition 4.5(5) and Definition 4.6.

For every initial state in `D_N^(Lambda,Gamma)` and every literal
`t in [0,tau]`, the supplied T- and E-trajectories coincide.  The two
flow-operator statements in Proposition 4.7 are derived below, so they are
not duplicated as fields of this predicate.  No declaration here asserts
that this proposition is inhabited. -/
def Proposition47Claim
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (truncatedRealization : Definition43TruncatedDynamicsRealization
      .particleLineCount
      context.truncation.toDefinition43TruncationContext) : Prop :=
  ∀ (z0 : Boltzmann.Configuration d N),
    z0 ∈ definition46TruncatedDomain context →
      ∀ t : ℝ≥0, t ∈ Set.Icc 0 tau →
        (truncatedRealization.certificate z0).trajectory t =
          (context.extendedRealization.certificate z0).trajectory t

/-- Source-facing name for Proposition 4.7.  Its first clause is the
trajectory equality above; the supported-function identity and equation
(4.7) are theorems derived from the same predicate below, exactly as in the
paper's proof. -/
def Proposition47SourceStatement
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (truncatedRealization : Definition43TruncatedDynamicsRealization
      .particleLineCount
      context.truncation.toDefinition43TruncationContext) : Prop :=
  Proposition47Claim context truncatedRealization

/-- Proposition 4.7's first conclusion in the source-facing flow-map
notation `H_N^(Lambda,Gamma)(t)(z0) = H_N^E(t)(z0)`. -/
theorem proposition47_flowMap_eq
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (truncatedRealization : Definition43TruncatedDynamicsRealization
      .particleLineCount
      context.truncation.toDefinition43TruncationContext)
    (claim : Proposition47Claim context truncatedRealization)
    (z0 : Boltzmann.Configuration d N)
    (hdomain : z0 ∈ definition46TruncatedDomain context)
    (t : ℝ≥0) (ht : t ∈ Set.Icc 0 tau) :
    definition43TruncatedFlowMap truncatedRealization t z0 =
      extendedFlowMap context.extendedRealization t z0 :=
  claim z0 hdomain t ht

/-- Proposition 4.7's supported-input flow-operator identity.

The proof is the source argument (4.8): rewrite both subtype fiber sums as
ambient sums.  On `D_N^(Lambda,Gamma)` their fiber indicators agree by flow
coincidence, and outside the domain both summands vanish by the support
hypothesis.  The two summability proofs are explicit only because equation
(3.4)'s signed/general fiber sum has that interface in Lean. -/
theorem proposition47_flowOperator_eq_of_supported
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (truncatedRealization : Definition43TruncatedDynamicsRealization
      .particleLineCount
      context.truncation.toDefinition43TruncationContext)
    (claim : Proposition47Claim context truncatedRealization)
    (t : ℝ≥0) (ht : t ∈ Set.Icc 0 tau)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (supported : Definition46SupportedInTruncatedDomain context f)
    (truncatedSummable : ModifiedFlowFiberSummable
      truncatedRealization t f)
    (extendedSummable : ModifiedFlowFiberSummable
      context.extendedRealization t f) :
    modifiedFlowOperator truncatedRealization t f truncatedSummable =
      modifiedFlowOperator context.extendedRealization t f
        extendedSummable := by
  funext z
  rw [modifiedFlowOperator_eq_tsum, modifiedFlowOperator_eq_tsum,
    tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro z0
  by_cases hdomain : z0 ∈ definition46TruncatedDomain context
  · have hflow := claim z0 hdomain t ht
    change modifiedFlowMap truncatedRealization t z0 =
      modifiedFlowMap context.extendedRealization t z0 at hflow
    by_cases htruncated : modifiedFlowMap truncatedRealization t z0 = z
    · have hextended :
          modifiedFlowMap context.extendedRealization t z0 = z := by
        rw [← hflow]
        exact htruncated
      have htruncatedMem : z0 ∈
          modifiedFlowPreimageSet truncatedRealization t z := htruncated
      have hextendedMem : z0 ∈
          modifiedFlowPreimageSet context.extendedRealization t z := hextended
      rw [Set.indicator_of_mem htruncatedMem,
        Set.indicator_of_mem hextendedMem]
    · have hextended :
          modifiedFlowMap context.extendedRealization t z0 ≠ z := by
        intro heq
        apply htruncated
        rw [hflow]
        exact heq
      have htruncatedMem : z0 ∉
          modifiedFlowPreimageSet truncatedRealization t z := htruncated
      have hextendedMem : z0 ∉
          modifiedFlowPreimageSet context.extendedRealization t z := hextended
      rw [Set.indicator_of_notMem htruncatedMem,
        Set.indicator_of_notMem hextendedMem]
  · have hf : f z0 = 0 := supported z0 hdomain
    by_cases htruncated : modifiedFlowMap truncatedRealization t z0 = z
    · have htruncatedMem : z0 ∈
          modifiedFlowPreimageSet truncatedRealization t z := htruncated
      rw [Set.indicator_of_mem htruncatedMem, hf]
      by_cases hextended :
          modifiedFlowMap context.extendedRealization t z0 = z
      · have hextendedMem : z0 ∈
            modifiedFlowPreimageSet context.extendedRealization t z := hextended
        rw [Set.indicator_of_mem hextendedMem, hf]
      · have hextendedMem : z0 ∉
            modifiedFlowPreimageSet context.extendedRealization t z := hextended
        rw [Set.indicator_of_notMem hextendedMem]
    · have htruncatedMem : z0 ∉
          modifiedFlowPreimageSet truncatedRealization t z := htruncated
      rw [Set.indicator_of_notMem htruncatedMem]
      by_cases hextended :
          modifiedFlowMap context.extendedRealization t z0 = z
      · have hextendedMem : z0 ∈
            modifiedFlowPreimageSet context.extendedRealization t z := hextended
        rw [Set.indicator_of_mem hextendedMem, hf]
      · have hextendedMem : z0 ∉
            modifiedFlowPreimageSet context.extendedRealization t z := hextended
        rw [Set.indicator_of_notMem hextendedMem]

/-- Equation (4.7): for general `f`, the T- and E-flow operators agree
after multiplication by `1_{D_N^(Lambda,Gamma)}`. -/
theorem proposition47_equation47
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (truncatedRealization : Definition43TruncatedDynamicsRealization
      .particleLineCount
      context.truncation.toDefinition43TruncationContext)
    (claim : Proposition47Claim context truncatedRealization)
    (t : ℝ≥0) (ht : t ∈ Set.Icc 0 tau)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (truncatedSummable : ModifiedFlowFiberSummable truncatedRealization t
      (definition46TruncatedDomainRestriction context f))
    (extendedSummable : ModifiedFlowFiberSummable context.extendedRealization t
      (definition46TruncatedDomainRestriction context f)) :
    modifiedFlowOperator truncatedRealization t
        (definition46TruncatedDomainRestriction context f)
        truncatedSummable =
      modifiedFlowOperator context.extendedRealization t
        (definition46TruncatedDomainRestriction context f)
        extendedSummable :=
  proposition47_flowOperator_eq_of_supported context truncatedRealization
    claim t ht (definition46TruncatedDomainRestriction context f)
    (definition46TruncatedDomainRestriction_supported context f)
    truncatedSummable extendedSummable

end

end Boltzmann.HardSphere
