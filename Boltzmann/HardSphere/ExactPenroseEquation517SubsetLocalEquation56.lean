module

public import Boltzmann.HardSphere.ExactPenroseEquation517ComplementExpansionBoundary

/-!
# Subset-local equation (5.6) on the original ambient particle carrier

Equation (5.17) applies the one-layer expansion (5.6) to the complementary
particle set `[N] \ p(M)`.  The full-particle-set carrier in Lemma 5.5 cannot
be reused by replacing `N` with the cardinality of that complement: doing so
would require a simultaneous conjugation of configurations, dynamics,
Lebesgue measure, labels, and every molecule operator.

This file instead keeps the literal ambient carrier `[N]`.  It introduces
bounded one-layer C-molecules whose physical label set is an arbitrary
literal subset `active : Definition51ParticleSubset N`, unordered families
of connected components covering exactly `active`, and an exact finite
enumeration of those families.  The number of nonempty components is bounded
by `active.card`; when `active` is empty, the count carrier therefore has only
the zero-component branch and never postulates a component.  Constructing the
physical empty molecule/family and proving its uniqueness and operator
identity are not part of this carrier result.

The final construction starts from a cap-locked subset-local finite
equation-(5.6) expansion whose left-hand side is the fiber-sum operator of
`definition51ExtendedPartialFlowMap` on `active`.  For
`active = [N] \ p(M)`, exact carrier equivalences and finite reindexing build
`Definition510Equation517ComplementEquation56Boundary`.  The construction
never changes the ambient configuration type and preserves the operator
orientation

`complementary flow = finite sum of discarded blocks`.

The dynamical proof of the subset-local Lemma 5.6, the almost-everywhere
representative choice, and a typed identification of each supplied family
block with the Definition-5.3 indicator/product-flow expression remain to be
formalized.  In the final conditional structure they are encapsulated only by
the supplied block family and operator equality; they are not consequences
of the carrier algebra proved here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Literal natural-number labels of an ambient particle subset -/

/-- The natural-number image of a literal one-based particle subset of
`[N]`.  Retaining this image separately avoids identifying the subtype
carrier with an initial segment of the same cardinality. -/
def definition510Equation517ParticleSubsetLabelSet
    {N : ℕ} (active : Definition51ParticleSubset N) : Finset ℕ :=
  active.image fun label ↦ label.1

@[simp]
theorem mem_definition510Equation517ParticleSubsetLabelSet_iff
    {N : ℕ} (active : Definition51ParticleSubset N) (label : ℕ) :
    label ∈ definition510Equation517ParticleSubsetLabelSet active ↔
      ∃ particle : Definition46ParticleLabel N,
        particle ∈ active ∧ particle.1 = label := by
  simp [definition510Equation517ParticleSubsetLabelSet]

/-- Every natural-number label in a literal subset of `[N]` remains in the
paper's one-based interval. -/
theorem definition510Equation517ParticleSubsetLabelSet_subset_Icc
    {N : ℕ} (active : Definition51ParticleSubset N) :
    definition510Equation517ParticleSubsetLabelSet active ⊆
      Finset.Icc 1 N := by
  intro label hlabel
  obtain ⟨particle, _hactive, rfl⟩ :=
    (mem_definition510Equation517ParticleSubsetLabelSet_iff
      active label).mp hlabel
  exact particle.2

/-- The natural labels of the literal complement inside `[N]` are exactly
the finite-set difference printed in equation (5.26). -/
theorem definition510Equation517ComplementParticleSubset_labelSet
    {N : ℕ} (retained : LabeledMolecule) :
    definition510Equation517ParticleSubsetLabelSet
        (definition510Equation517ComplementParticleSubset N retained) =
      Finset.Icc 1 N \ retained.labels.labelSet := by
  ext label
  rw [Finset.mem_sdiff]
  constructor
  · intro hlabel
    obtain ⟨particle, hactive, hvalue⟩ :=
      (mem_definition510Equation517ParticleSubsetLabelSet_iff
        (definition510Equation517ComplementParticleSubset N retained)
        label).mp hlabel
    have hnotRetained : particle.1 ∉ retained.labels.labelSet :=
      (mem_definition510Equation517ComplementParticleSubset_iff
        retained particle).mp hactive
    exact ⟨by simpa [hvalue] using particle.2,
      by simpa [hvalue] using hnotRetained⟩
  · rintro ⟨hambient, hnotRetained⟩
    let particle : Definition46ParticleLabel N := ⟨label, hambient⟩
    have hactive : particle ∈
        definition510Equation517ComplementParticleSubset N retained :=
      (mem_definition510Equation517ComplementParticleSubset_iff
        retained particle).mpr hnotRetained
    exact
      (mem_definition510Equation517ParticleSubsetLabelSet_iff
        (definition510Equation517ComplementParticleSubset N retained)
        label).mpr ⟨particle, hactive, rfl⟩

/-! ## Bounded one-layer C-molecules on an active subset -/

/-- A labeled, bounded, one-layer C-molecule whose physical labels are
exactly the natural-number image of `active`.

The bounds are the exact per-cluster bounds used by Definition 5.7.  Since
the molecule is a C-molecule, its exact clusters are its complete connected
components; the component presentation below additionally records the
literal component bounds used in Lemma 5.5. -/
structure Definition510Equation517SubsetLocalOneLayerCMolecule
    (N ell : ℕ) (parameters : Definition57Parameters)
    (active : Definition51ParticleSubset N) where
  molecule : LabeledMolecule
  layer_positive : 1 ≤ ell
  singleLayer : Definition57IsSingleLayerAt ell molecule
  isCMolecule : molecule.data.IsCMolecule
  bounded : Definition57ExactEveryClusterWithinBounds parameters molecule
  labels_eq_active :
    molecule.labels.labelSet =
      definition510Equation517ParticleSubsetLabelSet active

namespace Definition510Equation517SubsetLocalOneLayerCMolecule

variable {N ell : ℕ} {parameters : Definition57Parameters}
  {active : Definition51ParticleSubset N}

/-- Every label of an active-subset molecule lies in the original ambient
interval `[1,N]`. -/
theorem labels_subset_Icc
    (M : Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters active) :
    M.molecule.labels.labelSet ⊆ Finset.Icc 1 N := by
  rw [M.labels_eq_active]
  exact definition510Equation517ParticleSubsetLabelSet_subset_Icc active

/-- Canonically realize an active-subset labeled molecule on the literal
Definition-5.3 carrier inside the original `[N]`. -/
def toOneLayerCMolecule
    (M : Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters active) :
    Definition53OneLayerCMolecule N ell where
  data := M.molecule.data
  wellFormed := M.molecule.wellFormed
  isCMolecule := M.isCMolecule
  layer_positive := M.layer_positive
  lowestLayer_eq := M.singleLayer.1
  highestLayer_eq := M.singleLayer.2
  particleSet :=
    definition510Equation517LabeledMoleculeParticleSubset N M.molecule
  lineLabelEquiv :=
    definition510Equation517LabeledMoleculeLineLabelEquiv
      M.molecule M.labels_subset_Icc

@[simp]
theorem toOneLayerCMolecule_data
    (M : Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters active) :
    M.toOneLayerCMolecule.data = M.molecule.data :=
  rfl

/-- The canonical Definition-5.3 carrier is not merely equicardinal with
`active`; it is literally the same finset of ambient labels. -/
@[simp]
theorem toOneLayerCMolecule_particleSet
    (M : Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters active) :
    M.toOneLayerCMolecule.particleSet = active := by
  ext label
  change label ∈
      definition510Equation517LabeledMoleculeParticleSubset
        N M.molecule ↔ label ∈ active
  rw [mem_definition510Equation517LabeledMoleculeParticleSubset_iff,
    M.labels_eq_active,
    mem_definition510Equation517ParticleSubsetLabelSet_iff]
  constructor
  · rintro ⟨particle, hactive, hvalue⟩
    have : particle = label := by
      apply Subtype.ext
      exact hvalue
    simpa [this] using hactive
  · intro hactive
    exact ⟨label, hactive, rfl⟩

@[simp]
theorem toOneLayerCMolecule_particleLabel_value
    (M : Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters active)
    (line : M.molecule.data.incidence.Line) :
    (M.toOneLayerCMolecule.particleLabel line).1 =
      M.molecule.labels line :=
  rfl

/-- The active molecule has exactly `active.card` particle lines, without
replacing its line or configuration carrier by an initial segment. -/
theorem particleLineNumber_eq_card_active
    (M : Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters active) :
    M.molecule.data.incidence.particleLineNumber = active.card := by
  rw [← fintypeCard_line]
  calc
    Fintype.card M.molecule.data.incidence.Line =
        Fintype.card
          (Definition51SubsetLabel M.toOneLayerCMolecule.particleSet) :=
      Fintype.card_congr M.toOneLayerCMolecule.lineLabelEquiv
    _ = M.toOneLayerCMolecule.particleSet.card :=
      Fintype.card_coe _
    _ = active.card := by
      rw [M.toOneLayerCMolecule_particleSet]

end Definition510Equation517SubsetLocalOneLayerCMolecule

/-! ## Exact complement-fiber identification -/

/-- Active-subset molecules on the literal complement are exactly the
discarded-complement fiber used after equation (5.26).

The inverse uses the supplied positive layer index to construct the
Definition-5.3 carrier.  No relabeling to `Fin active.card` occurs. -/
def definition510Equation517SubsetLocalComplementCarrierEquiv
    {N ell : ℕ} (parameters : Definition57Parameters)
    (retained : LabeledMolecule) (ell_positive : 1 ≤ ell) :
    Definition510Equation517SubsetLocalOneLayerCMolecule
        N ell parameters
          (definition510Equation517ComplementParticleSubset N retained) ≃
      Definition510Equation517DiscardedComplementFiber
        N ell parameters retained where
  toFun active :=
    { discarded := active.molecule
      discarded_singleLayer := active.singleLayer
      discarded_isCMolecule := active.isCMolecule
      discarded_bounded := active.bounded
      discardedLabels_eq := by
        rw [active.labels_eq_active,
          definition510Equation517ComplementParticleSubset_labelSet] }
  invFun discarded :=
    { molecule := discarded.discarded
      layer_positive := ell_positive
      singleLayer := discarded.discarded_singleLayer
      isCMolecule := discarded.discarded_isCMolecule
      bounded := discarded.discarded_bounded
      labels_eq_active := by
        rw [definition510Equation517ComplementParticleSubset_labelSet]
        exact discarded.discardedLabels_eq }
  left_inv active := by
    cases active
    rfl
  right_inv discarded := by
    cases discarded
    rfl

/-! ## Unordered component families covering exactly the active subset -/

/-- The carrier-level assertion that a displayed C-molecule is the exact
connected component selected from one active-subset ambient molecule. -/
abbrev Definition510Equation517SubsetLocalComponentRealizationPredicate
    (N ell : ℕ) (parameters : Definition57Parameters)
    (active : Definition51ParticleSubset N) :=
  (ambient : Definition510Equation517SubsetLocalOneLayerCMolecule
    N ell parameters active) →
    ambient.molecule.data.incidence.MoleculeComponent →
      Definition53OneLayerCMolecule N ell → Prop

/-- An unordered duplicate-free family of exactly `k` nonempty connected
components of one bounded active-subset molecule.

The component particle sets cover `active`, not `Finset.univ`.  Thus the
definition remains on the original ambient carrier and correctly permits
the zero-component family when `active` is empty. -/
structure Definition510Equation517SubsetLocalUnorderedComponentFamily
    (N ell : ℕ) (parameters : Definition57Parameters)
    (active : Definition51ParticleSubset N) (k : ℕ)
    (IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active) where
  ambient : Definition510Equation517SubsetLocalOneLayerCMolecule
    N ell parameters active
  members : Finset (Definition53OneLayerCMolecule N ell)
  card_members : members.card = k
  componentEquiv : {M // M ∈ members} ≃
    ambient.molecule.data.incidence.MoleculeComponent
  realizesComponent : ∀ member : {M // M ∈ members},
    IsComponent ambient (componentEquiv member) member.1
  member_connected : ∀ member : {M // M ∈ members},
    Definition55MoleculeConnected member.1
  particleSet_nonempty : ∀ member : {M // M ∈ members},
    member.1.particleSet.Nonempty
  particleSets_disjoint : ∀ first second : {M // M ∈ members},
    first ≠ second → Disjoint first.1.particleSet second.1.particleSet
  particleSets_cover :
    members.biUnion (fun M ↦ M.particleSet) = active
  member_bounded : ∀ member : {M // M ∈ members},
    member.1.data.incidence.particleLineNumber ≤ parameters.Lambda ∧
      definition55MoleculeRecollisionNumber member.1 ≤
        (parameters.Gamma : ℤ)
  componentCount_le_activeParticleCount : k ≤ active.card

/-- The literal local range `0 <= k <= |active|`. -/
abbrev Definition510Equation517SubsetLocalComponentCount
    {N : ℕ} (active : Definition51ParticleSubset N) :=
  Fin (active.card + 1)

/-- The zero-component index, present for every active subset. -/
def definition510Equation517SubsetLocalZeroComponentCount
    {N : ℕ} (active : Definition51ParticleSubset N) :
    Definition510Equation517SubsetLocalComponentCount active :=
  ⟨0, Nat.zero_lt_succ active.card⟩

@[simp]
theorem definition510Equation517SubsetLocalZeroComponentCount_value
    {N : ℕ} (active : Definition51ParticleSubset N) :
    (definition510Equation517SubsetLocalZeroComponentCount active).1 = 0 :=
  rfl

/-- If the active particle set is empty, the count carrier has only the
zero-component branch.  This is a carrier statement; it does not construct
the physical empty molecule or its operator block. -/
theorem definition510Equation517SubsetLocalComponentCount_eq_zero_of_empty
    {N : ℕ} {active : Definition51ParticleSubset N}
    (hactive : active = ∅)
    (count : Definition510Equation517SubsetLocalComponentCount active) :
    count = definition510Equation517SubsetLocalZeroComponentCount active := by
  subst active
  apply Fin.ext
  change count.1 = 0
  apply Nat.lt_one_iff.mp
  have hlt := count.2
  simp only [Finset.card_empty, zero_add] at hlt
  exact hlt

/-- A duplicate-free exact enumeration of unordered local component
families of one fixed size. -/
abbrev Definition510Equation517SubsetLocalUnorderedFamilyEnumeration
    (N ell : ℕ) (parameters : Definition57Parameters)
    (active : Definition51ParticleSubset N)
    (IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active)
    (count : Definition510Equation517SubsetLocalComponentCount active) :=
  Definition55FiniteEnumeration
    (Definition510Equation517SubsetLocalUnorderedComponentFamily
      N ell parameters active count.1 IsComponent)

/-- A duplicate-free exact enumeration of all bounded one-layer
C-molecules with physical particle set exactly `active`. -/
abbrev Definition510Equation517SubsetLocalMoleculeEnumeration
    (N ell : ℕ) (parameters : Definition57Parameters)
    (active : Definition51ParticleSubset N) :=
  Definition55FiniteEnumeration
    (Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters active)

/-- Transport an exact active-molecule enumeration to the exact
discarded-complement fiber.  The cardinality and slot order are unchanged;
only the carrier is transported through the proved complement equivalence. -/
def definition510Equation517SubsetLocalComplementEnumeration
    {N ell : ℕ} (parameters : Definition57Parameters)
    (retained : LabeledMolecule) (ell_positive : 1 ≤ ell)
    (molecules : Definition510Equation517SubsetLocalMoleculeEnumeration
      N ell parameters
        (definition510Equation517ComplementParticleSubset N retained)) :
    Definition55FiniteEnumeration
      (Definition510Equation517DiscardedComplementFiber
        N ell parameters retained) where
  card := molecules.card
  equiv := molecules.equiv.trans
    (definition510Equation517SubsetLocalComplementCarrierEquiv
      parameters retained ell_positive)

@[simp]
theorem definition510Equation517SubsetLocalComplementEnumeration_card
    {N ell : ℕ} (parameters : Definition57Parameters)
    (retained : LabeledMolecule) (ell_positive : 1 ≤ ell)
    (molecules : Definition510Equation517SubsetLocalMoleculeEnumeration
      N ell parameters
        (definition510Equation517ComplementParticleSubset N retained)) :
    (definition510Equation517SubsetLocalComplementEnumeration
      parameters retained ell_positive molecules).card = molecules.card :=
  rfl

@[simp]
theorem definition510Equation517SubsetLocalComplementEnumeration_discarded
    {N ell : ℕ} (parameters : Definition57Parameters)
    (retained : LabeledMolecule) (ell_positive : 1 ≤ ell)
    (molecules : Definition510Equation517SubsetLocalMoleculeEnumeration
      N ell parameters
        (definition510Equation517ComplementParticleSubset N retained))
    (slot : Fin molecules.card) :
    ((definition510Equation517SubsetLocalComplementEnumeration
      parameters retained ell_positive molecules).equiv slot).discarded =
        (molecules.equiv slot).molecule :=
  rfl

/-- The nested local index `sum_{k <= |active|} sum_{families}`. -/
abbrev Definition510Equation517SubsetLocalEquation56FamilyIndex
    {N ell : ℕ} {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (families :
      (count : Definition510Equation517SubsetLocalComponentCount active) →
        Definition510Equation517SubsetLocalUnorderedFamilyEnumeration
          N ell parameters active IsComponent count) :=
  Σ count : Definition510Equation517SubsetLocalComponentCount active,
    Fin (families count).card

/-- Exact finite indexing for the subset-local equation (5.6).

`ambientIndexEquiv` identifies each unordered component family with its
unique ambient active-subset molecule.  Therefore permutations are not
additional indices and no hidden factorial occurs. -/
structure Definition510Equation517SubsetLocalEquation56ExactEnumeration
    {N ell : ℕ} {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    (IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active)
    (molecules : Definition510Equation517SubsetLocalMoleculeEnumeration
      N ell parameters active) where
  families :
    (count : Definition510Equation517SubsetLocalComponentCount active) →
      Definition510Equation517SubsetLocalUnorderedFamilyEnumeration
        N ell parameters active IsComponent count
  ambientIndexEquiv :
    Definition510Equation517SubsetLocalEquation56FamilyIndex families ≃
      Fin molecules.card
  ambient_eq : ∀ index :
      Definition510Equation517SubsetLocalEquation56FamilyIndex families,
    ((families index.1).equiv index.2).ambient =
      molecules.equiv (ambientIndexEquiv index)

namespace Definition510Equation517SubsetLocalEquation56ExactEnumeration

variable {N ell : ℕ} {parameters : Definition57Parameters}
  {active : Definition51ParticleSubset N}
  {IsComponent :
    Definition510Equation517SubsetLocalComponentRealizationPredicate
      N ell parameters active}
  {molecules : Definition510Equation517SubsetLocalMoleculeEnumeration
    N ell parameters active}

/-- The unordered family selected by one nested local index. -/
def familyAt
    (enumeration :
      Definition510Equation517SubsetLocalEquation56ExactEnumeration
        IsComponent molecules)
    (index : Definition510Equation517SubsetLocalEquation56FamilyIndex
      enumeration.families) :
    Definition510Equation517SubsetLocalUnorderedComponentFamily
      N ell parameters active index.1.1 IsComponent :=
  (enumeration.families index.1).equiv index.2

/-- The exact equivalence between the nested unordered-family index and the
bounded active-subset molecule it represents. -/
def familyMoleculeEquiv
    (enumeration :
      Definition510Equation517SubsetLocalEquation56ExactEnumeration
        IsComponent molecules) :
    Definition510Equation517SubsetLocalEquation56FamilyIndex
        enumeration.families ≃
      Definition510Equation517SubsetLocalOneLayerCMolecule
        N ell parameters active :=
  enumeration.ambientIndexEquiv.trans molecules.equiv

/-- The family selected by a nested index has exactly the ambient molecule
selected by the corresponding carrier equivalence. -/
theorem familyAt_ambient
    (enumeration :
      Definition510Equation517SubsetLocalEquation56ExactEnumeration
        IsComponent molecules)
    (index : Definition510Equation517SubsetLocalEquation56FamilyIndex
      enumeration.families) :
    (enumeration.familyAt index).ambient =
      enumeration.familyMoleculeEquiv index :=
  enumeration.ambient_eq index

end Definition510Equation517SubsetLocalEquation56ExactEnumeration

/-! ## The extended partial flow on the active subset -/

/-- The subset-local point map on the original full configuration carrier:
particles in `active` evolve and all other ambient coordinates are frozen. -/
def definition510Equation517SubsetLocalFlowMap
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (active : Definition51ParticleSubset N) (time : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  definition51ExtendedPartialFlowMap truncated.partialDynamics active time

/-- On the literal complement, the subset-local point map is definitionally
the complementary point map used in equation (5.17). -/
@[simp]
theorem definition510Equation517SubsetLocalFlowMap_complement
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (retained : LabeledMolecule) (time : ℝ≥0) :
    definition510Equation517SubsetLocalFlowMap truncated
        (definition510Equation517ComplementParticleSubset N retained) time =
      definition510Equation517ComplementFlowMap
        truncated retained time :=
  rfl

/-- Universal signed-fiber summability for the subset-local extended flow. -/
def Definition510Equation517SubsetLocalFlowUniversallySummable
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (active : Definition51ParticleSubset N) (time : ℝ≥0) : Prop :=
  Definition55FlowUniversallySummable
    (definition510Equation517SubsetLocalFlowMap truncated active time)

/-- The honest linear fiber-sum operator of the subset-local extended flow. -/
def definition510Equation517SubsetLocalFlowLinearOperator
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (active : Definition51ParticleSubset N) (time : ℝ≥0)
    (summable :
      Definition510Equation517SubsetLocalFlowUniversallySummable
        truncated active time) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition55FlowLinearOperator
    (definition510Equation517SubsetLocalFlowMap truncated active time)
    summable

/-! ## A cap-locked finite subset-local equation-(5.6) expansion -/

/-- Conditional finite equation-(5.6) carrier data on one literal active
subset.

The truncation caps are definitionally `parameters.Lambda` and
`parameters.Gamma`.  `familyBlock` is indexed by the exact nested carrier of
unordered component families covering `active`.  This structure does not yet
give a typed physical specification of those blocks: the localized
Lemma-5.6, almost-everywhere representative, support-transfer, and physical
block obligations are subsumed by the supplied `equation56`.  Once that
identity is available, all subsequent transport is finite carrier algebra. -/
structure Definition510Equation517SubsetLocalEquation56Expansion
    {d N : ℕ} (ell : ℕ) {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0) (active : Definition51ParticleSubset N) where
  moleculeEnumeration :
    Definition510Equation517SubsetLocalMoleculeEnumeration
      N ell parameters active
  IsComponent :
    Definition510Equation517SubsetLocalComponentRealizationPredicate
      N ell parameters active
  familyEnumeration :
    Definition510Equation517SubsetLocalEquation56ExactEnumeration
      IsComponent moleculeEnumeration
  flowSummable :
    Definition510Equation517SubsetLocalFlowUniversallySummable
      truncated active time
  familyBlock :
    Definition510Equation517SubsetLocalEquation56FamilyIndex
        familyEnumeration.families →
      Definition57LinearOperator (Definition51FullConfiguration d N)
  equation56 :
    definition510Equation517SubsetLocalFlowLinearOperator
        truncated active time flowSummable =
      ∑ index : Definition510Equation517SubsetLocalEquation56FamilyIndex
          familyEnumeration.families,
        familyBlock index

namespace Definition510Equation517SubsetLocalEquation56Expansion

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {parameters : Definition57Parameters}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule}
  {time : ℝ≥0} {active : Definition51ParticleSubset N}

/-- The exact nested-family-to-molecule equivalence carried by an expansion. -/
def familyMoleculeEquiv
    (expansion : Definition510Equation517SubsetLocalEquation56Expansion
      ell truncated time active) :
    Definition510Equation517SubsetLocalEquation56FamilyIndex
        expansion.familyEnumeration.families ≃
      Definition510Equation517SubsetLocalOneLayerCMolecule
        N ell parameters active :=
  expansion.familyEnumeration.familyMoleculeEquiv

/-- Reindex one complement-fiber element back to its unique unordered local
component family, then use that family's equation-(5.6) block. -/
def complementDiscardedBlock
    (retained : LabeledMolecule) (ell_positive : 1 ≤ ell)
    (expansion : Definition510Equation517SubsetLocalEquation56Expansion
      ell truncated time
        (definition510Equation517ComplementParticleSubset N retained))
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  expansion.familyBlock
    (expansion.familyMoleculeEquiv.symm
      ((definition510Equation517SubsetLocalComplementCarrierEquiv
        parameters retained ell_positive).symm discarded))

/-- On a family produced by the exact local enumeration, the transported
discarded block is definitionally the original equation-(5.6) family block. -/
@[simp]
theorem complementDiscardedBlock_familyMoleculeEquiv
    (retained : LabeledMolecule) (ell_positive : 1 ≤ ell)
    (expansion : Definition510Equation517SubsetLocalEquation56Expansion
      ell truncated time
        (definition510Equation517ComplementParticleSubset N retained))
    (index : Definition510Equation517SubsetLocalEquation56FamilyIndex
      expansion.familyEnumeration.families) :
    expansion.complementDiscardedBlock retained ell_positive
        ((definition510Equation517SubsetLocalComplementCarrierEquiv
          parameters retained ell_positive)
          (expansion.familyMoleculeEquiv index)) =
      expansion.familyBlock index := by
  simp [complementDiscardedBlock]

/-- A subset-local finite expansion on the literal complement constructs
the exact complementary equation-(5.6) boundary required by equation (5.17).

The boundary enumeration is transported through

`Fin card -> active molecule -> discarded complement`.

Its equation has the required orientation: the physical complementary flow
operator equals the finite sum of discarded blocks. -/
def toComplementEquation56Boundary
    (retained : LabeledMolecule) (ell_positive : 1 ≤ ell)
    (expansion : Definition510Equation517SubsetLocalEquation56Expansion
      ell truncated time
        (definition510Equation517ComplementParticleSubset N retained)) :
    Definition510Equation517ComplementEquation56Boundary
      ell truncated time retained where
  enumeration :=
    definition510Equation517SubsetLocalComplementEnumeration
      parameters retained ell_positive expansion.moleculeEnumeration
  complementFlowSummable := expansion.flowSummable
  discardedBlock :=
    expansion.complementDiscardedBlock retained ell_positive
  equation56 := by
    change definition510Equation517SubsetLocalFlowLinearOperator
        truncated
          (definition510Equation517ComplementParticleSubset N retained)
          time expansion.flowSummable = _
    rw [expansion.equation56]
    calc
      (∑ index : Definition510Equation517SubsetLocalEquation56FamilyIndex
          expansion.familyEnumeration.families,
          expansion.familyBlock index) =
          ∑ slot : Fin expansion.moleculeEnumeration.card,
            expansion.familyBlock
              (expansion.familyEnumeration.ambientIndexEquiv.symm slot) := by
        exact (expansion.familyEnumeration.ambientIndexEquiv.symm.sum_comp
          expansion.familyBlock).symm
      _ = ∑ slot : Fin expansion.moleculeEnumeration.card,
          expansion.complementDiscardedBlock retained ell_positive
            ((expansion.moleculeEnumeration.equiv.trans
              (definition510Equation517SubsetLocalComplementCarrierEquiv
                parameters retained ell_positive)) slot) := by
        apply Finset.sum_congr rfl
        intro slot _
        simp [complementDiscardedBlock, familyMoleculeEquiv,
          Definition510Equation517SubsetLocalEquation56ExactEnumeration.familyMoleculeEquiv]

end Definition510Equation517SubsetLocalEquation56Expansion

end

end Boltzmann.HardSphere
