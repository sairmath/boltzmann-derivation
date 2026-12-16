module

public import Boltzmann.HardSphere.ExactPenroseEquation517SubsetLocalEquation56

/-!
# Subset-local Lemma 5.6 for equation (5.17)

The complementary use of equation (5.6) in equation (5.17) requires a
version of Lemma 5.6 on the literal active particle subset
`active : Definition51ParticleSubset N`.  This file keeps the original
ambient configuration `Definition51FullConfiguration d N` throughout.  The
active truncated point map is
`definition510Equation517SubsetLocalFlowMap`, hence particles outside
`active` remain frozen; no carrier is relabeled to `Fin active.card`.

An explicit one-based component indexing is attached to the unordered local
family from `ExactPenroseEquation517SubsetLocalEquation56`.  The indexed
component particle sets are proved pairwise disjoint and to cover exactly
`active`.  The two conditions defining Lemma 5.6's set `S`, a family of
generic certified molecule-prescribed flows, and all point maps in the
factorization are therefore typed on the literal physical labels.  A later
physical layer must instantiate these predicates from actual
`CMoleculePrescriptionContext`s using
`definition317MoleculePrescriptionPredicate`; this file does not identify an
arbitrary predicate with paper Definition 3.17.

The source separates two logically different assertions:

* topological reduction is equivalent to the component conditions only
  almost everywhere;
* once `z0` belongs to the displayed initial set, the flow factorization is
  pointwise for every `time in [0,tau]`.

The first/next-collision continuation argument and the componentwise
partial-to-molecule identification are explicit fields of the final source
claim.  This file proves the pointwise factorization from those fields; it
does not construct their physical inhabitants and does not yet prove the
subset-local density partition or operator equation (5.6).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped NNReal

noncomputable section

/-! ## An exact one-based indexing of an unordered local family -/

/-- A noncanonical one-based indexing of every member of one unordered
subset-local component family.

`memberEquiv` is the only ordering choice.  Its codomain is the subtype of
the existing unordered finset, so it cannot add, omit, or duplicate a
component and it does not create a second summation carrier. -/
structure Definition510Equation517SubsetLocalIndexedComponentFamily
    {N ell k : ℕ} {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    (IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active) where
  unordered : Definition510Equation517SubsetLocalUnorderedComponentFamily
    N ell parameters active k IsComponent
  memberEquiv : Definition55ComponentLabel k ≃
    {M // M ∈ unordered.members}

/-- An indexed presentation tied to one fixed unordered family.

When `unordered` is selected as `familyAt index` by an exact equation-(5.6)
enumeration, `unordered_eq` is the required carrier bridge: subsequent
dynamics cannot silently use an indexed presentation of a different ambient
molecule or component finset. -/
structure Definition510Equation517SubsetLocalIndexedComponentFamilyOver
    {N ell k : ℕ} {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (unordered : Definition510Equation517SubsetLocalUnorderedComponentFamily
      N ell parameters active k IsComponent) where
  indexed : Definition510Equation517SubsetLocalIndexedComponentFamily
    (k := k) IsComponent
  unordered_eq : indexed.unordered = unordered

/-- The exact indexing boundary for a family selected by one local
equation-(5.6) enumeration slot.  The target unordered family is literally
`familyAt index`; an inhabitant must prove that its indexed presentation has
that same carrier. -/
abbrev Definition510Equation517SubsetLocalIndexedComponentFamilyAt
    {N ell : ℕ} {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {molecules : Definition510Equation517SubsetLocalMoleculeEnumeration
      N ell parameters active}
    (enumeration :
      Definition510Equation517SubsetLocalEquation56ExactEnumeration
        IsComponent molecules)
    (index : Definition510Equation517SubsetLocalEquation56FamilyIndex
      enumeration.families) :=
  Definition510Equation517SubsetLocalIndexedComponentFamilyOver
    (enumeration.familyAt index)

namespace Definition510Equation517SubsetLocalIndexedComponentFamily

variable {N ell k : ℕ} {parameters : Definition57Parameters}
  {active : Definition51ParticleSubset N}
  {IsComponent :
    Definition510Equation517SubsetLocalComponentRealizationPredicate
      N ell parameters active}

/-- The component molecule at one literal one-based index. -/
def component
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Definition55ComponentLabel k) :
    Definition53OneLayerCMolecule N ell :=
  (family.memberEquiv index).1

@[simp]
theorem component_mem
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Definition55ComponentLabel k) :
    family.component index ∈ family.unordered.members :=
  (family.memberEquiv index).2

/-- The exact complete-molecule component selected by each one-based
index. -/
def componentEquiv
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent) :
    Definition55ComponentLabel k ≃
      family.unordered.ambient.molecule.data.incidence.MoleculeComponent :=
  family.memberEquiv.trans family.unordered.componentEquiv

/-- Every indexed molecule realizes the exact complete component selected
by `componentEquiv`. -/
theorem realizesComponent
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Definition55ComponentLabel k) :
    IsComponent family.unordered.ambient (family.componentEquiv index)
      (family.component index) :=
  family.unordered.realizesComponent (family.memberEquiv index)

/-- Every indexed component is connected. -/
theorem component_connected
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Definition55ComponentLabel k) :
    Definition55MoleculeConnected (family.component index) :=
  family.unordered.member_connected (family.memberEquiv index)

/-- Every indexed component has a nonempty physical particle set. -/
theorem particleSet_nonempty
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Definition55ComponentLabel k) :
    (family.component index).particleSet.Nonempty :=
  family.unordered.particleSet_nonempty (family.memberEquiv index)

/-- Distinct one-based indices have disjoint physical particle sets. -/
theorem particleSets_disjoint
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (first second : Definition55ComponentLabel k)
    (hne : first ≠ second) :
    Disjoint (family.component first).particleSet
      (family.component second).particleSet := by
  apply family.unordered.particleSets_disjoint
  intro heq
  exact hne (family.memberEquiv.injective heq)

/-- Every indexed component obeys the cap-locked Lemma-5.5 bounds. -/
theorem component_bounded
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Definition55ComponentLabel k) :
    (family.component index).data.incidence.particleLineNumber ≤
        parameters.Lambda ∧
      definition55MoleculeRecollisionNumber (family.component index) ≤
        (parameters.Gamma : ℤ) :=
  family.unordered.member_bounded (family.memberEquiv index)

/-- The component count is bounded by the literal active particle count. -/
theorem componentCount_le_activeParticleCount
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent) :
    k ≤ active.card :=
  family.unordered.componentCount_le_activeParticleCount

/-- The component at a zero-based implementation index.  This is only the
fixed equivalence between the paper's one-based labels and `Fin k`. -/
def componentAtFin
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Fin k) : Definition53OneLayerCMolecule N ell :=
  family.component ((definition46ParticleLabelEquivFin k).symm index)

/-- The disjoint Definition-5.3 pair at two distinct one-based indices. -/
def pair
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (first second : Definition55ComponentLabel k)
    (hne : first ≠ second) : Definition53DisjointMoleculePair N ell where
  first := family.component first
  second := family.component second
  particleSets_disjoint := family.particleSets_disjoint first second hne

/-- The zero-based disjoint subset family required by Definition 5.1(3). -/
def particleSubsets
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent) :
    Definition51DisjointParticleSubsets N k where
  subset index := (family.componentAtFin index).particleSet
  pairwise_disjoint := by
    intro first second hne
    apply family.particleSets_disjoint
    intro heq
    apply hne
    exact (definition46ParticleLabelEquivFin k).symm.injective heq

@[simp]
theorem particleSubsets_subset
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Fin k) :
    family.particleSubsets.subset index =
      (family.componentAtFin index).particleSet :=
  rfl

/-- The indexed component particle subsets cover exactly `active`, not the
ambient `Finset.univ`. -/
theorem particleSubsets_cover
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent) :
    Finset.univ.biUnion family.particleSubsets.subset = active := by
  classical
  ext label
  constructor
  · intro hindexed
    rw [Finset.mem_biUnion] at hindexed
    obtain ⟨index, _hindexUniv, hindex⟩ := hindexed
    let member := family.memberEquiv
      ((definition46ParticleLabelEquivFin k).symm index)
    have hmembers : label ∈
        family.unordered.members.biUnion (fun M ↦ M.particleSet) := by
      rw [Finset.mem_biUnion]
      exact ⟨member.1, member.2, hindex⟩
    rw [family.unordered.particleSets_cover] at hmembers
    exact hmembers
  · intro hactive
    have hmembers : label ∈
        family.unordered.members.biUnion (fun M ↦ M.particleSet) := by
      rw [family.unordered.particleSets_cover]
      exact hactive
    rw [Finset.mem_biUnion] at hmembers
    obtain ⟨M, hMmem, hlabel⟩ := hmembers
    let member : {M // M ∈ family.unordered.members} := ⟨M, hMmem⟩
    let paperIndex : Definition55ComponentLabel k :=
      family.memberEquiv.symm member
    let index : Fin k := definition46ParticleLabelEquivFin k paperIndex
    rw [Finset.mem_biUnion]
    refine ⟨index, Finset.mem_univ index, ?_⟩
    have hback :
        (definition46ParticleLabelEquivFin k).symm index = paperIndex :=
      (definition46ParticleLabelEquivFin k).symm_apply_apply paperIndex
    have hmember : family.memberEquiv paperIndex = member :=
      family.memberEquiv.apply_symm_apply member
    simpa only [particleSubsets_subset, componentAtFin, component,
      hback, hmember] using hlabel

/-- Every component particle set is a literal subset of `active`. -/
theorem particleSubsets_subset_active
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (index : Fin k) :
    family.particleSubsets.subset index ⊆ active := by
  intro label hlabel
  have hUnion : label ∈
      Finset.univ.biUnion family.particleSubsets.subset := by
    rw [Finset.mem_biUnion]
    exact ⟨index, Finset.mem_univ index, hlabel⟩
  rw [family.particleSubsets_cover] at hUnion
  exact hUnion

end Definition510Equation517SubsetLocalIndexedComponentFamily

/-! ## The local conditions and almost-everywhere reduction claim -/

/-- The two conditions defining Lemma 5.6's local set `S`, in source order.
The strict one-based order supplies the proof that a component pair is
distinct. -/
def Definition510Equation517SubsetLocalLemma56Conditions
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  (∀ index : Definition55ComponentLabel k,
      Definition53TruncatedMoleculeEvent truncated
        (family.component index) z0) ∧
    (∀ first second : Definition55ComponentLabel k,
      ∀ horder : first.1 < second.1,
        Definition53NoCrossCollision truncated
          (family.pair first second (by
            intro heq
            have hval := congrArg Subtype.val heq
            exact (ne_of_lt horder) hval)) z0)

/-- Lemma 5.6's local set `S` of full ambient initial configurations. -/
def definition510Equation517SubsetLocalLemma56InitialSet
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent) :
    Set (Definition51FullConfiguration d N) :=
  {z0 | Definition510Equation517SubsetLocalLemma56Conditions
    truncated family z0}

/-- The active molecule's Definition-5.3 truncated reduction event. -/
def Definition510Equation517SubsetLocalLemma56MoleculeEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    (ambient : Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters active)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Definition53TruncatedMoleculeEvent truncated
    ambient.toOneLayerCMolecule z0

/-- The subset-local “up to Lebesgue zero sets” equivalence in Lemma 5.6.
The almost-everywhere quantifier remains outside the complete iff; no
pointwise equivalence is asserted. -/
def Definition510Equation517SubsetLocalLemma56AEEquivalenceClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent) : Prop :=
  ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
    Definition510Equation517SubsetLocalLemma56MoleculeEvent
        truncated family.unordered.ambient z0 ↔
      Definition510Equation517SubsetLocalLemma56Conditions
        truncated family z0

/-! ## Concrete local component products -/

/-- The active truncated flow freezes every ambient coordinate outside
`active`.  This is the literal Definition-5.1 extension property. -/
@[simp]
theorem definition510Equation517SubsetLocalFlowMap_apply_not_mem
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (active : Definition51ParticleSubset N) (time : ℝ≥0)
    (z0 : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (hlabel : label ∉ active) :
    definition510Equation517SubsetLocalFlowMap
        truncated active time z0 label = z0 label :=
  definition51ExtendedPartialFlowMap_apply_not_mem
    truncated.partialDynamics active time z0 label hlabel

/-- The product of the truncated partial flows on the exact component
particle sets, embedded in the original full configuration. -/
def definition510Equation517SubsetLocalComponentPartialProductFlowMap
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (time : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  definition51AmbientComposedPartialFlowMap truncated.partialDynamics
    family.particleSubsets time

/-- The component-partial product freezes every coordinate outside the
literal active subset. -/
@[simp]
theorem definition510Equation517SubsetLocalComponentPartialProductFlowMap_apply_not_mem
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (time : ℝ≥0) (z0 : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (hlabel : label ∉ active) :
    definition510Equation517SubsetLocalComponentPartialProductFlowMap
        truncated family time z0 label = z0 label := by
  apply definition51AmbientComposedPartialFlowMap_apply_not_mem
  intro index hcomponent
  exact hlabel (family.particleSubsets_subset_active index hcomponent)

/-! ## Componentwise generic certified molecule-prescribed dynamics -/

/-- A generic molecule-prescription predicate for each local component.

This becomes the paper's Definition 3.17 predicate only after a later layer
supplies exact `CMoleculePrescriptionContext`s and identifies every entry
with `definition317MoleculePrescriptionPredicate`. -/
abbrev Definition510Equation517SubsetLocalComponentPrescriptionPredicates
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent) :=
  (index : Definition55ComponentLabel k) →
    MoleculePrescriptionPredicate d (family.component index).data epsilon

/-- Certified molecule-prescribed dynamics relative to every supplied
generic component predicate.  No physical Definition-3.17 identification is
asserted by this structure. -/
structure Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    (IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family) where
  componentFlow : (index : Definition55ComponentLabel k) →
    CertifiedMoleculePrescribedDynamics d
      (family.component index).data epsilon (IsPrescribed index)

/-- The prescribed flow of one zero-based local component, conjugated to
its literal physical particle subset. -/
def definition510Equation517SubsetLocalMoleculePrescribedComponentFlowAtFin
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed)
    (index : Fin k) (time : ℝ≥0) :
    Definition51PartialConfiguration d
        (family.componentAtFin index).particleSet →
      Definition51PartialConfiguration d
        (family.componentAtFin index).particleSet :=
  definition56MoleculePrescribedSubsetFlowMap
    (family.componentAtFin index)
    (prescribed.componentFlow
      ((definition46ParticleLabelEquivFin k).symm index)) time

/-- The concrete ambient product of the supplied certified component flows.
Once a later context layer supplies physical Definition-3.17 predicates,
this is the paper's `prod_j H_{M_j}(t)`.  Coordinates outside the union of
the component particle sets are frozen. -/
def definition510Equation517SubsetLocalMoleculeProductFlowMap
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed)
    (time : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  fun z0 label => by
    classical
    by_cases hactive :
        ∃ index : Fin k, label ∈ family.particleSubsets.subset index
    · let index : Fin k := Classical.choose hactive
      have hlabel : label ∈ family.particleSubsets.subset index :=
        Classical.choose_spec hactive
      exact
        definition510Equation517SubsetLocalMoleculePrescribedComponentFlowAtFin
          prescribed index time
          (definition51RestrictConfiguration
            (family.particleSubsets.subset index) z0) ⟨label, hlabel⟩
    · exact z0 label

/-- The molecule-product flow also freezes every coordinate outside
`active`. -/
@[simp]
theorem definition510Equation517SubsetLocalMoleculeProductFlowMap_apply_not_mem
    {d N ell k : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed)
    (time : ℝ≥0) (z0 : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (hlabel : label ∉ active) :
    definition510Equation517SubsetLocalMoleculeProductFlowMap
        prescribed time z0 label = z0 label := by
  rw [definition510Equation517SubsetLocalMoleculeProductFlowMap]
  split
  next hcomponent =>
    obtain ⟨index, hindex⟩ := hcomponent
    exact False.elim
      (hlabel (family.particleSubsets_subset_active index hindex))
  next _ => rfl

/-! ## The two explicit pointwise flow dependencies -/

/-- The componentwise last equality in (5.8), relative to the supplied
generic prescription family: on the exact component event, the truncated
partial flow equals its certified molecule-prescribed flow.

A physical use must additionally instantiate the predicate from the exact
Definition-3.17 context. -/
def Definition510Equation517SubsetLocalPartialToMoleculeFlowBridge
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed) : Prop :=
  ∀ (index : Fin k) (z0 : Definition51FullConfiguration d N),
    Definition53TruncatedMoleculeEvent truncated
        (family.componentAtFin index) z0 →
      ∀ time : ℝ≥0, time ∈ Set.Icc 0 tau →
        definition51PartialFlowMap truncated.partialDynamics
            (family.componentAtFin index).particleSet time
            (definition51RestrictConfiguration
              (family.componentAtFin index).particleSet z0) =
          definition510Equation517SubsetLocalMoleculePrescribedComponentFlowAtFin
            prescribed index time
            (definition51RestrictConfiguration
              (family.componentAtFin index).particleSet z0)

/-- The first three proof parts of the subset-local Lemma 5.6: on the local
set `S`, the extended active-subset truncated flow equals the product of the
component partial flows.  The continuation and uniqueness argument is a
physical source obligation, not an axiom or a consequence of disjointness. -/
def Definition510Equation517SubsetLocalFlowToComponentPartialClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent) : Prop :=
  ∀ z0 : Definition51FullConfiguration d N,
    z0 ∈ definition510Equation517SubsetLocalLemma56InitialSet
        truncated family →
      ∀ time : ℝ≥0, time ∈ Set.Icc 0 tau →
        definition510Equation517SubsetLocalFlowMap
            truncated active time z0 =
          definition510Equation517SubsetLocalComponentPartialProductFlowMap
            truncated family time z0

/-- The componentwise bridge identifies the concrete product of partial
flows with the concrete product of molecule-prescribed flows on `S`. -/
theorem definition510Equation517SubsetLocal_componentPartialProduct_eq_moleculeProduct
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed}
    (bridge : Definition510Equation517SubsetLocalPartialToMoleculeFlowBridge
      truncated family prescribed)
    (z0 : Definition51FullConfiguration d N)
    (hz0 : z0 ∈ definition510Equation517SubsetLocalLemma56InitialSet
      truncated family)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau) :
    definition510Equation517SubsetLocalComponentPartialProductFlowMap
        truncated family time z0 =
      definition510Equation517SubsetLocalMoleculeProductFlowMap
        prescribed time z0 := by
  funext label
  classical
  rw [definition510Equation517SubsetLocalComponentPartialProductFlowMap,
    definition51AmbientComposedPartialFlowMap,
    definition510Equation517SubsetLocalMoleculeProductFlowMap]
  split
  next hactive =>
    let index : Fin k := Classical.choose hactive
    have hlabel : label ∈ family.particleSubsets.subset index :=
      Classical.choose_spec hactive
    have hevent : Definition53TruncatedMoleculeEvent truncated
        (family.componentAtFin index) z0 := by
      exact hz0.1 ((definition46ParticleLabelEquivFin k).symm index)
    have hagree := bridge index z0 hevent time htime
    exact congrFun hagree ⟨label, hlabel⟩
  next _ => rfl

/-- The source-facing pointwise flow-map content of subset-local equation
(5.7). -/
def Definition510Equation517SubsetLocalLemma56FlowFactorizationClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed) : Prop :=
  ∀ z0 : Definition51FullConfiguration d N,
    z0 ∈ definition510Equation517SubsetLocalLemma56InitialSet
        truncated family →
      ∀ time : ℝ≥0, time ∈ Set.Icc 0 tau →
        definition510Equation517SubsetLocalFlowMap
            truncated active time z0 =
          definition510Equation517SubsetLocalMoleculeProductFlowMap
            prescribed time z0

/-- The exact typed dependencies comprising the subset-local Lemma 5.6,
relative to the supplied generic prescription family.  Physical existence of
the flow claims remains explicit in the fields; physical Definition-3.17
identification is a separate later obligation. -/
structure Definition510Equation517SubsetLocalLemma56SourceClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    (family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent)
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed) : Prop where
  ae_reduction_iff_conditions :
    Definition510Equation517SubsetLocalLemma56AEEquivalenceClaim
      truncated family
  flow_to_component_partial :
    Definition510Equation517SubsetLocalFlowToComponentPartialClaim
      truncated family
  partial_to_molecule :
    Definition510Equation517SubsetLocalPartialToMoleculeFlowBridge
      truncated family prescribed

namespace Definition510Equation517SubsetLocalLemma56SourceClaim

/-- The pointwise subset-local flow factorization follows from the two named
pointwise flow dependencies.  The almost-everywhere field is not used to
upgrade the assertion. -/
theorem flow_factorization
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {active : Definition51ParticleSubset N}
    {IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters active}
    {family : Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := k) IsComponent}
    {IsPrescribed :
      Definition510Equation517SubsetLocalComponentPrescriptionPredicates
        (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition510Equation517SubsetLocalMoleculePrescribedDynamicsFamily
        family IsPrescribed}
    (claim : Definition510Equation517SubsetLocalLemma56SourceClaim
      truncated family prescribed) :
    Definition510Equation517SubsetLocalLemma56FlowFactorizationClaim
      truncated family prescribed := by
  intro z0 hz0 time htime
  exact (claim.flow_to_component_partial z0 hz0 time htime).trans
    (definition510Equation517SubsetLocal_componentPartialProduct_eq_moleculeProduct
      claim.partial_to_molecule z0 hz0 time htime)

end Definition510Equation517SubsetLocalLemma56SourceClaim

end

end Boltzmann.HardSphere
