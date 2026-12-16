module

public import Boltzmann.HardSphere.ExactPenroseEquation525526
public import Boltzmann.HardSphere.ExactPenrosePhysicalOneLayerCarriers
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Physical quotient carrier for equation (5.26)

Equation (5.26) is printed as a pair `(M, M')`.  The retained molecule lies
in the untagged union of the exact regular and error families, and the
discarded molecule is a bounded one-layer C-molecule on the complementary
physical labels.  The Section-5.1--5.2 dynamics has no initial-link factor,
so both components are restricted to the physical, zero-initial-link
carrier.

Raw finite identity names are presentation data rather than mathematical
coordinates.  This file therefore quotients printed pairs by independent
whole-molecule renamings which preserve every physical particle label.  The
quotient does not identify a pair merely because it arose from the same
created molecule, and it stores no forest, creation trace, cross-link, or
interface datum.

No equation-(5.26) bijection or retained/discarded splitting theorem is
asserted here.  Establishing such a theorem requires a separate physical
restriction construction and its uniqueness proof.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Printed physical representatives -/

/-- The untagged physical union `F_Lambda ∪ F_Lambda^err` occurring in
equation (5.26).  An element satisfying both predicates still gives only one
representative; this is a subtype with an `Or`, not a tagged sum. -/
abbrev Definition510Equation526PhysicalRetainedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {M : LabeledMolecule //
    Definition57PhysicalExactIsFRepresentative parameters ell s M ∨
      Definition57PhysicalExactIsFErrorRepresentative parameters ell s M}

namespace Definition510Equation526PhysicalRetainedRepresentative

/-- Forget the zero-initial-link certificate and recover the pre-existing
literal retained representative of equation (5.26). -/
def toLiteralRetainedIndex
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition510Equation526PhysicalRetainedRepresentative
      parameters ell s) :
    Definition510Equation526RetainedIndex parameters ell s :=
  ⟨M.1, by
    rcases M.2 with regular | error
    · exact Or.inl regular.1
    · exact Or.inr error.1⟩

@[simp]
theorem toLiteralRetainedIndex_val
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition510Equation526PhysicalRetainedRepresentative
      parameters ell s) :
    M.toLiteralRetainedIndex.1 = M.1 :=
  rfl

/-- Every retained representative in the physical union has no initial
links, independently of which untagged branch certifies membership. -/
@[simp]
theorem linkCount_eq_zero
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition510Equation526PhysicalRetainedRepresentative
      parameters ell s) :
    M.1.data.incidence.linkCount = 0 := by
  rcases M.2 with regular | error
  · exact regular.2
  · exact error.2

end Definition510Equation526PhysicalRetainedRepresentative

/-- A raw physical representative of the pair `(M, M')` printed in (5.26).

The retained part is the untagged physical regular/error union and uses only
labels in `[1,N]`.  The discarded part is a physical one-layer C-molecule,
all of whose exact clusters obey the printed `(Lambda,Gamma)` bounds, and
its label set is exactly the complement of the retained label set in
`[1,N]`.  There is deliberately no additional gluing or creation datum. -/
structure Definition510Equation526PhysicalPairRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters) where
  retained :
    Definition510Equation526PhysicalRetainedRepresentative parameters ell s
  retainedLabels_subset :
    retained.1.labels.labelSet ⊆ Finset.Icc 1 N
  discarded : LabeledMolecule
  discarded_singleLayer : Definition57IsSingleLayerAt ell discarded
  discarded_isCMolecule : discarded.data.IsCMolecule
  discarded_bounded :
    Definition57ExactEveryClusterWithinBounds parameters discarded
  discardedLabels_eq :
    discarded.labels.labelSet =
      Finset.Icc 1 N \ retained.1.labels.labelSet
  discarded_linkCount_eq_zero : discarded.data.incidence.linkCount = 0

namespace Definition510Equation526PhysicalPairRepresentative

/-- Forget the two zero-initial-link certificates and recover the old
literal raw pair carrier.  This map does not assert that the old carrier has
the correct quotient semantics; it only records the exact fieldwise
projection. -/
def toLiteralPairIndex
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition510Equation526PairIndex N ell s parameters where
  retained := pair.retained.toLiteralRetainedIndex
  retainedLabels_subset := pair.retainedLabels_subset
  discarded := pair.discarded
  discarded_singleLayer := pair.discarded_singleLayer
  discarded_isCMolecule := pair.discarded_isCMolecule
  discarded_bounded := pair.discarded_bounded
  discardedLabels_eq := pair.discardedLabels_eq

@[simp]
theorem toLiteralPairIndex_retained_val
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.toLiteralPairIndex.retained.1 = pair.retained.1 :=
  rfl

@[simp]
theorem toLiteralPairIndex_discarded
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.toLiteralPairIndex.discarded = pair.discarded :=
  rfl

/-- The retained component of a physical pair has no initial links. -/
@[simp]
theorem retained_linkCount_eq_zero
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.retained.1.data.incidence.linkCount = 0 :=
  pair.retained.linkCount_eq_zero

/-- The discarded component of a physical pair has no initial links. -/
@[simp]
theorem discarded_noInitialLinks
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.discarded.data.incidence.linkCount = 0 :=
  pair.discarded_linkCount_eq_zero

/-- The retained labels of a physical pair lie in the ambient one-based
particle-label set. -/
theorem retained_labels_subset
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.retained.1.labels.labelSet ⊆ Finset.Icc 1 N :=
  pair.retainedLabels_subset

/-- The discarded labels are exactly the complement printed in (5.26). -/
theorem discarded_labels_eq_complement
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    pair.discarded.labels.labelSet =
      Finset.Icc 1 N \ pair.retained.1.labels.labelSet :=
  pair.discardedLabels_eq

end Definition510Equation526PhysicalPairRepresentative

/-! ## Componentwise physical equivalence -/

/-- Two raw printed pairs are equivalent when their retained components and
their discarded components are independently isomorphic by exact molecule
renamings which preserve every physical particle label. -/
def Definition510Equation526PhysicalPairEquivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) : Prop :=
  PhysicalLabeledMoleculeEquivalent
      first.retained.1 second.retained.1 ∧
    PhysicalLabeledMoleculeEquivalent first.discarded second.discarded

/-- Componentwise physical equivalence is an equivalence relation on raw
equation-(5.26) pair representatives. -/
def definition510Equation526PhysicalPairSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Setoid (Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) where
  r := Definition510Equation526PhysicalPairEquivalent
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro pair
      exact ⟨⟨PhysicalLabeledMoleculeIso.refl pair.retained.1⟩,
        ⟨PhysicalLabeledMoleculeIso.refl pair.discarded⟩⟩
    · intro first second equivalent
      rcases equivalent with ⟨⟨retained⟩, ⟨discarded⟩⟩
      exact ⟨⟨retained.symm⟩, ⟨discarded.symm⟩⟩
    · intro first second third firstSecond secondThird
      rcases firstSecond with
        ⟨⟨firstRetained⟩, ⟨firstDiscarded⟩⟩
      rcases secondThird with
        ⟨⟨secondRetained⟩, ⟨secondDiscarded⟩⟩
      exact ⟨⟨firstRetained.trans secondRetained⟩,
        ⟨firstDiscarded.trans secondDiscarded⟩⟩

/-- The faithful physical equation-(5.26) carrier: componentwise physical
isomorphism classes of the raw printed pair representatives. -/
abbrev Definition510Equation526PhysicalPairClass
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  Quotient (definition510Equation526PhysicalPairSetoid N ell s parameters)

/-- An index alias emphasizing that the quotient class, rather than a raw
choice of finite identity names, is the corrected summation index. -/
abbrev Definition510Equation526PhysicalPairIndex
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  Definition510Equation526PhysicalPairClass N ell s parameters

/-- Send a raw physical pair representative to its canonical quotient
class. -/
def definition510Equation526PhysicalPairClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition510Equation526PhysicalPairClass N ell s parameters :=
  Quotient.mk _ pair

/-- Equality of canonical physical pair classes is exactly componentwise
physical-label-preserving molecule equivalence. -/
theorem definition510Equation526PhysicalPairClass_eq_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    definition510Equation526PhysicalPairClass first =
        definition510Equation526PhysicalPairClass second ↔
      Definition510Equation526PhysicalPairEquivalent first second := by
  exact Quotient.eq_iff_equiv

/-- Componentwise physical equivalence preserves the retained physical
label set, with the second representative placed on the left. -/
theorem Definition510Equation526PhysicalPairEquivalent.retainedLabelSet_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters}
    (equivalent :
      Definition510Equation526PhysicalPairEquivalent first second) :
    second.retained.1.labels.labelSet =
      first.retained.1.labels.labelSet := by
  rcases equivalent.1 with ⟨iso⟩
  exact iso.labelSet_eq

/-- Componentwise physical equivalence preserves the discarded physical
label set, with the second representative placed on the left. -/
theorem Definition510Equation526PhysicalPairEquivalent.discardedLabelSet_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters}
    (equivalent :
      Definition510Equation526PhysicalPairEquivalent first second) :
    second.discarded.labels.labelSet = first.discarded.labels.labelSet := by
  rcases equivalent.2 with ⟨iso⟩
  exact iso.labelSet_eq

/-- Forgetting preservation of non-root labels sends the retained component
of physical pair equivalence to Definition-3.3 equivalence. -/
theorem Definition510Equation526PhysicalPairEquivalent.retainedEquivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters}
    (equivalent :
      Definition510Equation526PhysicalPairEquivalent first second) :
    LabeledMoleculeEquivalent first.retained.1 second.retained.1 :=
  physicalLabeledMoleculeEquivalent_implies_labeledMoleculeEquivalent
    equivalent.1

/-- Forgetting preservation of non-root labels sends the discarded
component of physical pair equivalence to Definition-3.3 equivalence. -/
theorem Definition510Equation526PhysicalPairEquivalent.discardedEquivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters}
    (equivalent :
      Definition510Equation526PhysicalPairEquivalent first second) :
    LabeledMoleculeEquivalent first.discarded second.discarded :=
  physicalLabeledMoleculeEquivalent_implies_labeledMoleculeEquivalent
    equivalent.2

end

end Boltzmann.HardSphere
