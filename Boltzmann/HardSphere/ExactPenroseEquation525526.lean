module

public import Boltzmann.HardSphere.RootedPenroseRetainedRepresentative

/-!
# Exact reindexing boundaries for equations (5.25) and (5.26)

The last line of equation (5.25) replaces a triple consisting of a bounded
base C-molecule, a selected Penrose forest, and an admissible creation order
by the single created molecule `M_F`.  The paper states that this
correspondence is unique.  The definitions below isolate that injectivity
claim precisely.  Creation schedules and certified traces occur only under
`Prop`, so choosing another certificate cannot create another summation
index.

Equation (5.26) then replaces the created molecule by its retained and
discarded parts.  Its printed inner index is a pair `(M, M')`, not a tagged
sum and not a pair carrying the forest or construction trace.  The retained
carrier is therefore the literal union of the exact `F_Lambda` and
`F_Lambda^err` predicates, represented by one subtype whose predicate is an
`Or`.  The discarded carrier records exactly the one-layer C-molecule,
cluster-bound, and complementary-label clauses used in the paper.

Neither bijection is asserted unconditionally.  Equation (5.25) needs the
paper's uniqueness statement, while equation (5.26) needs a global choice
of exact retained/discarded restrictions satisfying the displayed split.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## The literal source and target indices in equation (5.25) -/

/-- A source molecule in (5.25): its particle labels are `[1,N]`, it is a
one-layer C-molecule at `ell`, and all its exact components obey the printed
`Lambda` and `Gamma` bounds. -/
abbrev Definition510Equation525Base
    (N ell : ℕ) (parameters : Definition57Parameters) :=
  Definition55BoundedFullOneLayerCMolecule
    N ell parameters.Lambda parameters.Gamma

/-- Proposition-valued realizability of the molecule obtained by performing
the O-creations selected by `F`.  Both the chronological schedule and the
certified creation trace are hidden in `Prop`; they are certificates of one
created target, not additional equation-(5.25) indices. -/
def Definition510SelectionCreationRealized
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (target : LabeledMolecule) : Prop :=
  ∃ schedule : Definition510OverlapSchedule base F.1,
    Nonempty (Definition510CreationTrace base F.1 schedule target)

/-- The literal created target associated with a fixed base and selected
forest.  Only the target molecule is data; its schedule and trace remain
proposition-valued. -/
abbrev Definition510OrderedCreationTarget
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda) :=
  {target : LabeledMolecule //
    Definition510SelectionCreationRealized base s_le_N F target}

/-- The triple `(M, F, ≺)` on the penultimate line of (5.25), with the
order represented extensionally by the unique created target it realizes.
The actual order and trace are proof data inside that target's predicate. -/
abbrev Definition510Equation525SourceIndex
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  Σ base : Definition510Equation525Base N ell parameters,
    Σ F : Definition510SelectionForest base.1 s_le_N parameters.Lambda,
      Definition510OrderedCreationTarget base.1 s_le_N F

/-- A molecule belongs to the last-line `M_F` carrier of (5.25) exactly
when some bounded source molecule and selected forest admit a certified
creation trace with that literal target. -/
def Definition510Equation525CreatedPredicate
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) (target : LabeledMolecule) : Prop :=
  ∃ base : Definition510Equation525Base N ell parameters,
    ∃ F : Definition510SelectionForest base.1 s_le_N parameters.Lambda,
      Definition510SelectionCreationRealized base.1 s_le_N F target

/-- The literal created-molecule index in the last line of (5.25). -/
abbrev Definition510Equation525CreatedIndex
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  {target : LabeledMolecule //
    Definition510Equation525CreatedPredicate
      N ell s parameters s_le_N target}

/-- Forget the bounded base and selected forest, retaining the literal
created target.  Schedule and trace witnesses were already propositionally
truncated and therefore cannot survive this map as indices. -/
def definition510Equation525Forget
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525SourceIndex N ell s parameters s_le_N →
      Definition510Equation525CreatedIndex N ell s parameters s_le_N
  | ⟨base, F, target⟩ =>
      ⟨target.1, ⟨base, F, target.2⟩⟩

/-- Surjectivity is definitional: the created carrier was deliberately
defined using the exact image predicate of the forgetful map. -/
theorem definition510Equation525Forget_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Surjective
      (definition510Equation525Forget
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  rintro ⟨target, base, F, hrealized⟩
  exact ⟨⟨base, F, ⟨target, hrealized⟩⟩, rfl⟩

/-- The sole mathematical boundary in the last reindexing of (5.25): two
bounded-base/forest indices producing the same literal `M_F` are equal.
This is proposition-valued and adds no choice of schedules or traces. -/
structure Definition510Equation525BijectionBoundary
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop where
  injective : Function.Injective
    (definition510Equation525Forget
      (N := N) (ell := ell) (s := s)
      (parameters := parameters) (s_le_N := s_le_N))

namespace Definition510Equation525BijectionBoundary

/-- The exact equivalence asserted by the final reindexing in (5.25),
derived from the explicit injectivity boundary and the proved image
surjectivity theorem. -/
def equiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525SourceIndex N ell s parameters s_le_N ≃
      Definition510Equation525CreatedIndex N ell s parameters s_le_N :=
  Equiv.ofBijective
    (definition510Equation525Forget
      (N := N) (ell := ell) (s := s)
      (parameters := parameters) (s_le_N := s_le_N))
    ⟨boundary.injective,
      definition510Equation525Forget_surjective⟩

@[simp]
theorem equiv_apply
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (source : Definition510Equation525SourceIndex
      N ell s parameters s_le_N) :
    boundary.equiv source = definition510Equation525Forget source :=
  rfl

/-- The target stored in the source recovered from a created index is
literally that created molecule.  Thus the later split relation cannot
silently switch to an extensionally equivalent but different target. -/
theorem recoveredTarget_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (created : Definition510Equation525CreatedIndex
      N ell s parameters s_le_N) :
    (boundary.equiv.symm created).2.2.1 = created.1 := by
  have h := congrArg Subtype.val (boundary.equiv.apply_symm_apply created)
  rw [equiv_apply] at h
  exact h

end Definition510Equation525BijectionBoundary

/-! ## The exact printed pair carrier in equation (5.26) -/

/-- The union `F_Lambda ∪ F_Lambda^err` occurring in (5.26).  This is one
subtype with an `Or` predicate, so a molecule satisfying both predicates is
still one index rather than two copies in a tagged sum. -/
abbrev Definition510Equation526RetainedIndex
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {M : LabeledMolecule //
    Definition57ExactIsFRepresentative parameters ell s M ∨
      Definition57ExactIsFErrorRepresentative parameters ell s M}

/-- The literal pair `(M, M')` printed in (5.26).

The retained molecule lies in the exact untagged union and uses only labels
from `[1,N]`.  The discarded molecule is a one-layer C-molecule whose exact
clusters obey the same `(Lambda,Gamma)` bounds and whose particle labels are
exactly the complement of the retained labels in `[1,N]`.  In particular,
this carrier stores neither a selected forest nor a creation certificate. -/
structure Definition510Equation526PairIndex
    (N ell s : ℕ) (parameters : Definition57Parameters) where
  retained : Definition510Equation526RetainedIndex parameters ell s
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

/-! ## The exact split relation and equation-(5.26) boundary -/

/-- A created molecule and a printed pair are related exactly when the
equation-(5.25) equivalence recovers a source bounded C-molecule and selected
forest admitting a concrete certified trace and an exact whole-component
restriction whose rerooted retained part and discarded part are the two
printed molecules.

The recovered source, schedule, trace, and restriction are all existential
witnesses in `Prop`.  Consequently they certify the split without becoming
coordinates of the equation-(5.26) pair carrier. -/
def Definition510Equation526SplitRelation
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (full : Definition510Equation525CreatedIndex
      N ell s parameters s_le_N)
    (pair : Definition510Equation526PairIndex N ell s parameters) : Prop :=
  ∃ source : Definition510Equation525SourceIndex
      N ell s parameters s_le_N,
    equation525.equiv source = full ∧
      ∃ schedule : Definition510OverlapSchedule source.1.1 source.2.1.1,
        ∃ trace : Definition510CreationTrace
            source.1.1 source.2.1.1 schedule source.2.2.1,
          ∃ realization :
              Definition510RetainedDiscardedRestrictionRealization
                source.2.1 trace,
            pair.retained.1 = realization.retainedWithExternalRoots ∧
              pair.discarded = realization.discarded

/-- The global one-to-one correspondence used in (5.26), together with its
source-exact semantic specification.  The forward specification is enough:
the equivalence already provides uniqueness and the inverse map, while the
relation fixes the meaning of every forward image. -/
structure Definition510Equation526BijectionBoundary
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N)
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N) where
  equiv :
    Definition510Equation525CreatedIndex N ell s parameters s_le_N ≃
      Definition510Equation526PairIndex N ell s parameters
  split_spec : ∀ full,
    Definition510Equation526SplitRelation
      equation525 full (equiv full)

end

end Boltzmann.HardSphere
