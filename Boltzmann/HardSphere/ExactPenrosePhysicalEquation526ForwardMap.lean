module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Naturality
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalCoverage

/-!
# Unconditional physical forward map for equation (5.26)

Canonical created-projection coverage supplies at least one explicit split
boundary above every physical created class.  Physical split naturality shows
that all split boundaries above the same created class have the same printed-
pair quotient class.  Together these results define an unconditional forward
map from created classes to printed-pair classes, subject only to the exact
classification premise `2 <= Lambda`.

The selected split below is noncomputable and is not claimed to be canonical
as raw data.  Its pair projection is canonical at quotient level because the
forward map is proved to agree with every explicit split boundary.  The split
relation is exactly the graph of this map, so every created class has one and
only one related printed-pair class.

This file proves total functional forward semantics only.  Surjectivity is
equivalent to the still-unproved pair-projection coverage condition, and
injectivity is equivalent to the still-unproved pair-faithfulness condition.
Neither condition, and hence no bijection, is asserted here.

The domain here is the established broad equation-(5.25) created carrier,
which does not impose the root-label convention fixed after equation (5.18).
`ExactPenrosePhysicalEquation526PaperRootFaithfulness` restricts this map to
the exact `[s]` subcarrier and isolates its remaining recombination boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N}

/-! ## Selected total split and the quotient forward map -/

/-- A noncomputably selected explicit split boundary above one physical
created class.  Its existence is the canonical created-coverage theorem. -/
def definition510Equation526PhysicalSelectedSplit
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N :=
  Classical.choose
    (definition510Equation526PhysicalSplitCreatedProjection_surjective_of_canonical
      (N := N) (ell := ell) (s := s) (parameters := parameters)
      (s_le_N := s_le_N) two_le_Lambda createdClass)

/-- The selected split lies above the created class used to select it. -/
@[simp]
theorem definition510Equation526PhysicalSelectedSplit_createdProjection
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    definition510Equation526PhysicalSplitCreatedProjection
        (definition510Equation526PhysicalSelectedSplit
          two_le_Lambda createdClass) =
      createdClass :=
  Classical.choose_spec
    (definition510Equation526PhysicalSplitCreatedProjection_surjective_of_canonical
      (N := N) (ell := ell) (s := s) (parameters := parameters)
      (s_le_N := s_le_N) two_le_Lambda createdClass)

/-- The physical equation-(5.26) forward map: project any selected split
above the input created class to its printed-pair quotient class. -/
def definition510Equation526PhysicalForwardMap
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N →
      Definition510Equation526PhysicalPairClass N ell s parameters :=
  fun createdClass =>
    definition510Equation526PhysicalSplitPairProjection
      (definition510Equation526PhysicalSelectedSplit
        two_le_Lambda createdClass)

/-- The forward map agrees with the pair projection of every explicit split
boundary.  This is the quotient-level choice-independence theorem that makes
the selected raw split invisible. -/
theorem definition510Equation526PhysicalForwardMap_createdProjection
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    definition510Equation526PhysicalForwardMap two_le_Lambda
        (definition510Equation526PhysicalSplitCreatedProjection split) =
      definition510Equation526PhysicalSplitPairProjection split := by
  unfold definition510Equation526PhysicalForwardMap
  apply definition510Equation526PhysicalSplit_choice_independent
    (definition510Equation526PhysicalSelectedSplit two_le_Lambda
      (definition510Equation526PhysicalSplitCreatedProjection split))
    split
  exact definition510Equation526PhysicalSelectedSplit_createdProjection
    two_le_Lambda
    (definition510Equation526PhysicalSplitCreatedProjection split)

/-! ## Exact graph and unique-output laws -/

/-- The physical split relation is exactly the graph of the unconditional
forward map. -/
theorem definition510Equation526PhysicalSplitRelation_iff_forwardMap_eq
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    Definition510Equation526PhysicalSplitRelation createdClass pairClass ↔
      definition510Equation526PhysicalForwardMap
        two_le_Lambda createdClass = pairClass := by
  constructor
  · rintro ⟨split, hcreated, hpair⟩
    calc
      definition510Equation526PhysicalForwardMap
          two_le_Lambda createdClass =
          definition510Equation526PhysicalForwardMap two_le_Lambda
            (definition510Equation526PhysicalSplitCreatedProjection split) :=
        congrArg (definition510Equation526PhysicalForwardMap two_le_Lambda)
          hcreated.symm
      _ = definition510Equation526PhysicalSplitPairProjection split :=
        definition510Equation526PhysicalForwardMap_createdProjection
          two_le_Lambda split
      _ = pairClass := hpair
  · intro hforward
    refine
      ⟨definition510Equation526PhysicalSelectedSplit
          two_le_Lambda createdClass,
        definition510Equation526PhysicalSelectedSplit_createdProjection
          two_le_Lambda createdClass, ?_⟩
    exact hforward

/-- Every physical created class has exactly one printed-pair class related
to it by an explicit split boundary. -/
theorem definition510Equation526PhysicalSplitRelation_existsUnique
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    ∃! pairClass : Definition510Equation526PhysicalPairClass
        N ell s parameters,
      Definition510Equation526PhysicalSplitRelation
        createdClass pairClass := by
  refine
    ⟨definition510Equation526PhysicalForwardMap two_le_Lambda createdClass,
      (definition510Equation526PhysicalSplitRelation_iff_forwardMap_eq
        two_le_Lambda createdClass _).mpr rfl, ?_⟩
  intro pairClass hrelated
  exact
    (definition510Equation526PhysicalSplitRelation_iff_forwardMap_eq
      two_le_Lambda createdClass pairClass).mp hrelated |>.symm

/-! ## Exact remaining surjectivity and injectivity criteria -/

/-- Forward-map surjectivity is exactly coverage of the printed-pair
projection by explicit split boundaries.  This theorem does not prove either
side. -/
theorem definition510Equation526PhysicalForwardMap_surjective_iff_pairProjection_surjective
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Surjective
        (definition510Equation526PhysicalForwardMap
          (N := N) (ell := ell) (s := s) (parameters := parameters)
          (s_le_N := s_le_N) two_le_Lambda) ↔
      Function.Surjective
        (definition510Equation526PhysicalSplitPairProjection
          (N := N) (ell := ell) (s := s) (parameters := parameters)
          (s_le_N := s_le_N)) := by
  constructor
  · intro hforward pairClass
    rcases hforward pairClass with ⟨createdClass, hcreated⟩
    refine
      ⟨definition510Equation526PhysicalSelectedSplit
          two_le_Lambda createdClass, ?_⟩
    exact hcreated
  · intro hpair pairClass
    rcases hpair pairClass with ⟨split, hsplit⟩
    refine
      ⟨definition510Equation526PhysicalSplitCreatedProjection split, ?_⟩
    exact
      (definition510Equation526PhysicalForwardMap_createdProjection
        two_le_Lambda split).trans hsplit

/-- Forward-map injectivity is exactly the quotient pair-faithfulness
implication for explicit split boundaries.  This theorem does not prove
either side. -/
theorem definition510Equation526PhysicalForwardMap_injective_iff_pair_faithful
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Injective
        (definition510Equation526PhysicalForwardMap
          (N := N) (ell := ell) (s := s) (parameters := parameters)
          (s_le_N := s_le_N) two_le_Lambda) ↔
      ∀ first second : Definition510Equation525526PhysicalSplitBoundary
          N ell s parameters s_le_N,
        definition510Equation526PhysicalSplitPairProjection first =
            definition510Equation526PhysicalSplitPairProjection second →
          definition510Equation526PhysicalSplitCreatedProjection first =
            definition510Equation526PhysicalSplitCreatedProjection second := by
  constructor
  · intro hinjective first second hpair
    apply hinjective
    calc
      definition510Equation526PhysicalForwardMap two_le_Lambda
          (definition510Equation526PhysicalSplitCreatedProjection first) =
          definition510Equation526PhysicalSplitPairProjection first :=
        definition510Equation526PhysicalForwardMap_createdProjection
          two_le_Lambda first
      _ = definition510Equation526PhysicalSplitPairProjection second := hpair
      _ = definition510Equation526PhysicalForwardMap two_le_Lambda
          (definition510Equation526PhysicalSplitCreatedProjection second) :=
        (definition510Equation526PhysicalForwardMap_createdProjection
          two_le_Lambda second).symm
  · intro hfaithful firstCreated secondCreated hforward
    let firstSplit := definition510Equation526PhysicalSelectedSplit
      two_le_Lambda firstCreated
    let secondSplit := definition510Equation526PhysicalSelectedSplit
      two_le_Lambda secondCreated
    calc
      firstCreated =
          definition510Equation526PhysicalSplitCreatedProjection firstSplit :=
        (definition510Equation526PhysicalSelectedSplit_createdProjection
          two_le_Lambda firstCreated).symm
      _ = definition510Equation526PhysicalSplitCreatedProjection secondSplit := by
        apply hfaithful firstSplit secondSplit
        exact hforward
      _ = secondCreated :=
        definition510Equation526PhysicalSelectedSplit_createdProjection
          two_le_Lambda secondCreated

/-! ## Exact realized-range carrier -/

/-- Under the still-explicit injectivity premise, created classes are
canonically equivalent to the subtype of printed pair classes which actually
occur in the range of the total forward map.  This does not require or imply
coverage of the full broad pair carrier. -/
def definition510Equation526PhysicalForwardRangeEquiv
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda)) :
    Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N ≃
      Set.range
        (definition510Equation526PhysicalForwardMap
          (N := N) (ell := ell) (s := s) (parameters := parameters)
          (s_le_N := s_le_N) two_le_Lambda) :=
  Equiv.ofInjective
    (definition510Equation526PhysicalForwardMap two_le_Lambda) hinjective

@[simp]
theorem definition510Equation526PhysicalForwardRangeEquiv_apply_val
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    (definition510Equation526PhysicalForwardRangeEquiv
      two_le_Lambda hinjective createdClass).1 =
      definition510Equation526PhysicalForwardMap
        two_le_Lambda createdClass :=
  rfl

end

end Boltzmann.HardSphere
