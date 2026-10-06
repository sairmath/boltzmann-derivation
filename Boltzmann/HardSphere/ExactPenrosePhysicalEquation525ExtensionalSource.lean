module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceIsomorphism

/-!
# Extensional physical source quotient for equation (5.25)

The reindexing in equation (5.25) uses the printed triple consisting of a
bounded C-molecule, a selected Penrose forest, and the chronological order
of the created O-atoms.  A certified Lean creation trace is evidence that
this printed data produces the displayed target molecule; the collection of
all proof terms witnessing that fact is not itself an index in the paper.

`Definition510Equation525PhysicalSourcePresentationIso` deliberately keeps a
stronger boundary: it stores mutually inverse functions between the complete
Type-valued creation-witness spaces.  That relation is useful for transporting
trace-dependent constructions, but it is stronger than the extensional
correspondence used in the last line of (5.25).

This file supplies the paper-facing strict intermediate quotient.  It
preserves exactly the structural data displayed by the construction:

* the bounded physical base and the created target;
* both endpoint edges of every possible overlap;
* the physical linear order used by the rooted Penrose selection;
* the literal selected forest.

An additional proposition-valued compatibility relation below can compare
chronological schedule lists, cumulative edge ancestry, and final O-atom
ownership for two chosen creation witnesses.  It is deliberately not a field
of the paper-facing source isomorphism: schedules and traces occur only in the
proposition-valued realizability certificate, not in the printed index.  The
resulting structural relation composes and forgets proof multiplicity.  The
older quotient maps onto this one and remains an auxiliary refinement for
arguments that need actual trace transport.

Both quotients in this file preserve every physical particle label.  They
belong to the raw labeled stage of Proposition 5.10, not to the later
Definition-3.3 quotient that preserves only intrinsic root labels.  No
unconditional injectivity or equation-(5.25) bijection is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## Extensional compatibility of creation witnesses -/

/-- Two creation witnesses have the same mathematical schedule and ancestry
data relative to fixed base, target, and possible-overlap isomorphisms.

This optional proposition, rather than a map between witness spaces, records
the three laws previously attached to a directional
`Definition510Equation525PhysicalCreationWitnessTransport`.  It is not part
of the paper-facing source equivalence below. -/
structure Definition510Equation525PhysicalCreationWitnessCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {firstBase secondBase :
      Definition510Equation525PhysicalBase N ell parameters}
    {s_le_N : s ≤ N}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase firstBase))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase secondBase)))
    {firstForest : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase firstBase)
      s_le_N parameters.Lambda}
    {secondForest : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase secondBase)
      s_le_N parameters.Lambda}
    {firstTarget secondTarget : LabeledMolecule}
    (targetIso : PhysicalLabeledMoleculeIso firstTarget secondTarget)
    (overlapEquiv : Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase firstBase) ≃
      Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase secondBase))
    (firstWitness : Definition510Equation525PhysicalCreationWitness
      firstBase s_le_N firstForest firstTarget)
    (secondWitness : Definition510Equation525PhysicalCreationWitness
      secondBase s_le_N secondForest secondTarget) : Prop where
  schedule_map :
    List.map overlapEquiv firstWitness.1.orderedOverlaps =
      secondWitness.1.orderedOverlaps
  edgeToBase_map : ∀ edge,
    baseIso.dataIso.incidenceIso.edgeEquiv
        (firstWitness.2.edgeToBase edge) =
      secondWitness.2.edgeToBase
        (targetIso.dataIso.incidenceIso.edgeEquiv edge)
  finalOAtom_overlap_map : ∀ atom,
    overlapEquiv
        (firstWitness.2.canonicalTargetOAtomEquivSet atom).1 =
      (secondWitness.2.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1

namespace Definition510Equation525PhysicalCreationWitnessCompatible

/-- Identity compatibility of one complete creation witness. -/
theorem refl
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {base : Definition510Equation525PhysicalBase N ell parameters}
    {s_le_N : s ≤ N}
    {F : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda}
    {target : LabeledMolecule}
    (witness : Definition510Equation525PhysicalCreationWitness
      base s_le_N F target) :
    Definition510Equation525PhysicalCreationWitnessCompatible
      (PhysicalLabeledMoleculeIso.refl
        (definition510BaseLabeledMolecule
          (definition510Equation525PhysicalUnderlyingBase base)))
      (PhysicalLabeledMoleculeIso.refl target)
      (Equiv.refl _) witness witness where
  schedule_map := by simp
  edgeToBase_map _ := rfl
  finalOAtom_overlap_map atom := by
    change
      (witness.2.canonicalTargetOAtomEquivSet atom).1 =
        (witness.2.canonicalTargetOAtomEquivSet
          ((RawIncidenceIso.refl target.data.incidence).oAtomEquiv atom)).1
    congr 2

/-- Extensional compatibility is symmetric. -/
theorem symm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {firstBase secondBase :
      Definition510Equation525PhysicalBase N ell parameters}
    {s_le_N : s ≤ N}
    {baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase firstBase))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase secondBase))}
    {firstForest : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase firstBase)
      s_le_N parameters.Lambda}
    {secondForest : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase secondBase)
      s_le_N parameters.Lambda}
    {firstTarget secondTarget : LabeledMolecule}
    {targetIso : PhysicalLabeledMoleculeIso firstTarget secondTarget}
    {overlapEquiv : Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase firstBase) ≃
      Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase secondBase)}
    {firstWitness : Definition510Equation525PhysicalCreationWitness
      firstBase s_le_N firstForest firstTarget}
    {secondWitness : Definition510Equation525PhysicalCreationWitness
      secondBase s_le_N secondForest secondTarget}
    (compatible : Definition510Equation525PhysicalCreationWitnessCompatible
      baseIso targetIso overlapEquiv firstWitness secondWitness) :
    Definition510Equation525PhysicalCreationWitnessCompatible
      baseIso.symm targetIso.symm overlapEquiv.symm
      secondWitness firstWitness where
  schedule_map := by
    rw [← compatible.schedule_map, List.map_map]
    simp [Function.comp_def]
  edgeToBase_map edge := by
    change baseIso.dataIso.incidenceIso.edgeEquiv.symm
        (secondWitness.2.edgeToBase edge) =
      firstWitness.2.edgeToBase
        (targetIso.dataIso.incidenceIso.edgeEquiv.symm edge)
    apply baseIso.dataIso.incidenceIso.edgeEquiv.injective
    rw [baseIso.dataIso.incidenceIso.edgeEquiv.apply_symm_apply,
      compatible.edgeToBase_map,
      targetIso.dataIso.incidenceIso.edgeEquiv.apply_symm_apply]
  finalOAtom_overlap_map atom := by
    change overlapEquiv.symm
        (secondWitness.2.canonicalTargetOAtomEquivSet atom).1 =
      (firstWitness.2.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv.symm atom)).1
    apply overlapEquiv.injective
    rw [overlapEquiv.apply_symm_apply,
      compatible.finalOAtom_overlap_map,
      targetIso.dataIso.incidenceIso.oAtomEquiv.apply_symm_apply]

/-- Extensional compatibility composes through an intermediate witness. -/
theorem trans
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {firstBase secondBase thirdBase :
      Definition510Equation525PhysicalBase N ell parameters}
    {s_le_N : s ≤ N}
    {firstBaseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase firstBase))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase secondBase))}
    {secondBaseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase secondBase))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase thirdBase))}
    {firstForest : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase firstBase)
      s_le_N parameters.Lambda}
    {secondForest : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase secondBase)
      s_le_N parameters.Lambda}
    {thirdForest : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase thirdBase)
      s_le_N parameters.Lambda}
    {firstTarget secondTarget thirdTarget : LabeledMolecule}
    {firstTargetIso : PhysicalLabeledMoleculeIso firstTarget secondTarget}
    {secondTargetIso : PhysicalLabeledMoleculeIso secondTarget thirdTarget}
    {firstOverlapEquiv : Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase firstBase) ≃
      Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase secondBase)}
    {secondOverlapEquiv : Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase secondBase) ≃
      Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase thirdBase)}
    {firstWitness : Definition510Equation525PhysicalCreationWitness
      firstBase s_le_N firstForest firstTarget}
    {secondWitness : Definition510Equation525PhysicalCreationWitness
      secondBase s_le_N secondForest secondTarget}
    {thirdWitness : Definition510Equation525PhysicalCreationWitness
      thirdBase s_le_N thirdForest thirdTarget}
    (left : Definition510Equation525PhysicalCreationWitnessCompatible
      firstBaseIso firstTargetIso firstOverlapEquiv
      firstWitness secondWitness)
    (right : Definition510Equation525PhysicalCreationWitnessCompatible
      secondBaseIso secondTargetIso secondOverlapEquiv
      secondWitness thirdWitness) :
    Definition510Equation525PhysicalCreationWitnessCompatible
      (firstBaseIso.trans secondBaseIso)
      (firstTargetIso.trans secondTargetIso)
      (firstOverlapEquiv.trans secondOverlapEquiv)
      firstWitness thirdWitness where
  schedule_map := by
    calc
      List.map (firstOverlapEquiv.trans secondOverlapEquiv)
          firstWitness.1.orderedOverlaps =
        List.map secondOverlapEquiv
          (List.map firstOverlapEquiv
            firstWitness.1.orderedOverlaps) := by
              rw [List.map_map]
              rfl
      _ = thirdWitness.1.orderedOverlaps := by
        rw [left.schedule_map, right.schedule_map]
  edgeToBase_map edge := by
    change secondBaseIso.dataIso.incidenceIso.edgeEquiv
        (firstBaseIso.dataIso.incidenceIso.edgeEquiv
          (firstWitness.2.edgeToBase edge)) =
      thirdWitness.2.edgeToBase
        (secondTargetIso.dataIso.incidenceIso.edgeEquiv
          (firstTargetIso.dataIso.incidenceIso.edgeEquiv edge))
    rw [left.edgeToBase_map, right.edgeToBase_map]
  finalOAtom_overlap_map atom := by
    have hAtom :
        (firstTargetIso.trans secondTargetIso).dataIso.incidenceIso.oAtomEquiv
            atom =
          secondTargetIso.dataIso.incidenceIso.oAtomEquiv
            (firstTargetIso.dataIso.incidenceIso.oAtomEquiv atom) := by
      apply Subtype.ext
      rfl
    change secondOverlapEquiv
        (firstOverlapEquiv
          (firstWitness.2.canonicalTargetOAtomEquivSet atom).1) =
      (thirdWitness.2.canonicalTargetOAtomEquivSet
        ((firstTargetIso.trans secondTargetIso).dataIso.incidenceIso
          |>.oAtomEquiv atom)).1
    rw [hAtom, left.finalOAtom_overlap_map,
      right.finalOAtom_overlap_map]

end Definition510Equation525PhysicalCreationWitnessCompatible

/-! ## Extensional isomorphisms of printed source presentations -/

/-- A paper-facing strict isomorphism between source presentations in the
penultimate line of equation (5.25).

The structural fields preserve exactly the printed `(M, F, \prec)` data and
the realized target.  The proposition-valued schedule/trace certificates in
the source subtype are deliberately not compared: they certify membership
but are not summation coordinates in the paper. -/
structure Definition510Equation525PhysicalExtensionalSourcePresentationIso
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) where
  baseIso : PhysicalLabeledMoleculeIso
    (definition510BaseLabeledMolecule
      (definition510Equation525PhysicalUnderlyingBase first.1))
    (definition510BaseLabeledMolecule
      (definition510Equation525PhysicalUnderlyingBase second.1))
  targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1
  overlapEquiv : Definition510PossibleOverlap
      (definition510Equation525PhysicalUnderlyingBase first.1) ≃
    Definition510PossibleOverlap
      (definition510Equation525PhysicalUnderlyingBase second.1)
  firstEdge_map : ∀ overlap,
    baseIso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge =
      (overlapEquiv overlap).firstEdge
  secondEdge_map : ∀ overlap,
    baseIso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge =
      (overlapEquiv overlap).secondEdge
  order_iff : ∀ firstOverlap secondOverlap,
    overlapEquiv firstOverlap < overlapEquiv secondOverlap ↔
      firstOverlap < secondOverlap
  forest_map : Finset.map overlapEquiv.toEmbedding first.2.1.1 =
    second.2.1.1

namespace Definition510Equation525PhysicalExtensionalSourcePresentationIso

private theorem finset_map_symm_of_map_eq
    {alpha beta : Type*} [DecidableEq alpha] [DecidableEq beta]
    (equiv : alpha ≃ beta) {first : Finset alpha} {second : Finset beta}
    (hmap : Finset.map equiv.toEmbedding first = second) :
    Finset.map equiv.symm.toEmbedding second = first := by
  subst second
  ext value
  simp

/-- Both valid source representatives have a nonempty creation-witness type.
This follows from their proposition-valued subtype certificates, not from a
comparison of witness spaces. -/
theorem creationWitness_nonempty_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (_iso :
      Definition510Equation525PhysicalExtensionalSourcePresentationIso
        first second) :
    Nonempty (Definition510Equation525PhysicalCreationWitness
        first.1 s_le_N first.2.1 first.2.2.1) ↔
      Nonempty (Definition510Equation525PhysicalCreationWitness
        second.1 s_le_N second.2.1 second.2.2.1) := by
  constructor
  · intro _
    exact
      definition510Equation525PhysicalSelectionCreationRealized_iff_nonemptyWitness.mp
        second.2.2.2
  · intro _
    exact
      definition510Equation525PhysicalSelectionCreationRealized_iff_nonemptyWitness.mp
        first.2.2.2

/-- Proposition-valued spelling of preservation of schedule/trace
realizability. -/
theorem selectionCreationRealized_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (_iso :
      Definition510Equation525PhysicalExtensionalSourcePresentationIso
        first second) :
    Definition510Equation525PhysicalSelectionCreationRealized
        first.1 s_le_N first.2.1 first.2.2.1 ↔
      Definition510Equation525PhysicalSelectionCreationRealized
        second.1 s_le_N second.2.1 second.2.2.1 := by
  exact ⟨fun _ ↦ second.2.2.2, fun _ ↦ first.2.2.2⟩

/-- Identity extensional isomorphism. -/
def refl
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalSourcePresentationIso
      source source where
  baseIso := PhysicalLabeledMoleculeIso.refl _
  targetIso := PhysicalLabeledMoleculeIso.refl _
  overlapEquiv := Equiv.refl _
  firstEdge_map _ := rfl
  secondEdge_map _ := rfl
  order_iff _ _ := Iff.rfl
  forest_map := by simp

/-- Inverse extensional isomorphism. -/
def symm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (iso :
      Definition510Equation525PhysicalExtensionalSourcePresentationIso
        first second) :
    Definition510Equation525PhysicalExtensionalSourcePresentationIso
      second first where
  baseIso := iso.baseIso.symm
  targetIso := iso.targetIso.symm
  overlapEquiv := iso.overlapEquiv.symm
  firstEdge_map overlap := by
    change iso.baseIso.dataIso.incidenceIso.edgeEquiv.symm
        overlap.firstEdge = (iso.overlapEquiv.symm overlap).firstEdge
    apply iso.baseIso.dataIso.incidenceIso.edgeEquiv.injective
    rw [iso.baseIso.dataIso.incidenceIso.edgeEquiv.apply_symm_apply,
      iso.firstEdge_map, iso.overlapEquiv.apply_symm_apply]
  secondEdge_map overlap := by
    change iso.baseIso.dataIso.incidenceIso.edgeEquiv.symm
        overlap.secondEdge = (iso.overlapEquiv.symm overlap).secondEdge
    apply iso.baseIso.dataIso.incidenceIso.edgeEquiv.injective
    rw [iso.baseIso.dataIso.incidenceIso.edgeEquiv.apply_symm_apply,
      iso.secondEdge_map, iso.overlapEquiv.apply_symm_apply]
  order_iff firstOverlap secondOverlap := by
    simpa using
      (iso.order_iff (iso.overlapEquiv.symm firstOverlap)
        (iso.overlapEquiv.symm secondOverlap)).symm
  forest_map :=
    finset_map_symm_of_map_eq iso.overlapEquiv iso.forest_map

/-- Composition of extensional source isomorphisms. -/
def trans
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second third : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (left :
      Definition510Equation525PhysicalExtensionalSourcePresentationIso
        first second)
    (right :
      Definition510Equation525PhysicalExtensionalSourcePresentationIso
        second third) :
    Definition510Equation525PhysicalExtensionalSourcePresentationIso
      first third where
  baseIso := left.baseIso.trans right.baseIso
  targetIso := left.targetIso.trans right.targetIso
  overlapEquiv := left.overlapEquiv.trans right.overlapEquiv
  firstEdge_map overlap := by
    change right.baseIso.dataIso.incidenceIso.edgeEquiv
        (left.baseIso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge) =
      (right.overlapEquiv (left.overlapEquiv overlap)).firstEdge
    rw [left.firstEdge_map, right.firstEdge_map]
  secondEdge_map overlap := by
    change right.baseIso.dataIso.incidenceIso.edgeEquiv
        (left.baseIso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge) =
      (right.overlapEquiv (left.overlapEquiv overlap)).secondEdge
    rw [left.secondEdge_map, right.secondEdge_map]
  order_iff firstOverlap secondOverlap :=
    (right.order_iff (left.overlapEquiv firstOverlap)
      (left.overlapEquiv secondOverlap)).trans
      (left.order_iff firstOverlap secondOverlap)
  forest_map := by
    calc
      Finset.map (left.overlapEquiv.trans right.overlapEquiv).toEmbedding
          first.2.1.1 =
        Finset.map right.overlapEquiv.toEmbedding
          (Finset.map left.overlapEquiv.toEmbedding first.2.1.1) := by
            simpa using
              (Finset.map_map left.overlapEquiv.toEmbedding
                right.overlapEquiv.toEmbedding first.2.1.1).symm
      _ = third.2.1.1 := by
        rw [left.forest_map, right.forest_map]

/-- Forget the functional witness-space equivalence from the older strict
trace-transport boundary.  This comparison proves that the old relation is
an auxiliary refinement of the extensional paper-facing relation. -/
def ofTraceTransportIso
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalSourcePresentationIso
      first second) :
    Definition510Equation525PhysicalExtensionalSourcePresentationIso
      first second where
  baseIso := iso.baseIso
  targetIso := iso.targetIso
  overlapEquiv := iso.overlapEquiv
  firstEdge_map := iso.firstEdge_map
  secondEdge_map := iso.secondEdge_map
  order_iff := iso.order_iff
  forest_map := iso.forest_map

end Definition510Equation525PhysicalExtensionalSourcePresentationIso

/-! ## The extensional source quotient -/

/-- Two raw sources represent the same printed equation-(5.25) index when
there is an extensional source-presentation isomorphism between them. -/
def Definition510Equation525PhysicalExtensionalSourceEquivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) : Prop :=
  Nonempty
    (Definition510Equation525PhysicalExtensionalSourcePresentationIso
      first second)

/-- The extensional source relation is a setoid. -/
def definition510Equation525PhysicalExtensionalSourceRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :
    Setoid (Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) where
  r := Definition510Equation525PhysicalExtensionalSourceEquivalent
  iseqv :=
    ⟨fun source ↦
        ⟨Definition510Equation525PhysicalExtensionalSourcePresentationIso.refl
          source⟩,
      fun ⟨iso⟩ ↦ ⟨iso.symm⟩,
      fun ⟨left⟩ ⟨right⟩ ↦ ⟨left.trans right⟩⟩

/-- The paper-facing all-label-preserving source quotient for the
equation-(5.25) reindexing. -/
abbrev Definition510Equation525PhysicalExtensionalSourceClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  Quotient
    (definition510Equation525PhysicalExtensionalSourceRepresentativeSetoid
      N ell s parameters s_le_N)

/-- Send a raw source to its extensional class. -/
def definition510Equation525PhysicalExtensionalSourceClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N :=
  Quotient.mk _ source

/-- Equality of extensional source classes is exactly the extensional
source relation. -/
theorem definition510Equation525PhysicalExtensionalSourceClass_eq_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalExtensionalSourceClass first =
        definition510Equation525PhysicalExtensionalSourceClass second ↔
      Definition510Equation525PhysicalExtensionalSourceEquivalent
        first second := by
  exact Quotient.eq_iff_equiv

/-- Every old trace-transport equivalence is extensionally equivalent. -/
theorem definition510Equation525PhysicalSourceEquivalent_implies_extensional
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (equivalent : Definition510Equation525PhysicalSourceEquivalent
      first second) :
    Definition510Equation525PhysicalExtensionalSourceEquivalent
      first second := by
  rcases equivalent with ⟨iso⟩
  exact ⟨Definition510Equation525PhysicalExtensionalSourcePresentationIso.ofTraceTransportIso
    iso⟩

/-- Canonical projection from the older trace-transport quotient to the
paper-facing extensional quotient. -/
def definition510Equation525PhysicalSourceClassToExtensional
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalSourceClass
        N ell s parameters s_le_N →
      Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N :=
  Quotient.lift
    definition510Equation525PhysicalExtensionalSourceClass (by
      intro first second equivalent
      apply
        (definition510Equation525PhysicalExtensionalSourceClass_eq_iff
          first second).2
      exact
        definition510Equation525PhysicalSourceEquivalent_implies_extensional
          equivalent)

@[simp]
theorem definition510Equation525PhysicalSourceClassToExtensional_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalSourceClassToExtensional
        (definition510Equation525PhysicalSourceClass source) =
      definition510Equation525PhysicalExtensionalSourceClass source :=
  rfl

/-- The old trace-transport quotient is an auxiliary refinement: every
extensional class has an old strict class above it.  No injectivity of this
comparison is asserted. -/
theorem definition510Equation525PhysicalSourceClassToExtensional_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Surjective
      (definition510Equation525PhysicalSourceClassToExtensional
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  intro extensionalClass
  refine Quotient.inductionOn extensionalClass ?_
  intro source
  exact ⟨definition510Equation525PhysicalSourceClass source, rfl⟩

/-! ## Forgetting to created target classes -/

/-- Extensional source equivalence preserves the physical created target. -/
theorem definition510Equation525PhysicalExtensionalSourceEquivalent_forget
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (equivalent :
      Definition510Equation525PhysicalExtensionalSourceEquivalent
        first second) :
    PhysicalLabeledMoleculeEquivalent
      (definition510Equation525PhysicalForget first).1
      (definition510Equation525PhysicalForget second).1 := by
  rcases equivalent with ⟨iso⟩
  exact ⟨iso.targetIso⟩

/-- Forget the printed source data from an extensional source class. -/
def definition510Equation525PhysicalForgetExtensionalSourceClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N →
      Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N :=
  Quotient.lift definition510Equation525PhysicalForgetClass (by
    intro first second equivalent
    apply (definition510Equation525PhysicalCreatedClass_eq_iff
      (definition510Equation525PhysicalForget first)
      (definition510Equation525PhysicalForget second)).2
    exact
      definition510Equation525PhysicalExtensionalSourceEquivalent_forget
        equivalent)

@[simp]
theorem definition510Equation525PhysicalForgetExtensionalSourceClass_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalForgetExtensionalSourceClass
        (definition510Equation525PhysicalExtensionalSourceClass source) =
      definition510Equation525PhysicalForgetClass source :=
  rfl

/-- Forgetting through the old auxiliary quotient or directly through the
extensional quotient gives the same created class. -/
theorem definition510Equation525PhysicalForgetSourceClass_factorization
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceClass : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalForgetExtensionalSourceClass
        (definition510Equation525PhysicalSourceClassToExtensional
          sourceClass) =
      definition510Equation525PhysicalForgetSourceClass sourceClass := by
  refine Quotient.inductionOn sourceClass ?_
  intro source
  rfl

/-- Every created class is represented by an extensional source class. -/
theorem
    definition510Equation525PhysicalForgetExtensionalSourceClass_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Surjective
      (definition510Equation525PhysicalForgetExtensionalSourceClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  intro createdClass
  rcases definition510Equation525PhysicalForgetClass_surjective createdClass
    with ⟨source, hsource⟩
  exact
    ⟨definition510Equation525PhysicalExtensionalSourceClass source, by
      simpa using hsource⟩

/-! ## The exact extensional injectivity criterion -/

/-- Raw semantic uniqueness at the paper-facing extensional level.

It asks precisely whether physical equivalence of created targets recovers
the printed source presentation up to the extensional relation above.  It
does not ask for an equivalence of full creation-witness spaces. -/
def Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first).1
        (definition510Equation525PhysicalForget second).1 →
      Definition510Equation525PhysicalExtensionalSourceEquivalent
        first second

/-- Raw extensional uniqueness implies quotient injectivity. -/
theorem
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_implies_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion :
      Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
        N ell s parameters s_le_N) :
    Function.Injective
      (definition510Equation525PhysicalForgetExtensionalSourceClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  intro firstClass secondClass
  refine Quotient.inductionOn₂ firstClass secondClass ?_
  intro first second classes_eq
  apply
    (definition510Equation525PhysicalExtensionalSourceClass_eq_iff
      first second).2
  apply criterion first second
  apply (definition510Equation525PhysicalCreatedClass_eq_iff
    (definition510Equation525PhysicalForget first)
    (definition510Equation525PhysicalForget second)).1
  change definition510Equation525PhysicalForgetClass first =
    definition510Equation525PhysicalForgetClass second at classes_eq
  exact classes_eq

/-- Quotient injectivity recovers the raw extensional uniqueness criterion. -/
theorem
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (injective : Function.Injective
      (definition510Equation525PhysicalForgetExtensionalSourceClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N))) :
    Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent
  apply
    (definition510Equation525PhysicalExtensionalSourceClass_eq_iff
      first second).1
  apply injective
  change definition510Equation525PhysicalForgetClass first =
    definition510Equation525PhysicalForgetClass second
  apply (definition510Equation525PhysicalCreatedClass_eq_iff
    (definition510Equation525PhysicalForget first)
    (definition510Equation525PhysicalForget second)).2
  exact targetsEquivalent

/-- The raw criterion is exactly, not merely sufficiently, injectivity of
the extensional forgetful map. -/
theorem
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_iff_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
        N ell s parameters s_le_N ↔
      Function.Injective
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          (N := N) (ell := ell) (s := s)
          (parameters := parameters) (s_le_N := s_le_N)) :=
  ⟨definition510Equation525PhysicalExtensionalRawUniquenessCriterion_implies_injective,
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_injective⟩

/-! ## Conditional paper-facing bijection -/

/-- The sole remaining quotient-level obligation for the extensional strict
equation-(5.25) reindexing.  No inhabitant is asserted. -/
structure Definition510Equation525PhysicalExtensionalBijectionBoundary
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop where
  injective : Function.Injective
    (definition510Equation525PhysicalForgetExtensionalSourceClass
      (N := N) (ell := ell) (s := s)
      (parameters := parameters) (s_le_N := s_le_N))

namespace Definition510Equation525PhysicalExtensionalBijectionBoundary

/-- Construct the quotient boundary from the equivalent raw criterion. -/
theorem ofRawUniquenessCriterion
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion :
      Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N where
  injective :=
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_implies_injective
      criterion

/-- A boundary yields its exact raw uniqueness criterion. -/
theorem rawUniquenessCriterion
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
      N ell s parameters s_le_N :=
  definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_injective
    boundary.injective

/-- Conditional equivalence between extensional source classes and created
target classes.  Surjectivity is unconditional; only injectivity is supplied
by the explicit boundary. -/
def equiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N ≃
      Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N :=
  Equiv.ofBijective
    (definition510Equation525PhysicalForgetExtensionalSourceClass
      (N := N) (ell := ell) (s := s)
      (parameters := parameters) (s_le_N := s_le_N))
    ⟨boundary.injective,
      definition510Equation525PhysicalForgetExtensionalSourceClass_surjective⟩

@[simp]
theorem equiv_apply
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (sourceClass : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N) :
    boundary.equiv sourceClass =
      definition510Equation525PhysicalForgetExtensionalSourceClass
        sourceClass :=
  rfl

@[simp]
theorem recoveredCreatedClass_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalForgetExtensionalSourceClass
        (boundary.equiv.symm createdClass) = createdClass := by
  rw [← equiv_apply]
  exact boundary.equiv.apply_symm_apply createdClass

@[simp]
theorem recoveredSourceClass_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (sourceClass : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N) :
    boundary.equiv.symm
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          sourceClass) =
      sourceClass := by
  rw [← equiv_apply]
  exact boundary.equiv.symm_apply_apply sourceClass

end Definition510Equation525PhysicalExtensionalBijectionBoundary

end

end Boltzmann.HardSphere
