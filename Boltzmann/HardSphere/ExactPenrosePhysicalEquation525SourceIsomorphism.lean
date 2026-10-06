module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Carrier
public import Boltzmann.Molecule.DeletedClusterGraphIsomorphism

/-!
# Physical source-presentation isomorphisms for equation (5.25)

The penultimate line of equation (5.25) is indexed by more than its created
target.  A source presentation contains a bounded physical C-molecule, a
selected Penrose forest on that base, and a chronological realization of
the selected overlaps by O-creations.  Consequently, quotienting source
presentations merely by isomorphism of their final targets would discard
part of the printed indexing data.

This file defines the stronger source relation.  Its explicit boundary data
consists of:

* a physical-label-preserving isomorphism of the bounded bases;
* a physical-label-preserving isomorphism of the created targets;
* an order-preserving equivalence of possible overlaps, commuting with both
  exact source-edge slots;
* equality of the selected forests after mapping that equivalence; and
* transports in both directions for every schedule/creation-trace witness.

Witness transport is required to preserve the chronological overlap list,
the cumulative final-edge-to-base-edge ancestry map, and the canonical
correspondence between final O-atoms and selected overlaps.  These laws are
strong enough to compose without any uniqueness assumption for creation
traces.  They are deliberately stored as boundary data: the current
O-creation library does not yet construct them from arbitrary endpoint
isomorphisms.

This all-line-label-preserving relation is a strict intermediate refinement,
not the final quotient asserted by Remark 3.4.  The paper's Definition-3.3
relation preserves only labels of intrinsic root lines.  That weaker datum
does not preserve the orientation of `Definition510PossibleOverlap` or the
all-particle-label order used by the rooted Penrose selection.  A passage to
the paper's coarser classes therefore still requires a separate invariance
or symmetry argument.  The strict quotient below maps surjectively to the
already defined strict quotient of created targets.  No injectivity,
bijection, or identification with the Definition-3.3 quotient is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## Untruncated creation witnesses -/

/-- The Type-valued schedule and creation trace hidden by the
proposition-valued realizability predicate in the raw equation-(5.25)
carrier.  Keeping this witness in `Type` permits an isomorphism boundary to
transport actual traces rather than only their truth values. -/
abbrev Definition510Equation525PhysicalCreationWitness
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda)
    (target : LabeledMolecule) :=
  Σ schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase base) F.1,
    Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase base)
      F.1 schedule target

/-- The proposition-valued realization used by the raw carrier is exactly
nonemptiness of the corresponding Type-valued creation witness. -/
theorem definition510Equation525PhysicalSelectionCreationRealized_iff_nonemptyWitness
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {base : Definition510Equation525PhysicalBase N ell parameters}
    {s_le_N : s ≤ N}
    {F : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda}
    {target : LabeledMolecule} :
    Definition510Equation525PhysicalSelectionCreationRealized
        base s_le_N F target ↔
      Nonempty (Definition510Equation525PhysicalCreationWitness
        base s_le_N F target) := by
  constructor
  · rintro ⟨schedule, ⟨trace⟩⟩
    exact ⟨⟨schedule, trace⟩⟩
  · rintro ⟨⟨schedule, trace⟩⟩
    exact ⟨schedule, ⟨trace⟩⟩

/-! ## Exact transport of one creation-witness space -/

/-- A directional transport of complete equation-(5.25) creation
witnesses.

The first coherence law transports chronological schedules.  The second
commutes with the cumulative map from final edges back to the base.  The
third identifies each final O-atom with the transported literal selected
overlap.  Thus `toFun` cannot be justified merely by knowing that both
realizability propositions are inhabited. -/
structure Definition510Equation525PhysicalCreationWitnessTransport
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
        (definition510Equation525PhysicalUnderlyingBase secondBase)) where
  toFun : Definition510Equation525PhysicalCreationWitness
      firstBase s_le_N firstForest firstTarget →
    Definition510Equation525PhysicalCreationWitness
      secondBase s_le_N secondForest secondTarget
  schedule_map : ∀ witness,
    List.map overlapEquiv witness.1.orderedOverlaps =
      (toFun witness).1.orderedOverlaps
  edgeToBase_map : ∀ witness edge,
    baseIso.dataIso.incidenceIso.edgeEquiv
        (witness.2.edgeToBase edge) =
      (toFun witness).2.edgeToBase
        (targetIso.dataIso.incidenceIso.edgeEquiv edge)
  finalOAtom_overlap_map : ∀ witness atom,
    overlapEquiv
        (witness.2.canonicalTargetOAtomEquivSet atom).1 =
      ((toFun witness).2.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1

namespace Definition510Equation525PhysicalCreationWitnessTransport

/-- Identity transport of every chronological creation witness. -/
def refl
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda)
    (target : LabeledMolecule) :
    Definition510Equation525PhysicalCreationWitnessTransport
      (PhysicalLabeledMoleculeIso.refl
        (definition510BaseLabeledMolecule
          (definition510Equation525PhysicalUnderlyingBase base)))
      (firstForest := F) (secondForest := F)
      (PhysicalLabeledMoleculeIso.refl target)
      (Equiv.refl _) where
  toFun := id
  schedule_map _ := by simp
  edgeToBase_map _ _ := rfl
  finalOAtom_overlap_map witness atom := by
    change
      (witness.2.canonicalTargetOAtomEquivSet atom).1 =
        (witness.2.canonicalTargetOAtomEquivSet
          ((RawIncidenceIso.refl target.data.incidence).oAtomEquiv atom)).1
    congr 2

/-- Composition of exact witness transports.  No trace uniqueness is used:
the actual forward maps and all three commuting laws are composed. -/
def trans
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
    (left : Definition510Equation525PhysicalCreationWitnessTransport
      firstBaseIso (firstForest := firstForest)
      (secondForest := secondForest) firstTargetIso firstOverlapEquiv)
    (right : Definition510Equation525PhysicalCreationWitnessTransport
      secondBaseIso (firstForest := secondForest)
      (secondForest := thirdForest) secondTargetIso secondOverlapEquiv) :
    Definition510Equation525PhysicalCreationWitnessTransport
      (firstBaseIso.trans secondBaseIso)
      (firstForest := firstForest) (secondForest := thirdForest)
      (firstTargetIso.trans secondTargetIso)
      (firstOverlapEquiv.trans secondOverlapEquiv) where
  toFun witness := right.toFun (left.toFun witness)
  schedule_map witness := by
    calc
      List.map (firstOverlapEquiv.trans secondOverlapEquiv)
          witness.1.orderedOverlaps =
        List.map secondOverlapEquiv
          (List.map firstOverlapEquiv witness.1.orderedOverlaps) := by
            induction witness.1.orderedOverlaps with
            | nil => rfl
            | cons overlap tail ih =>
                change secondOverlapEquiv (firstOverlapEquiv overlap) ::
                    List.map (firstOverlapEquiv.trans secondOverlapEquiv) tail =
                  secondOverlapEquiv (firstOverlapEquiv overlap) ::
                    List.map secondOverlapEquiv
                      (List.map firstOverlapEquiv tail)
                rw [ih]
      _ = (right.toFun (left.toFun witness)).1.orderedOverlaps := by
        rw [left.schedule_map, right.schedule_map]
  edgeToBase_map witness edge := by
    change secondBaseIso.dataIso.incidenceIso.edgeEquiv
        (firstBaseIso.dataIso.incidenceIso.edgeEquiv
          (witness.2.edgeToBase edge)) =
      (right.toFun (left.toFun witness)).2.edgeToBase
        (secondTargetIso.dataIso.incidenceIso.edgeEquiv
          (firstTargetIso.dataIso.incidenceIso.edgeEquiv edge))
    rw [left.edgeToBase_map, right.edgeToBase_map]
  finalOAtom_overlap_map witness atom := by
    have hAtom :
        (firstTargetIso.trans secondTargetIso).dataIso.incidenceIso.oAtomEquiv
            atom =
          secondTargetIso.dataIso.incidenceIso.oAtomEquiv
            (firstTargetIso.dataIso.incidenceIso.oAtomEquiv atom) := by
      apply Subtype.ext
      rfl
    change secondOverlapEquiv
        (firstOverlapEquiv
          (witness.2.canonicalTargetOAtomEquivSet atom).1) =
      ((right.toFun (left.toFun witness)).2.canonicalTargetOAtomEquivSet
        ((firstTargetIso.trans secondTargetIso).dataIso.incidenceIso
          |>.oAtomEquiv atom)).1
    rw [hAtom, left.finalOAtom_overlap_map,
      right.finalOAtom_overlap_map]

end Definition510Equation525PhysicalCreationWitnessTransport

/-! ## Isomorphisms of complete raw source presentations -/

/-- A strict physical isomorphism boundary between two raw physical source
presentations of equation (5.25).

The possible-overlap equivalence is not an unconstrained finite-carrier
renaming: it must map both ordered source-edge slots through the base
isomorphism and preserve the paper's physical linear order.  The forest law
then compares the literal selected Penrose forests.  Finally, the two
witness transports compare all possible chronological realizations in both
directions. -/
structure Definition510Equation525PhysicalSourcePresentationIso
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
  forward : Definition510Equation525PhysicalCreationWitnessTransport
    baseIso (firstForest := first.2.1) (secondForest := second.2.1)
    targetIso overlapEquiv
  backward : Definition510Equation525PhysicalCreationWitnessTransport
    baseIso.symm (firstForest := second.2.1) (secondForest := first.2.1)
    targetIso.symm overlapEquiv.symm
  backward_forward : Function.LeftInverse backward.toFun forward.toFun
  forward_backward : Function.LeftInverse forward.toFun backward.toFun

namespace Definition510Equation525PhysicalSourcePresentationIso

/-- The two directional transports form an exact equivalence of the full
schedule/creation-trace witness spaces. -/
def creationWitnessEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalSourcePresentationIso
      first second) :
    Definition510Equation525PhysicalCreationWitness
        first.1 s_le_N first.2.1 first.2.2.1 ≃
      Definition510Equation525PhysicalCreationWitness
        second.1 s_le_N second.2.1 second.2.2.1 where
  toFun := iso.forward.toFun
  invFun := iso.backward.toFun
  left_inv := iso.backward_forward
  right_inv := iso.forward_backward

private theorem finset_map_symm_of_map_eq
    {alpha beta : Type*} [DecidableEq alpha] [DecidableEq beta]
    (equiv : alpha ≃ beta) {first : Finset alpha} {second : Finset beta}
    (hmap : Finset.map equiv.toEmbedding first = second) :
    Finset.map equiv.symm.toEmbedding second = first := by
  subst second
  ext value
  simp

/-- Identity isomorphism of a raw physical source presentation. -/
def refl
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalSourcePresentationIso source source where
  baseIso := PhysicalLabeledMoleculeIso.refl _
  targetIso := PhysicalLabeledMoleculeIso.refl _
  overlapEquiv := Equiv.refl _
  firstEdge_map _ := rfl
  secondEdge_map _ := rfl
  order_iff _ _ := Iff.rfl
  forest_map := by simp
  forward := Definition510Equation525PhysicalCreationWitnessTransport.refl
    source.1 s_le_N source.2.1 source.2.2.1
  backward := Definition510Equation525PhysicalCreationWitnessTransport.refl
    source.1 s_le_N source.2.1 source.2.2.1
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- Inverse isomorphism of raw source presentations. -/
def symm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalSourcePresentationIso
      first second) :
    Definition510Equation525PhysicalSourcePresentationIso second first where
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
  forest_map := finset_map_symm_of_map_eq iso.overlapEquiv iso.forest_map
  forward := iso.backward
  backward := iso.forward
  backward_forward := iso.forward_backward
  forward_backward := iso.backward_forward

/-- Composition of strict raw source-presentation isomorphisms. -/
def trans
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second third : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (left : Definition510Equation525PhysicalSourcePresentationIso
      first second)
    (right : Definition510Equation525PhysicalSourcePresentationIso
      second third) :
    Definition510Equation525PhysicalSourcePresentationIso first third where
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
  forward := left.forward.trans right.forward
  backward := right.backward.trans left.backward
  backward_forward witness := by
    change left.backward.toFun
        (right.backward.toFun
          (right.forward.toFun (left.forward.toFun witness))) = witness
    rw [right.backward_forward, left.backward_forward]
  forward_backward witness := by
    change right.forward.toFun
        (left.forward.toFun
          (left.backward.toFun (right.backward.toFun witness))) = witness
    rw [left.forward_backward, right.forward_backward]

end Definition510Equation525PhysicalSourcePresentationIso

/-! ## The source setoid and its forgetful map -/

/-- Two raw source presentations are equivalent when there is a complete
source-presentation isomorphism carrying all base, forest, order, schedule,
ancestry, and created-O-atom data. -/
def Definition510Equation525PhysicalSourceEquivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) : Prop :=
  Nonempty
    (Definition510Equation525PhysicalSourcePresentationIso first second)

/-- The strict source-presentation equivalence is reflexive, symmetric,
and transitive by identity, inverse, and composition of every stored
transport boundary. -/
def definition510Equation525PhysicalSourceRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :
    Setoid (Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) where
  r := Definition510Equation525PhysicalSourceEquivalent
  iseqv :=
    ⟨fun source ↦
        ⟨Definition510Equation525PhysicalSourcePresentationIso.refl source⟩,
      fun ⟨iso⟩ ↦ ⟨iso.symm⟩,
      fun ⟨left⟩ ⟨right⟩ ↦ ⟨left.trans right⟩⟩

/-- The strict intermediate quotient of complete physical source
presentations.  This is finer than the paper's root-label-only quotient. -/
abbrev Definition510Equation525PhysicalSourceClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  Quotient
    (definition510Equation525PhysicalSourceRepresentativeSetoid
      N ell s parameters s_le_N)

/-- Send one raw source presentation to its canonical source class. -/
def definition510Equation525PhysicalSourceClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N :=
  Quotient.mk _ source

/-- Equality of strict source classes is exactly the complete strict source
relation, not merely equivalence of their created targets. -/
theorem definition510Equation525PhysicalSourceClass_eq_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalSourceClass first =
        definition510Equation525PhysicalSourceClass second ↔
      Definition510Equation525PhysicalSourceEquivalent first second := by
  exact Quotient.eq_iff_equiv

/-- A complete strict source isomorphism always induces physical equivalence of
the forgotten created targets.  Only the target-isomorphism field is used
at this projection; the stronger fields retain the full source indexing data
before forgetting. -/
theorem definition510Equation525PhysicalSourceEquivalent_forget
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (equivalent : Definition510Equation525PhysicalSourceEquivalent
      first second) :
    PhysicalLabeledMoleculeEquivalent
      (definition510Equation525PhysicalForget first).1
      (definition510Equation525PhysicalForget second).1 := by
  rcases equivalent with ⟨iso⟩
  exact ⟨iso.targetIso⟩

/-- The strict all-label relation forgets to the coarser Definition-3.3
root-label relation on created targets.  The converse is not claimed. -/
theorem definition510Equation525PhysicalSourceEquivalent_forget_labeled
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (equivalent : Definition510Equation525PhysicalSourceEquivalent
      first second) :
    LabeledMoleculeEquivalent
      (definition510Equation525PhysicalForget first).1
      (definition510Equation525PhysicalForget second).1 :=
  physicalLabeledMoleculeEquivalent_implies_labeledMoleculeEquivalent
    (definition510Equation525PhysicalSourceEquivalent_forget equivalent)

/-- The strict source relation also forgets to Definition-3.3 equivalence
of the canonically labeled bounded bases.  Again, no converse is asserted. -/
theorem definition510Equation525PhysicalSourceEquivalent_base_labeled
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (equivalent : Definition510Equation525PhysicalSourceEquivalent
      first second) :
    LabeledMoleculeEquivalent
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1)) := by
  rcases equivalent with ⟨iso⟩
  exact iso.baseIso.labeledMoleculeEquivalent

/-- Forgetting base, forest, and trace data descends from strict physical
source classes to strict physical created-target classes. -/
def definition510Equation525PhysicalForgetSourceClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalSourceClass
        N ell s parameters s_le_N →
      Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N :=
  Quotient.lift definition510Equation525PhysicalForgetClass (by
    intro first second equivalent
    apply (definition510Equation525PhysicalCreatedClass_eq_iff
      (definition510Equation525PhysicalForget first)
      (definition510Equation525PhysicalForget second)).2
    exact definition510Equation525PhysicalSourceEquivalent_forget equivalent)

@[simp]
theorem definition510Equation525PhysicalForgetSourceClass_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalForgetSourceClass
        (definition510Equation525PhysicalSourceClass source) =
      definition510Equation525PhysicalForgetClass source :=
  rfl

/-- Every strict created physical class has a strict source class above it.
This is inherited from the image definition of created representatives; it
does not assert that the source class is unique. -/
theorem definition510Equation525PhysicalForgetSourceClass_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Surjective
      (definition510Equation525PhysicalForgetSourceClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  intro target
  rcases definition510Equation525PhysicalForgetClass_surjective target with
    ⟨source, hsource⟩
  exact ⟨definition510Equation525PhysicalSourceClass source, by
    simpa using hsource⟩

end

end Boltzmann.HardSphere
