module

public import Boltzmann.Estimates.Prop97ActualPrimitivePortOriginalFamily
public import Boltzmann.Estimates.Prop97ActualPrefixRetainedWitnessTransport
public import Boltzmann.Estimates.ActualRefiningPrefixCount
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses

/-!
The SAME original E witness is read at the SAME old word's actual prefix.
Only pairs whose two owners genuinely survive enter the target family.
The literal deleted-site ledger accounts for every discarded pair, once,
and the retained pairs keep their fixed-port certificate on the actual
leaf restriction. The cardinality output retains the actual deletion debt.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The original names of the literal sites removed by this actual prefix. -/
def q97ActualPrefixDeletedAtoms : {source target : MoleculeData} →
    ODeletionPrefix source target → Finset source.incidence.Atom
  | _, _, .done _ _ => ∅
  | _, _, .step first rest => insert first.site.atom
      ((q97ActualPrefixDeletedAtoms rest).image fun atom => (first.atomEquiv.symm atom).val)

private theorem deleted_atom_iff_not_retained
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ atom : source.incidence.Atom,
      atom ∈ q97ActualPrefixDeletedAtoms trace ↔
        ¬ ∃ finalAtom : target.incidence.Atom, trace.retainedAtomEmbedding finalAtom = atom := by
  induction trace with
  | done _ _ =>
      intro atom
      constructor
      · intro member
        exact False.elim (Finset.notMem_empty atom member)
      · intro absent
        exact False.elim (absent ⟨atom, rfl⟩)
  | step first rest ih =>
      intro atom
      constructor
      · intro member retained
        obtain ⟨finalAtom, read⟩ := retained
        rcases Finset.mem_insert.mp member with atSite | later
        · exact (first.atomEquiv.symm (rest.retainedAtomEmbedding finalAtom)).property
            (read.trans atSite)
        · obtain ⟨middleAtom, removed, equal⟩ := Finset.mem_image.mp later
          have same : middleAtom = rest.retainedAtomEmbedding finalAtom :=
            first.atomEquiv.symm.injective (Subtype.ext (equal.trans read.symm))
          exact (ih middleAtom).mp removed ⟨finalAtom, same.symm⟩
      · intro absent
        by_cases atSite : atom = first.site.atom
        · exact Finset.mem_insert.mpr (Or.inl atSite)
        · let middleAtom := first.atomEquiv ⟨atom, atSite⟩
          have laterAbsent : ¬ ∃ finalAtom : _, rest.retainedAtomEmbedding finalAtom = middleAtom := by
            rintro ⟨finalAtom, read⟩
            apply absent
            refine ⟨finalAtom, ?_⟩
            change (first.atomEquiv.symm (rest.retainedAtomEmbedding finalAtom)).val = atom
            rw [read]
            exact congrArg Subtype.val (first.atomEquiv.symm_apply_apply ⟨atom, atSite⟩)
          apply Finset.mem_insert.mpr
          apply Or.inr
          refine Finset.mem_image.mpr ⟨middleAtom, (ih middleAtom).mpr laterAbsent, ?_⟩
          exact congrArg Subtype.val (first.atomEquiv.symm_apply_apply ⟨atom, atSite⟩)

private theorem deleted_atom_card
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    (q97ActualPrefixDeletedAtoms trace).card = trace.stepCount := by
  induction trace with
  | done _ _ => rfl
  | step first rest ih =>
      have injective : Function.Injective (fun atom => (first.atomEquiv.symm atom).val) := by
        intro a b equal
        exact first.atomEquiv.symm.injective (Subtype.ext equal)
      have absent : first.site.atom ∉ (q97ActualPrefixDeletedAtoms rest).image
          (fun atom => (first.atomEquiv.symm atom).val) := by
        rintro member
        obtain ⟨atom, _removed, equal⟩ := Finset.mem_image.mp member
        exact (first.atomEquiv.symm atom).property equal
      change (insert first.site.atom ((q97ActualPrefixDeletedAtoms rest).image
        (fun atom => (first.atomEquiv.symm atom).val))).card = rest.stepCount + 1
      rw [Finset.card_insert_eq_ite, ite_eq_right absent,
        Finset.card_image_of_injective _ injective, ih]

/-- Literal target owners whose two retained original names belong to the
fixed original E family. This definition chooses no atom or port lift. -/
def q97PrimitivePortRetainedOriginalFamily {source target : MoleculeData}
    (trace : ODeletionPrefix source target) {k : ℕ}
    (witness : q97PrimitivePortWitness source k) :
    Finset (target.incidence.Atom × target.incidence.Atom) :=
  Finset.univ.filter fun pr =>
    (trace.retainedAtomEmbedding pr.1, trace.retainedAtomEmbedding pr.2) ∈
      q97PrimitivePortOriginalOwnerFamily source witness

private theorem retained_family_card_and_loss
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (family : Finset (source.incidence.Atom × source.incidence.Atom))
    (apart : ∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
      Disjoint ({pr.1, pr.2} : Finset source.incidence.Atom) {other.1, other.2}) :
    let native := Finset.univ.filter fun pr : target.incidence.Atom × target.incidence.Atom =>
      (trace.retainedAtomEmbedding pr.1, trace.retainedAtomEmbedding pr.2) ∈ family
    native.card ≤ family.card ∧ family.card ≤ native.card + trace.stepCount := by
  intro native
  let back := fun pr : target.incidence.Atom × target.incidence.Atom =>
    (trace.retainedAtomEmbedding pr.1, trace.retainedAtomEmbedding pr.2)
  let survives := fun pr : source.incidence.Atom × source.incidence.Atom =>
    (∃ a : target.incidence.Atom, trace.retainedAtomEmbedding a = pr.1) ∧
      (∃ b : target.incidence.Atom, trace.retainedAtomEmbedding b = pr.2)
  let kept := family.filter survives
  let lost := family.filter fun pr => ¬ survives pr
  have injective : Function.Injective back := by
    intro a b equal
    exact Prod.ext (trace.retainedAtomEmbedding.injective (congrArg Prod.fst equal))
      (trace.retainedAtomEmbedding.injective (congrArg Prod.snd equal))
  have image : native.image back = kept := by
    ext pr
    constructor
    · intro member
      obtain ⟨original, selected, rfl⟩ := Finset.mem_image.mp member
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp selected).2,
        ⟨⟨original.1, rfl⟩, ⟨original.2, rfl⟩⟩⟩
    · intro member
      obtain ⟨selected, ⟨⟨a, first⟩, ⟨b, second⟩⟩⟩ := Finset.mem_filter.mp member
      have read : back (a, b) = pr := Prod.ext first second
      refine Finset.mem_image.mpr ⟨(a, b), ?_, read⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change back (a, b) ∈ family
      rw [read]
      exact selected
  have cardinal : native.card = kept.card := by
    rw [← image, Finset.card_image_of_injective _ injective]
  let charge := fun pr : source.incidence.Atom × source.incidence.Atom =>
    if pr.1 ∈ q97ActualPrefixDeletedAtoms trace then pr.1 else pr.2
  have charge_owner : ∀ pr, charge pr ∈ ({pr.1, pr.2} : Finset source.incidence.Atom) := by
    intro pr
    by_cases first : pr.1 ∈ q97ActualPrefixDeletedAtoms trace
    · change (if pr.1 ∈ q97ActualPrefixDeletedAtoms trace then pr.1 else pr.2) ∈ _
      rw [ite_eq_left first]
      exact Finset.mem_insert_self _ _
    · change (if pr.1 ∈ q97ActualPrefixDeletedAtoms trace then pr.1 else pr.2) ∈ _
      rw [ite_eq_right first]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have maps : Set.MapsTo charge lost (q97ActualPrefixDeletedAtoms trace) := by
    intro pr member
    change charge pr ∈ q97ActualPrefixDeletedAtoms trace
    have missing := (Finset.mem_filter.mp member).2
    by_cases first : pr.1 ∈ q97ActualPrefixDeletedAtoms trace
    · simpa only [charge, ite_eq_left first] using first
    · have firstSurvives : ∃ a : target.incidence.Atom,
          trace.retainedAtomEmbedding a = pr.1 := by
        by_contra absent
        exact first ((deleted_atom_iff_not_retained trace pr.1).mpr absent)
      have secondAbsent : ¬ ∃ b : target.incidence.Atom,
          trace.retainedAtomEmbedding b = pr.2 :=
        fun second => missing ⟨firstSurvives, second⟩
      simpa only [charge, ite_eq_right first] using
        (deleted_atom_iff_not_retained trace pr.2).mpr secondAbsent
  have charge_injective : (lost : Set _).InjOn charge := by
    intro pr member other otherMember equal
    by_contra different
    have disjoint := apart pr (Finset.mem_filter.mp member).1 other
      (Finset.mem_filter.mp otherMember).1 different
    have otherOwner : charge pr ∈ ({other.1, other.2} : Finset source.incidence.Atom) := by
      rw [equal]
      exact charge_owner other
    exact Finset.disjoint_left.mp disjoint (charge_owner pr) otherOwner
  have lostBound := Finset.card_le_card_of_injOn charge maps charge_injective
  have partition : kept.card + lost.card = family.card :=
    Finset.card_filter_add_card_filter_not survives
  rw [deleted_atom_card trace] at lostBound
  refine ⟨?_, ?_⟩
  · rw [cardinal]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · omega

namespace Proposition97Qualified

variable {source : InitialGainMolecule} {family : Family} {d : ℕ}

/-- Read the original non-NONE E witness at its existing word's SAME prefix
and SAME literal leaf restriction. The actual deleted sites pay each lost
disjoint pair at most once; all retained pairs have native uniform ports
and primitive relation. This is not a claim that all kE pairs survive. -/
theorem q97_actual_primitive_port_word_retained_original_family
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source family d D.eps)
    (constants : CombinationConstants) (word : Word source d) (old : Leaf word)
    (code : Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants)))) :
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let witness := q97PrimitivePortWitnessAt source.molecule.data k code
    let leaf : Leaf (primitivePortWord input D constants word) :=
      ⟨.split code.castSucc old.1, old.2⟩
    let trace := word.trace old.1
    let support := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
      (input.support ∩ originalCell input (primitivePortWord input D constants word) leaf)
    let native := q97PrimitivePortRetainedOriginalFamily trace witness
    (q97ActualPrefixDeletedAtoms trace).card = trace.stepCount ∧
    (∀ atom : source.molecule.data.incidence.Atom,
      atom ∈ q97ActualPrefixDeletedAtoms trace ↔
        ¬ ∃ finalAtom : (word.target old.1).incidence.Atom,
          trace.retainedAtomEmbedding finalAtom = atom) ∧
    native.card ≤ k ∧ k ≤ native.card + trace.stepCount ∧
    trace.stateTransport '' support =
      (goodnessContext input (primitivePortWord input D constants word) leaf).restriction ∧
    (∀ pr ∈ native,
      (∃ i : Fin k,
        trace.retainedAtomEmbedding pr.1 = source.molecule.data.incidence.portAtom (witness.val i).1 ∧
          trace.retainedAtomEmbedding pr.2 = source.molecule.data.incidence.portAtom (witness.val i).2) ∧
      (word.target old.1).incidence.ActualUniformStrongPairPorts
        (q1218_actual_prefix_splittingData trace D)
        (goodnessContext input (primitivePortWord input D constants word) leaf).restriction pr.1 pr.2 ∧
      (word.target old.1).incidence.PrimitivePair (word.target old.1).layers pr.1 pr.2) ∧
    (∀ pr ∈ native, ∀ other ∈ native, pr ≠ other →
      Disjoint ({pr.1, pr.2} : Finset (word.target old.1).incidence.Atom) {other.1, other.2}) ∧
    (∀ layer : AtomLayer source.molecule.data.layers.bounds, ∀ pr ∈ native,
      source.molecule.data.layers.atomLayer (trace.retainedAtomEmbedding pr.1) = layer →
        (word.target old.1).layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer ∧
          (word.target old.1).layers.atomLayer pr.2 = AtomLayer.cast trace.bounds_eq layer) ∧
    (∑ layer : AtomLayer (word.target old.1).layers.bounds,
      (native.filter fun pr => (word.target old.1).layers.atomLayer pr.1 = layer).card) = native.card := by
  intro k witness leaf trace support native
  obtain ⟨cardinal, recorded, uniform, apart, _layers, _total⟩ :=
    q97_actual_primitive_port_word_original_owner_family D input constants word old code
  have counts : native.card ≤ k ∧ k ≤ native.card + trace.stepCount := by
    have bound := retained_family_card_and_loss trace
      (q97PrimitivePortOriginalOwnerFamily source.molecule.data witness) apart
    change native.card ≤ (q97PrimitivePortOriginalOwnerFamily source.molecule.data witness).card ∧
      (q97PrimitivePortOriginalOwnerFamily source.molecule.data witness).card ≤
        native.card + trace.stepCount at bound
    have familyCard : (q97PrimitivePortOriginalOwnerFamily source.molecule.data witness).card = k :=
      cardinal
    rw [familyCard] at bound
    exact bound
  have restriction : trace.stateTransport '' support =
      (goodnessContext input (primitivePortWord input D constants word) leaf).restriction := by
    let nativeChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d)
      (trace.target_isFull input.full)
    ext state
    constructor
    · rintro ⟨physical, ⟨original, member, rfl⟩, rfl⟩
      refine ⟨stageMap trace input.full original, ⟨original, member, rfl⟩, ?_⟩
      change nativeChart (nativeChart.symm (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original))) = _
      exact nativeChart.apply_symm_apply _
    · rintro ⟨current, ⟨original, member, rfl⟩, rfl⟩
      refine ⟨definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original,
        ⟨original, member, rfl⟩, ?_⟩
      change trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original) =
          nativeChart (nativeChart.symm (trace.stateTransport
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original)))
      exact (nativeChart.apply_symm_apply _).symm
  have regular : ∀ state ∈ support, ∀ atom,
      state ∈ (input.presentations atom).definition73RegularContactStateSet D.eps := by
    rintro _ ⟨original, member, rfl⟩ atom
    exact member.1.2 atom
  have selected : ∀ pr ∈ native,
      (trace.retainedAtomEmbedding pr.1, trace.retainedAtomEmbedding pr.2) ∈
        q97PrimitivePortOriginalOwnerFamily source.molecule.data witness := by
    intro pr member
    exact (Finset.mem_filter.mp member).2
  refine ⟨deleted_atom_card trace, deleted_atom_iff_not_retained trace, counts.1, counts.2,
    restriction, ?_, ?_, ?_, ?_⟩
  · intro pr member
    have original := selected pr member
    obtain ⟨i, equal⟩ := recorded _ original
    have nativeGeometry := q97_prefix_uniform_strong_primitive_pair_preservation trace input.full
      D input.presentations support regular pr.1 pr.2 (uniform _ original)
    rw [restriction] at nativeGeometry
    exact ⟨⟨i, congrArg Prod.fst equal, congrArg Prod.snd equal⟩,
      nativeGeometry.1, nativeGeometry.2⟩
  · intro pr member other otherMember different
    apply Finset.disjoint_left.mpr
    intro atom first second
    have differentOriginal :
        (trace.retainedAtomEmbedding pr.1, trace.retainedAtomEmbedding pr.2) ≠
          (trace.retainedAtomEmbedding other.1, trace.retainedAtomEmbedding other.2) := by
      intro equal
      exact different (Prod.ext
        (trace.retainedAtomEmbedding.injective (congrArg Prod.fst equal))
        (trace.retainedAtomEmbedding.injective (congrArg Prod.snd equal)))
    have sourceApart := apart _ (selected pr member) _ (selected other otherMember) differentOriginal
    have firstRead : trace.retainedAtomEmbedding atom ∈
        ({trace.retainedAtomEmbedding pr.1, trace.retainedAtomEmbedding pr.2} :
          Finset source.molecule.data.incidence.Atom) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton,
        trace.retainedAtomEmbedding.injective.eq_iff] using first
    have secondRead : trace.retainedAtomEmbedding atom ∈
        ({trace.retainedAtomEmbedding other.1, trace.retainedAtomEmbedding other.2} :
          Finset source.molecule.data.incidence.Atom) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton,
        trace.retainedAtomEmbedding.injective.eq_iff] using second
    exact Finset.disjoint_left.mp sourceApart firstRead secondRead
  · intro layer pr member firstLayer
    obtain ⟨_bounds, read⟩ := trace.atomLayer_retainedAtomEmbedding
    have primitive := (uniform _ (selected pr member)).2
    have secondLayer := primitive.1.symm.trans firstLayer
    constructor
    · simpa only [firstLayer] using read pr.1
    · simpa only [secondLayer] using read pr.2
  · have partition := Finset.card_eq_sum_card_fiberwise
      (f := fun pr : (word.target old.1).incidence.Atom × (word.target old.1).incidence.Atom =>
        (word.target old.1).layers.atomLayer pr.1)
      (s := native) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa only using partition.symm

end Proposition97Qualified
end
end Boltzmann.HardSphere
