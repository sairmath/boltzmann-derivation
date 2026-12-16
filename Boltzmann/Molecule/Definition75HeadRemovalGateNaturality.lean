module

public import Boltzmann.Molecule.Definition75SmallestAtomStructuralBridge
public import Boltzmann.Molecule.ODeletionAtomLineTransport
public import Boltzmann.Molecule.Definition73ODeletionAssembledTrajectory
public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.TrajectoryPieceTransport

/-!
# The existing collision gate after actual smallest-atom removal

Locked source: arXiv:2408.07818v3, complete Definition 3.17 and Footnote 6,
and Proposition 7.5, proof part 3, printed pages 65--67, especially the
continuation step following (7.16). The target is the EXISTING canonical
smallest-atom deletion target, obtained by retagging only the removed atom
before certified O-surgery. Every retained original kind stays unchanged.

Completing the removed head and a literal inverse image of target completed
atoms gives exactly the target's existing next-collision gate. The proof
derives retained strict ancestor-path equivalence, hence the complete proper
descendant test, and transports actual physical pair incidence through the
stored line equivalence and its finite-particle-count cast. No atom, pair,
descendant, or label alignment is assumed. Completed sets may be arbitrary;
the result also includes the empty target.

This is a structural identity of the EXISTING `MoleculePrescribedGate`, not
an oracle or a new governing predicate. For the physical C-prescription it
applies on the C-molecule. It does NOT replace a mixed molecule's prescribed
gate by its raw source gate: Definition 3.17 still delegates that prescription
to an all-O-deleted target. No trajectory continuation, first-band convention,
oracle acceptance, physical-indicator identity, or integral theorem is claimed.
Fullness is precisely the field of the existing removal input used in P7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition75SmallestAtomRemovalInput

open Classical Boltzmann.HardSphere

noncomputable section

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

private theorem not_precedes_current (atom : source.incidence.Atom) :
    ¬ source.incidence.Precedes atom input.currentAtom := by
  intro precedes
  have less := input.schedule.indexOf_lt_of_precedes precedes
  change (input.schedule.indexOf atom).1 <
    (input.schedule.indexOf input.currentAtom).1 at less
  have impossible : (input.schedule.indexOf atom).1 < 0 := by
    simpa only [currentAtom, RawIncidence.Definition73AtomLinearization.indexOf_atomAt,
      input.index_zero] using less
  omega

private theorem retainedParent_map
    (parent child : {atom : source.incidence.Atom // atom ≠ input.currentAtom})
    (related : source.incidence.Parent parent.1 child.1) :
    input.deletionTarget.incidence.Parent
      (input.retainedAtomEquiv parent) (input.retainedAtomEquiv child) := by
  obtain ⟨edge, _bond, bottom, top⟩ := related
  have targetBottom := input.deletion.edgeAtAtomOnSide_map parent.1
    (input.retainedAtom parent.1 parent.2).2
    (show input.retaggedSource.incidence.EdgeAtAtomOnSide parent.1 .bottom edge from bottom)
  have targetTop := input.deletion.edgeAtAtomOnSide_map child.1
    (input.retainedAtom child.1 child.2).2
    (show input.retaggedSource.incidence.EdgeAtAtomOnSide child.1 .top edge from top)
  change input.deletionTarget.incidence.EdgeAtAtomOnSide
    (input.retainedAtomEquiv parent) .bottom (input.deletion.edgeMap edge) at targetBottom
  change input.deletionTarget.incidence.EdgeAtAtomOnSide
    (input.retainedAtomEquiv child) .top (input.deletion.edgeMap edge) at targetTop
  exact ⟨input.deletion.edgeMap edge,
    input.deletionTarget_wellFormed.linePathWellFormed
      |>.edgeForm_eq_bond_of_bottom_top_incidence targetBottom targetTop,
    targetBottom, targetTop⟩

private theorem retainedPrecedes_map
    {lower upper : source.incidence.Atom}
    (precedes : source.incidence.Precedes lower upper) :
    ∀ (lowerNe : lower ≠ input.currentAtom) (upperNe : upper ≠ input.currentAtom),
      input.deletionTarget.incidence.Precedes
        (input.retainedAtomEquiv ⟨lower, lowerNe⟩)
        (input.retainedAtomEquiv ⟨upper, upperNe⟩) := by
  change Relation.TransGen source.incidence.Parent upper lower at precedes
  induction precedes using Relation.TransGen.trans_induction_on with
  | @single upper lower related =>
      intro lowerNe upperNe
      exact Relation.TransGen.single
        (retainedParent_map input ⟨upper, upperNe⟩ ⟨lower, lowerNe⟩ related)
  | @trans upper middle lower first second ihFirst ihSecond =>
      intro lowerNe upperNe
      have middleNe : middle ≠ input.currentAtom := by
        intro equal
        apply not_precedes_current input lower
        change Relation.TransGen source.incidence.Parent input.currentAtom lower
        simpa only [equal] using second
      exact RawIncidence.Precedes.trans input.deletionTarget.incidence
        (ihSecond lowerNe middleNe) (ihFirst middleNe upperNe)

/-- Retained strict descendant-before-ancestor order is preserved AND
reflected by the actual canonical head-removal atom equivalence. No path
between retained atoms can pass through the schedule's zero-index head. -/
theorem deletionTarget_precedes_retainedAtomEquiv_iff
    (lower upper : {atom : source.incidence.Atom // atom ≠ input.currentAtom}) :
    input.deletionTarget.incidence.Precedes
        (input.retainedAtomEquiv lower) (input.retainedAtomEquiv upper) ↔
      source.incidence.Precedes lower.1 upper.1 := by
  constructor
  · intro precedes
    simpa only [Equiv.symm_apply_apply] using
      input.deletionTarget_precedes_reflects precedes
  · intro precedes
    exact retainedPrecedes_map input precedes lower.2 upper.2

private theorem retainedProperDescendants_mem_iff
    (lower upper : {atom : source.incidence.Atom // atom ≠ input.currentAtom}) :
    input.retainedAtomEquiv lower ∈
        properDescendantsOf input.deletionTarget (input.retainedAtomEquiv upper) ↔
      lower.1 ∈ properDescendantsOf source upper.1 := by
  have equalIff : input.retainedAtomEquiv lower = input.retainedAtomEquiv upper ↔
      lower.1 = upper.1 :=
    ⟨fun equal => congrArg Subtype.val (input.retainedAtomEquiv.injective equal),
      fun equal => congrArg input.retainedAtomEquiv (Subtype.ext equal)⟩
  simp only [mem_properDescendantsOf, RawIncidence.isDescendant_iff_eq_or_precedes]
  exact and_congr (not_congr equalIff)
    (or_congr equalIff (input.deletionTarget_precedes_retainedAtomEquiv_iff lower upper))

private theorem retained_mem_completed_iff
    (completed : AtomSubmolecule input.deletionTarget)
    (atom : {atom : source.incidence.Atom // atom ≠ input.currentAtom}) :
    atom.1 ∈ insert input.currentAtom
        (completed.image fun current => (input.retainedAtomEquiv.symm current).1) ↔
      input.retainedAtomEquiv atom ∈ completed := by
  constructor
  · intro member
    rcases Finset.mem_insert.mp member with equal | member
    · exact (atom.2 equal).elim
    · obtain ⟨targetAtom, targetMember, equal⟩ := Finset.mem_image.mp member
      have targetEqual : targetAtom = input.retainedAtomEquiv atom := by
        apply input.retainedAtomEquiv.symm.injective
        apply Subtype.ext
        simpa only [Equiv.symm_apply_apply] using equal
      simpa only [targetEqual] using targetMember
  · intro member
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨input.retainedAtomEquiv atom, member, by
      simp only [Equiv.symm_apply_apply]⟩

private theorem retained_enabled_iff
    (completed : AtomSubmolecule input.deletionTarget)
    (atom : {atom : source.incidence.Atom // atom ≠ input.currentAtom}) :
    IsEnabledNextCollisionAtom source
        (insert input.currentAtom
          (completed.image fun current => (input.retainedAtomEquiv.symm current).1)) atom.1 ↔
      IsEnabledNextCollisionAtom input.deletionTarget completed
        (input.retainedAtomEquiv atom) := by
  have kind := input.deletionTarget_atomKind_targetAtomOfRetained atom.1 atom.2
  change input.deletionTarget.incidence.atomKind (input.retainedAtomEquiv atom) =
    source.incidence.atomKind atom.1 at kind
  constructor
  · rintro ⟨isC, notCompleted, descendants⟩
    refine ⟨kind.trans isC, ?_, ?_⟩
    · exact fun member => notCompleted
        ((retained_mem_completed_iff input completed atom).mpr member)
    · intro targetChild member
      let child := input.retainedAtomEquiv.symm targetChild
      have childMember : child.1 ∈ properDescendantsOf source atom.1 := by
        apply (retainedProperDescendants_mem_iff input child atom).mp
        simpa only [child, Equiv.apply_symm_apply] using member
      have liftedMember := (retained_mem_completed_iff input completed child).mp
        (descendants childMember)
      simpa only [child, Equiv.apply_symm_apply] using liftedMember
  · rintro ⟨isC, notCompleted, descendants⟩
    refine ⟨kind.symm.trans isC, ?_, ?_⟩
    · exact fun member => notCompleted
        ((retained_mem_completed_iff input completed atom).mp member)
    · intro child member
      by_cases equal : child = input.currentAtom
      · exact Finset.mem_insert.mpr (Or.inl equal)
      · let retainedChild : {current : source.incidence.Atom //
            current ≠ input.currentAtom} := ⟨child, equal⟩
        have targetMember := (retainedProperDescendants_mem_iff input retainedChild atom).mpr
          member
        exact (retained_mem_completed_iff input completed retainedChild).mpr
          (descendants targetMember)

private theorem retained_pair_iff
    (labels : NormalizedLineLabeling source.incidence)
    (pair : DistinctParticlePair source.incidence.lineCount)
    (atom : {atom : source.incidence.Atom // atom ≠ input.currentAtom}) :
    NormalizedParticlePairIntersectsAtAtom input.deletionTarget
        (input.deletion.definition73TransportNormalizedLineLabeling labels)
        (mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair)
        (input.retainedAtomEquiv atom) ↔
      NormalizedParticlePairIntersectsAtAtom source labels pair atom.1 := by
  let rename : Fin source.incidence.lineCount ≃
      Fin input.deletionTarget.incidence.lineCount :=
    finCongr (show source.incidence.lineCount =
      input.deletionTarget.incidence.lineCount from input.deletion.lineCount_eq)
  change NormalizedParticlePairIntersectsAtAtom input.deletionTarget
      (input.deletion.definition73TransportNormalizedLineLabeling labels)
      (mapDistinctLabelPair rename pair) (input.retainedAtomEquiv atom) ↔
    NormalizedParticlePairIntersectsAtAtom source labels pair atom.1
  have labelReader (line : source.incidence.Line) :
      (input.deletion.definition73TransportNormalizedLineLabeling labels)
          (input.deletion.lineEquiv line) = rename (labels line) :=
    input.deletion.definition73TransportNormalizedLineLabeling_apply labels line
  have lineReader (line : source.incidence.Line) :
      input.deletionTarget.incidence.AtomOnLine (input.retainedAtomEquiv atom)
          (input.deletion.lineEquiv line) ↔
        source.incidence.AtomOnLine atom.1 line :=
    input.deletion.atomOnLine_atomEquiv_iff (input.retainedAtom atom.1 atom.2) line
  constructor
  · rintro ⟨first, second, pairReader, firstOn, secondOn⟩
    obtain ⟨first, rfl⟩ := input.deletion.lineEquiv.surjective first
    obtain ⟨second, rfl⟩ := input.deletion.lineEquiv.surjective second
    refine ⟨first, second, ?_, (lineReader first).mp firstOn,
      (lineReader second).mp secondOn⟩
    apply (sym2CongrEquiv rename).injective
    change Sym2.map rename pair.1 =
      Sym2.map rename
        (Sym2.mk (labels first) (labels second))
    simpa only [mapDistinctLabelPair, Sym2.map_mk,
      labelReader first, labelReader second] using pairReader
  · rintro ⟨first, second, pairReader, firstOn, secondOn⟩
    refine ⟨input.deletion.lineEquiv first, input.deletion.lineEquiv second, ?_,
      (lineReader first).mpr firstOn, (lineReader second).mpr secondOn⟩
    change Sym2.map rename pair.1 = _
    rw [pairReader, Sym2.map_mk, labelReader first, labelReader second]

/-- Once the actual removed head is completed, the EXISTING original gate
is exactly the EXISTING target gate on the literal retained completed set.
Both physical particle names use the canonical deletion's own line/count
maps. No closure, matching, oracle acceptance, or trajectory premise is added. -/
theorem moleculePrescribedGate_after_head_iff
    (labels : NormalizedLineLabeling source.incidence)
    (completed : AtomSubmolecule input.deletionTarget)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    MoleculePrescribedGate source labels
        (insert input.currentAtom
          (completed.image fun atom => (input.retainedAtomEquiv.symm atom).1)) pair ↔
      MoleculePrescribedGate input.deletionTarget
        (input.deletion.definition73TransportNormalizedLineLabeling labels)
        completed (mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair) := by
  constructor
  · rintro ⟨atom, enabled, incident⟩
    have retained : atom ≠ input.currentAtom := by
      intro equal
      exact enabled.2.1 (Finset.mem_insert.mpr (Or.inl equal))
    exact ⟨input.retainedAtomEquiv ⟨atom, retained⟩,
      (retained_enabled_iff input completed ⟨atom, retained⟩).mp enabled,
      (retained_pair_iff input labels pair ⟨atom, retained⟩).mpr incident⟩
  · rintro ⟨atom, enabled, incident⟩
    let original := input.retainedAtomEquiv.symm atom
    have enabled' : IsEnabledNextCollisionAtom input.deletionTarget completed
        (input.retainedAtomEquiv original) := by
      simpa only [original, Equiv.apply_symm_apply] using enabled
    have incident' : NormalizedParticlePairIntersectsAtAtom input.deletionTarget
        (input.deletion.definition73TransportNormalizedLineLabeling labels)
        (mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair)
        (input.retainedAtomEquiv original) := by
      simpa only [original, Equiv.apply_symm_apply] using incident
    exact ⟨original.1, (retained_enabled_iff input completed original).mpr enabled',
      (retained_pair_iff input labels pair original).mp incident'⟩

end

end Boltzmann.Molecule.Definition75SmallestAtomRemovalInput
