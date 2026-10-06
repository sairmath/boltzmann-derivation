module

public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite
public import Boltzmann.HardSphere.ExactDefinition320TErrorRootFiberFinite
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceCoherence
public import Boltzmann.Molecule.ODeletionSameAtomTargetIso
public import Boltzmann.Molecule.Section14RootedPortRigidity
public import Boltzmann.Molecule.Section14TErrorGeometry

/-!
# The original root-class and ordered-pair preimage of one O error class

The counted carrier is the actual Definition-5.11 one-root quotient together
with two ordered original edge identities. Support and certified creation are
existential predicates on that carrier. Neither creation certificates nor
their clock, cell, state or proof witnesses are counted.

At one fixed augmented O-atom, true deletion uniqueness recovers the source
root-label class and its two selected edges, up to exchanging the edges.
Rooted source rigidity removes the choice of original isomorphism. Choosing
one actual creation per member therefore gives an injection into the target
representative's original O-atoms times Fin 2.

This is the finite root-pair counting predecessor. It supplies no BODY,
ordered-contact or AL-prime coverage, no whole-Q integral comparison, no
orbit cancellation and no completed residual or logarithmic estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualContactOInsertionPreimage

open Classical Boltzmann.Molecule

noncomputable section

private structure RootedCreation (source target : LabeledMolecule) where
  creation : OCreation source.data target.data
  rootLabel_map : ∀ line, target.data.layers.IsRootLine line →
    target.labels line = source.labels (creation.lineEquiv line)

private def renameCreation {source target renamed : LabeledMolecule}
    (created : LabeledOCreation source target)
    (iso : LabeledMoleculeIso target renamed) : RootedCreation source renamed where
  creation := created.creation.precomposeSourceIso iso.dataIso
  rootLabel_map line isRoot := by
    let oldLine := iso.dataIso.incidenceIso.lineEquiv.symm line
    have oldRoot : target.data.layers.IsRootLine oldLine :=
      (iso.dataIso.isRootLine_iff oldLine).mp (by
        simpa only [oldLine, Equiv.apply_symm_apply] using isRoot)
    have rootRead := iso.rootLabel_map oldLine oldRoot
    have labels : renamed.labels line = target.labels oldLine := by
      simpa only [oldLine, Equiv.apply_symm_apply] using rootRead
    exact labels.trans (created.label_map oldLine)

private theorem rootedCreation_pair_readback
    {firstSource secondSource target : LabeledMolecule}
    (first : RootedCreation firstSource target)
    (second : RootedCreation secondSource target)
    (sameAtom : first.creation.site.atom = second.creation.site.atom) :
    ∃ iso : LabeledMoleculeIso firstSource secondSource,
      (iso.dataIso.incidenceIso.edgeEquiv first.creation.firstReplacement =
          second.creation.firstReplacement ∧
        iso.dataIso.incidenceIso.edgeEquiv first.creation.secondReplacement =
          second.creation.secondReplacement) ∨
      (iso.dataIso.incidenceIso.edgeEquiv first.creation.firstReplacement =
          second.creation.secondReplacement ∧
        iso.dataIso.incidenceIso.edgeEquiv first.creation.secondReplacement =
          second.creation.firstReplacement) := by
  let dataIso := first.creation.sameAtomTargetIso second.creation sameAtom
  let iso : LabeledMoleculeIso firstSource secondSource := {
    dataIso := dataIso
    rootLabel_map := by
      intro line isRoot
      let original := first.creation.lineEquiv.symm line
      have originalRoot : target.data.layers.IsRootLine original :=
        (first.creation.isRootLine_iff original).mpr (by
          simpa only [original, Equiv.apply_symm_apply] using isRoot)
      have lineRead := first.creation.sameAtomTargetIso_lineEquiv_map
        second.creation sameAtom original
      have mappedLine : dataIso.incidenceIso.lineEquiv line =
          second.creation.lineEquiv original := by
        simpa only [dataIso, original, Equiv.apply_symm_apply] using lineRead
      calc
        secondSource.labels (dataIso.incidenceIso.lineEquiv line) =
            secondSource.labels (second.creation.lineEquiv original) :=
          congrArg secondSource.labels mappedLine
        _ = target.labels original := (second.rootLabel_map original originalRoot).symm
        _ = firstSource.labels line := by
          simpa only [original, Equiv.apply_symm_apply] using
            first.rootLabel_map original originalRoot
  }
  refine ⟨iso, ?_⟩
  rcases first.creation.site.eq_or_eq_swap_of_atom_eq
    target.wellFormed.linePathWellFormed second.creation.site sameAtom with aligned | swapped
  · left
    constructor
    · calc
        iso.dataIso.incidenceIso.edgeEquiv first.creation.firstReplacement =
            dataIso.incidenceIso.edgeEquiv
              (first.creation.edgeMap first.creation.site.first.lower) := by
          rw [first.creation.edgeMap_first_lower]
        _ = second.creation.edgeMap first.creation.site.first.lower :=
          first.creation.sameAtomTargetIso_edgeEquiv_map second.creation sameAtom _
        _ = second.creation.firstReplacement := by
          rw [aligned]
          exact second.creation.edgeMap_first_lower
    · calc
        iso.dataIso.incidenceIso.edgeEquiv first.creation.secondReplacement =
            dataIso.incidenceIso.edgeEquiv
              (first.creation.edgeMap first.creation.site.second.lower) := by
          rw [first.creation.edgeMap_second_lower]
        _ = second.creation.edgeMap first.creation.site.second.lower :=
          first.creation.sameAtomTargetIso_edgeEquiv_map second.creation sameAtom _
        _ = second.creation.secondReplacement := by
          rw [aligned]
          exact second.creation.edgeMap_second_lower
  · right
    constructor
    · calc
        iso.dataIso.incidenceIso.edgeEquiv first.creation.firstReplacement =
            dataIso.incidenceIso.edgeEquiv
              (first.creation.edgeMap first.creation.site.first.lower) := by
          rw [first.creation.edgeMap_first_lower]
        _ = second.creation.edgeMap first.creation.site.first.lower :=
          first.creation.sameAtomTargetIso_edgeEquiv_map second.creation sameAtom _
        _ = second.creation.secondReplacement := by
          rw [swapped]
          exact second.creation.edgeMap_second_lower
    · calc
        iso.dataIso.incidenceIso.edgeEquiv first.creation.secondReplacement =
            dataIso.incidenceIso.edgeEquiv
              (first.creation.edgeMap first.creation.site.second.lower) := by
          rw [first.creation.edgeMap_second_lower]
        _ = second.creation.edgeMap first.creation.site.second.lower :=
          first.creation.sameAtomTargetIso_edgeEquiv_map second.creation sameAtom _
        _ = second.creation.firstReplacement := by
          rw [swapped]
          exact second.creation.edgeMap_first_lower

/-- A true root-label isomorphism of augmented targets, and equality of the
transported inserted O-atom, recover the source root-label isomorphism and
the two original ordered edge identities, up to exchanging the slots.
Nonroot labels need not agree between the two augmented representatives. -/
theorem source_pair_readback
    {firstSource secondSource firstTarget secondTarget : LabeledMolecule}
    (first : LabeledOCreation firstSource firstTarget)
    (second : LabeledOCreation secondSource secondTarget)
    (targetIso : LabeledMoleculeIso firstTarget secondTarget)
    (sameAtom : targetIso.dataIso.incidenceIso.atomEquiv first.creation.site.atom =
      second.creation.site.atom) :
    ∃ iso : LabeledMoleculeIso firstSource secondSource,
      (iso.dataIso.incidenceIso.edgeEquiv first.creation.firstReplacement =
          second.creation.firstReplacement ∧
        iso.dataIso.incidenceIso.edgeEquiv first.creation.secondReplacement =
          second.creation.secondReplacement) ∨
      (iso.dataIso.incidenceIso.edgeEquiv first.creation.firstReplacement =
          second.creation.secondReplacement ∧
        iso.dataIso.incidenceIso.edgeEquiv first.creation.secondReplacement =
          second.creation.firstReplacement) := by
  let renamed := renameCreation first targetIso
  let unchanged := renameCreation second (LabeledMoleculeIso.refl secondTarget)
  have same : renamed.creation.site.atom = unchanged.creation.site.atom := by
    exact sameAtom
  exact rootedCreation_pair_readback renamed unchanged same

/-- One actual original Definition-5.11 root class and two ordered old edge
identities on its selected representative. This contains no creation data. -/
abbrev OriginalRootPair (parameters : Definition57Parameters) (ell : ℕ) :=
  Σ cls : Definition511T parameters ell,
    (Quotient.out cls).1.data.incidence.Edge × (Quotient.out cls).1.data.incidence.Edge

private abbrev original (parameters : Definition57Parameters) (ell : ℕ)
    (pair : OriginalRootPair parameters ell) : LabeledMolecule :=
  (Quotient.out pair.1).1

private theorem original_isExactT
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (pair : OriginalRootPair parameters ell)
    (supported : (original parameters ell pair).data.IsFull ∧
      (original parameters ell pair).data.incidence.linkCount = 0) :
    MoleculeData.ExactIsTRepresentative earlier (original parameters ell pair) :=
  (definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
    parameters ell earlier agreement _).mp ⟨(Quotient.out pair.1).2, supported.2⟩

/-- The fiber predicate retains genuine exact T production and one actual
label-preserving O-creation into this error class. Certificates and support
proofs occur only existentially, so they do not enlarge the counted carrier. -/
def OriginalRootPairCreates
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (errorClass : ExactDefinition320TError earlier)
    (pair : OriginalRootPair parameters ell) : Prop :=
  ∃ (supported : (original parameters ell pair).data.IsFull ∧
      (original parameters ell pair).data.incidence.linkCount = 0)
    (target : LabeledMolecule) (created : LabeledOCreation (original parameters ell pair) target),
    created.creation.firstReplacement = pair.2.1 ∧
    created.creation.secondReplacement = pair.2.2 ∧
    ExactDefinition320TError.mk
      ⟨original parameters ell pair, original_isExactT agreement pair supported, created⟩ = errorClass

private abbrev Fiber
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (errorClass : ExactDefinition320TError earlier) :=
  {pair : OriginalRootPair parameters ell // OriginalRootPairCreates agreement errorClass pair}

private instance {parameters : Definition57Parameters} {ell : ℕ} :
    Finite (OriginalRootPair parameters ell) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  infer_instance

private structure FiberWitness
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier)
    (pair : OriginalRootPair parameters ell) where
  sourceIsT : MoleculeData.ExactIsTRepresentative earlier (original parameters ell pair)
  target : LabeledMolecule
  created : LabeledOCreation (original parameters ell pair) target
  firstRead : created.creation.firstReplacement = pair.2.1
  secondRead : created.creation.secondReplacement = pair.2.2
  targetIso : LabeledMoleculeIso target (Quotient.out errorClass).1

private theorem fiberWitness_nonempty
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (pair : Fiber agreement errorClass) :
    Nonempty (FiberWitness errorClass pair.1) := by
  rcases pair.2 with ⟨supported, target, created, firstRead, secondRead, sameClass⟩
  let generation : ExactDefinition320TErrorGeneration earlier target :=
    ⟨original parameters ell pair.1, original_isExactT agreement pair.1 supported, created⟩
  have representatives :
      Quotient.mk (representativeSetoid (MoleculeData.ExactIsTErrorRepresentative earlier))
          ⟨target, ⟨generation⟩⟩ =
        Quotient.mk _ (Quotient.out errorClass) :=
    sameClass.trans (Quotient.out_eq errorClass).symm
  obtain ⟨iso⟩ :=
    (Quotient.exact representatives : LabeledMoleculeEquivalent target (Quotient.out errorClass).1)
  exact ⟨⟨original_isExactT agreement pair.1 supported, target, created,
    firstRead, secondRead, iso⟩⟩

private def fiberWitness
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (pair : Fiber agreement errorClass) : FiberWitness errorClass pair.1 :=
  Classical.choice (fiberWitness_nonempty pair)

private abbrev OAtom (M : LabeledMolecule) :=
  {atom : M.data.incidence.Atom // atom ∈ M.data.incidence.overlapAtoms}

private def insertedAtom
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (pair : Fiber agreement errorClass) : OAtom (Quotient.out errorClass).1 := by
  let witness := fiberWitness pair
  refine ⟨witness.targetIso.dataIso.incidenceIso.atomEquiv witness.created.creation.site.atom, ?_⟩
  rw [RawIncidence.mem_overlapAtoms,
    witness.targetIso.dataIso.incidenceIso.atomKind_map]
  exact witness.created.insertedAtom_isO

private def swapPair {parameters : Definition57Parameters} {ell : ℕ}
    (pair : OriginalRootPair parameters ell) : OriginalRootPair parameters ell :=
  ⟨pair.1, pair.2.swap⟩

private theorem rooted_edge_fixed {M : LabeledMolecule}
    (iso : LabeledMoleculeIso M M)
    (root : M.data.incidence.Line) (isRoot : M.data.layers.IsRootLine root)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M root = definition57ExactComponentOfLine M line)
    (edge : M.data.incidence.Edge) : iso.dataIso.incidenceIso.edgeEquiv edge = edge :=
  M.wellFormed.linePathWellFormed.edgePosition_injective_of_same_line
    ((iso.dataIso.incidenceIso.lineOfEdge_map edge).trans
      (iso.section14_rooted_line_fixed root isRoot connected _))
    (iso.dataIso.incidenceIso.edgePosition_map M.wellFormed.linePathWellFormed
      M.wellFormed.linePathWellFormed edge)

private theorem originalPair_readback
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters} {target : LabeledMolecule}
    (first second : OriginalRootPair parameters ell)
    (sourceIsT : MoleculeData.ExactIsTRepresentative earlier (original parameters ell first))
    (firstCreation : RootedCreation (original parameters ell first) target)
    (secondCreation : RootedCreation (original parameters ell second) target)
    (firstRead : firstCreation.creation.firstReplacement = first.2.1)
    (firstRead' : firstCreation.creation.secondReplacement = first.2.2)
    (secondRead : secondCreation.creation.firstReplacement = second.2.1)
    (secondRead' : secondCreation.creation.secondReplacement = second.2.2)
    (sameAtom : firstCreation.creation.site.atom = secondCreation.creation.site.atom) :
    first = second ∨ first = swapPair second := by
  obtain ⟨iso, pairRead⟩ := rootedCreation_pair_readback firstCreation secondCreation sameAtom
  have classes : first.1 = second.1 := by
    have representatives := (definition511FClass_eq_iff parameters ell 1
      (Quotient.out first.1) (Quotient.out second.1)).mpr
        (show LabeledMoleculeEquivalent (original parameters ell first)
          (original parameters ell second) from ⟨iso⟩)
    exact (Quotient.out_eq first.1).symm.trans
      (representatives.trans (Quotient.out_eq second.1))
  rcases first with ⟨firstClass, firstPair⟩
  rcases second with ⟨secondClass, secondPair⟩
  change firstClass = secondClass at classes
  subst secondClass
  let M := (Quotient.out firstClass).1
  have uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M := sourceIsT.2.2.2.1
  have connected := section14_exact_T_connected sourceIsT
  have edgeFixed (edge : M.data.incidence.Edge) :
      iso.dataIso.incidenceIso.edgeEquiv edge = edge :=
    rooted_edge_fixed iso (M.section14RootLine uniqueRoot)
      (M.section14RootLine_isRoot uniqueRoot) connected edge
  rcases pairRead with aligned | swapped
  · left
    apply congrArg (Sigma.mk firstClass)
    apply Prod.ext
    · have read := aligned.1
      rw [firstRead, secondRead, edgeFixed] at read
      exact read
    · have read := aligned.2
      rw [firstRead', secondRead', edgeFixed] at read
      exact read
  · right
    apply congrArg (Sigma.mk firstClass)
    apply Prod.ext
    · have read := swapped.1
      rw [firstRead, secondRead', edgeFixed] at read
      exact read
    · have read := swapped.2
      rw [firstRead', secondRead, edgeFixed] at read
      exact read

private theorem fiberPair_readback
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (first second : Fiber agreement errorClass)
    (sameAtom : insertedAtom first = insertedAtom second) :
    first.1 = second.1 ∨ first.1 = swapPair second.1 := by
  let firstWitness := fiberWitness first
  let secondWitness := fiberWitness second
  let firstCreation := renameCreation firstWitness.created firstWitness.targetIso
  let secondCreation := renameCreation secondWitness.created secondWitness.targetIso
  have atomRead : firstCreation.creation.site.atom = secondCreation.creation.site.atom :=
    congrArg Subtype.val sameAtom
  exact originalPair_readback first.1 second.1 firstWitness.sourceIsT
    firstCreation secondCreation firstWitness.firstRead firstWitness.secondRead
    secondWitness.firstRead secondWitness.secondRead atomRead

private def atomCenter
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (atom : OAtom (Quotient.out errorClass).1)
    (existsPair : ∃ pair : Fiber agreement errorClass, insertedAtom pair = atom) :
    Fiber agreement errorClass := Classical.choose existsPair

private def centeredPair
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (pair : Fiber agreement errorClass) : Fiber agreement errorClass :=
  atomCenter (insertedAtom pair) ⟨pair, rfl⟩

private theorem centeredPair_atom
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (pair : Fiber agreement errorClass) :
    insertedAtom (centeredPair pair) = insertedAtom pair :=
  Classical.choose_spec (show ∃ other : Fiber agreement errorClass,
    insertedAtom other = insertedAtom pair from ⟨pair, rfl⟩)

private theorem centeredPair_eq
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    {first second : Fiber agreement errorClass}
    (sameAtom : insertedAtom first = insertedAtom second) :
    centeredPair first = centeredPair second := by
  unfold centeredPair
  simp only [sameAtom]

private def sideCode
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (pair : Fiber agreement errorClass) : Fin 2 :=
  if pair.1 = (centeredPair pair).1 then 0 else 1

private theorem sideCode_zero_iff
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (pair : Fiber agreement errorClass) :
    sideCode pair = 0 ↔ pair.1 = (centeredPair pair).1 := by
  by_cases same : pair.1 = (centeredPair pair).1 <;> simp [sideCode, same]

private def fiberCode
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier}
    (pair : Fiber agreement errorClass) : OAtom (Quotient.out errorClass).1 × Fin 2 :=
  (insertedAtom pair, sideCode pair)

private theorem fiberCode_injective
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    {agreement : Definition57320ExactTParameterAgreement parameters ell earlier}
    {errorClass : ExactDefinition320TError earlier} :
    Function.Injective (fiberCode (agreement := agreement) (errorClass := errorClass)) := by
  intro first second sameCode
  have sameAtom : insertedAtom first = insertedAtom second := congrArg Prod.fst sameCode
  have sameSide : sideCode first = sideCode second := congrArg Prod.snd sameCode
  have sameCenter := centeredPair_eq sameAtom
  apply Subtype.ext
  by_cases firstAligned : first.1 = (centeredPair first).1
  · have firstZero := (sideCode_zero_iff first).mpr firstAligned
    have secondAligned := (sideCode_zero_iff second).mp (sameSide.symm.trans firstZero)
    exact firstAligned.trans ((congrArg Subtype.val sameCenter).trans secondAligned.symm)
  · have secondNotAligned : second.1 ≠ (centeredPair second).1 := by
      intro secondAligned
      have secondZero := (sideCode_zero_iff second).mpr secondAligned
      exact firstAligned ((sideCode_zero_iff first).mp (sameSide.trans secondZero))
    have firstSwapped := (fiberPair_readback first (centeredPair first)
      (centeredPair_atom first).symm).resolve_left firstAligned
    have secondSwapped := (fiberPair_readback second (centeredPair second)
      (centeredPair_atom second).symm).resolve_left secondNotAligned
    exact firstSwapped.trans ((congrArg
      (fun center : Fiber agreement errorClass => swapPair center.1) sameCenter).trans
      secondSwapped.symm)

/-- The actual original root-class/ordered-edge-pair fiber has at most two
members for each original O-atom of the selected target representative.
No generating certificate or permutation slot is counted. -/
theorem originalRootPairFiber_card_le_overlapAtoms
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (errorClass : ExactDefinition320TError earlier) :
    Nat.card {pair : OriginalRootPair parameters ell //
      OriginalRootPairCreates agreement errorClass pair} ≤
      2 * (Quotient.out errorClass).1.data.incidence.overlapAtoms.card := by
  letI : Fintype (Fiber agreement errorClass) := Fintype.ofFinite _
  have bound := Fintype.card_le_of_injective
    (fiberCode (agreement := agreement) (errorClass := errorClass)) fiberCode_injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    OAtom, Fintype.card_coe, Nat.mul_comm] using bound

/-- The preceding literal target O-atom bound is controlled by the original
exact T atom cap plus the single genuinely inserted atom. -/
theorem originalRootPairFiber_card_le_caps
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (errorClass : ExactDefinition320TError earlier) :
    Nat.card {pair : OriginalRootPair parameters ell //
      OriginalRootPairCreates agreement errorClass pair} ≤
      2 * (earlier.exactTAtomBound + 1) := by
  have atomCap := (Quotient.out errorClass).2.atomCount_le
  have overlapCap : (Quotient.out errorClass).1.data.incidence.overlapAtoms.card ≤
      (Quotient.out errorClass).1.data.incidence.atomCount := by
    calc
      _ ≤ Fintype.card (Quotient.out errorClass).1.data.incidence.Atom := Finset.card_le_univ _
      _ = _ := Identity.card
  exact (originalRootPairFiber_card_le_overlapAtoms agreement errorClass).trans
    (Nat.mul_le_mul_left 2 (overlapCap.trans atomCap))

end

end Boltzmann.HardSphere.Section14ActualContactOInsertionPreimage
