module

public import Boltzmann.Estimates.Prop97C12RecLargeSameSelectedOwnerWord
public import Boltzmann.Estimates.Prop1217OriginalPairFamilyActualFree

/-!
# The same original J1 in one native free carrier

Keep the original owner Word's selected J and its exact output cell. Partition
its literal J1 by original restricted-layer components, then read every fiber
through the one actual free output. The atom capacity follows from distinct,
disjoint endpoint pairs; it supplies no Choice2 gain or Gamma credit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Boltzmann.HardSphere.Proposition97Qualified
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

theorem c12_recLarge_same_owner_jOne_native_pair_fiber_ledger
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (Y : Finset N.data.incidence.Atom)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : originalD.eps = epsilon) :
    let F := generalCutOutputData N.data N.wellFormed Y true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed Y true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let decodePair := fun pr : F.incidence.Atom × F.incidence.Atom =>
      (decode pr.1, decode pr.2)
    let frame := c12RecLargeFrameWord source d N trace
    let old : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input frame old)
    let support : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) ''
        originalBase
    let gain := q1217ActualOutputGain N.data N.wellFormed Y (inheritedGain frame old) true
    let currentD := q1218_actual_prefix_splittingData trace originalD
    ∀ (actualT : F.incidence.proposition1217Tally)
      (tree : OperationTree F.incidence (Definition94Variables d F.incidence))
      (refined : tree.Branch),
    let output := refined.run ⟨q1217TallyComponents actualT, support⟩
    let outputCtx : GoodnessContext d F.incidence :=
      ⟨epsilon, output.restriction, F.links, F.layers⟩
    let bad := q1217FinalBadIndices F gain outputCtx output.molecule
    let originalCell := (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
      output.restriction
    ∀ J : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      J.card = bad.card →
      J.image pairAtoms = bad.image
        (fun i => (output.molecule[i.val]'i.isLt).atoms.image decode) →
      (∀ pr ∈ J, pr.1 ∈ Y ∧ pr.2 ∈ Y ∧
        N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        N.data.incidence.ActualUniformStrongPairPorts currentD originalCell pr.1 pr.2) →
      (∀ pr ∈ J, ∀ pr' ∈ J, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
    let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
    let targetOne := AtomLayer.cast trace.bounds_eq one
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt targetOne)
    let carrier := fun c : Component =>
      N.data.incidence.componentOfClass (N.data.layers.atomsAt targetOne) c
    ∃ (nativeJ1 : Finset (F.incidence.Atom × F.incidence.Atom))
      (selected : Finset Component)
      (fiber : Component → Finset (N.data.incidence.Atom × N.data.incidence.Atom))
      (nativeFiber : Component → Finset (F.incidence.Atom × F.incidence.Atom)),
      nativeJ1.image decodePair = J1 ∧ nativeJ1.card = J1.card ∧
      (∀ pr ∈ nativeJ1, ∀ pr' ∈ nativeJ1, pr ≠ pr' →
        Disjoint (pairAtoms pr) (pairAtoms pr')) ∧
      (∀ pr ∈ nativeJ1,
        N.data.layers.atomLayer (decode pr.1) = targetOne ∧
        N.data.layers.atomLayer (decode pr.2) = targetOne ∧
        N.data.incidence.PrimitivePair N.data.layers (decode pr.1) (decode pr.2) ∧
        N.data.incidence.ActualUniformStrongPairPorts currentD originalCell
          (decode pr.1) (decode pr.2)) ∧
      J1.card = ∑ c ∈ selected, (nativeFiber c).card ∧
      (∀ c ∈ selected,
        (fiber c).Nonempty ∧ fiber c ⊆ J1 ∧
        (∀ pr ∈ fiber c, pr.1 ∈ carrier c ∧ pr.2 ∈ carrier c) ∧
        (nativeFiber c).Nonempty ∧ nativeFiber c ⊆ nativeJ1 ∧
        (nativeFiber c).image decodePair = fiber c ∧
        (nativeFiber c).card = (fiber c).card ∧
        2 * (nativeFiber c).card ≤ (Y ∩ carrier c).card) ∧
      (∀ pr ∈ nativeJ1, ∃ c ∈ selected, pr ∈ nativeFiber c) ∧
      (∀ c c', c ≠ c' → Disjoint (nativeFiber c) (nativeFiber c'))
 := by
  classical
  intro F atoms decode decodePair frame old originalBase support gain currentD
    actualT tree refined output outputCtx bad originalCell J _ownerCard _ownerImage
    evidence apart J1 targetOne Component carrier
  have _epsilonReadback : originalD.eps = epsilon := epsilonRead
  have inside (pr : N.data.incidence.Atom × N.data.incidence.Atom)
      (member : pr ∈ J1) : pr.1 ∈ Y ∧ pr.2 ∈ Y := by
    have facts := evidence pr (Finset.mem_filter.mp member).1
    exact ⟨facts.1, facts.2.1⟩
  have atOne (pr : N.data.incidence.Atom × N.data.incidence.Atom)
      (member : pr ∈ J1) : N.data.layers.atomLayer pr.1 = targetOne := by
    apply Subtype.ext
    simpa only [targetOne, AtomLayer.val_cast] using (Finset.mem_filter.mp member).2
  have atOneSecond (pr : N.data.incidence.Atom × N.data.incidence.Atom)
      (member : pr ∈ J1) : N.data.layers.atomLayer pr.2 = targetOne :=
    (evidence pr (Finset.mem_filter.mp member).1).2.2.1.symm.trans (atOne pr member)
  have primitive (pr : N.data.incidence.Atom × N.data.incidence.Atom)
      (member : pr ∈ J1) : N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 :=
    (evidence pr (Finset.mem_filter.mp member).1).2.2.2.1
  have originalApart : ∀ pr ∈ J1, ∀ pr' ∈ J1, pr ≠ pr' →
      Disjoint (pairAtoms pr) (pairAtoms pr') := by
    intro pr member pr' member' different
    exact apart pr (Finset.mem_filter.mp member).1 pr'
      (Finset.mem_filter.mp member').1 different
  obtain ⟨selected, fiber, originalSum, owners, covers, fibersApart⟩ :=
    q1217_original_pair_family_components N.data N.wellFormed targetOne J1 atOne primitive
  obtain ⟨nativeJ1, nativeCard, nativeImage, nativeApart⟩ :=
    q1217_original_pair_family_actual_free N.data N.wellFormed Y J1 inside originalApart
  have decodeInjective : Function.Injective decode := by
    intro first second same
    exact atoms.injective (Subtype.ext same)
  have pairInjective : Function.Injective decodePair := by
    intro first second same
    apply Prod.ext
    · exact decodeInjective (congrArg Prod.fst same)
    · exact decodeInjective (congrArg Prod.snd same)
  have decodedMember (pr : F.incidence.Atom × F.incidence.Atom)
      (member : pr ∈ nativeJ1) : decodePair pr ∈ J1 := by
    rw [← nativeImage]
    exact Finset.mem_image_of_mem decodePair member
  let nativeFiber : Component → Finset (F.incidence.Atom × F.incidence.Atom) :=
    fun c => nativeJ1.filter (fun pr => decodePair pr ∈ fiber c)
  have fiberImage (c : Component) (selectedMember : c ∈ selected) :
      (nativeFiber c).image decodePair = fiber c := by
    ext pr
    constructor
    · intro member
      obtain ⟨native, inFiber, same⟩ := Finset.mem_image.mp member
      rw [← same]
      exact (Finset.mem_filter.mp inFiber).2
    · intro member
      have originalMember : pr ∈ J1 := (owners c selectedMember).2.1 member
      rw [← nativeImage] at originalMember
      obtain ⟨native, inNative, same⟩ := Finset.mem_image.mp originalMember
      have decodedSame : decodePair native = pr := same
      exact Finset.mem_image.mpr ⟨native,
        Finset.mem_filter.mpr ⟨inNative, by rw [decodedSame]; exact member⟩, decodedSame⟩
  have fiberCard (c : Component) (selectedMember : c ∈ selected) :
      (nativeFiber c).card = (fiber c).card := by
    calc
      _ = ((nativeFiber c).image decodePair).card :=
        (Finset.card_image_of_injective _ pairInjective).symm
      _ = _ := congrArg Finset.card (fiberImage c selectedMember)
  have capacity (c : Component) (selectedMember : c ∈ selected) :
      2 * (fiber c).card ≤ (Y ∩ carrier c).card := by
    have pairDisjoint : ∀ pr ∈ fiber c, ∀ pr' ∈ fiber c, pr ≠ pr' →
        Disjoint (pairAtoms pr) (pairAtoms pr') := by
      intro pr member pr' member' different
      exact originalApart pr ((owners c selectedMember).2.1 member) pr'
        ((owners c selectedMember).2.1 member') different
    have pairCard (pr : N.data.incidence.Atom × N.data.incidence.Atom)
        (member : pr ∈ fiber c) : (pairAtoms pr).card = 2 := by
      have different := (evidence pr (Finset.mem_filter.mp
        ((owners c selectedMember).2.1 member)).1).2.2.2.2.1
      exact Finset.card_pair different
    have unionCard : ((fiber c).biUnion pairAtoms).card = 2 * (fiber c).card := by
      rw [Finset.card_biUnion pairDisjoint]
      calc
        (∑ pr ∈ fiber c, (pairAtoms pr).card) = ∑ _pr ∈ fiber c, (2 : ℕ) :=
          Finset.sum_congr rfl (fun pr member => pairCard pr member)
        _ = _ := by simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have unionInside : (fiber c).biUnion pairAtoms ⊆ Y ∩ carrier c := by
      intro atom member
      obtain ⟨pr, inFiber, inPair⟩ := Finset.mem_biUnion.mp member
      have inJ1 := (owners c selectedMember).2.1 inFiber
      have inY := inside pr inJ1
      have inCarrier := (owners c selectedMember).2.2 pr inFiber
      have endpoints : atom = pr.1 ∨ atom = pr.2 := by
        simpa only [pairAtoms, Finset.mem_insert, Finset.mem_singleton] using inPair
      rcases endpoints with first | second
      · rw [first]
        exact Finset.mem_inter.mpr ⟨inY.1, inCarrier.1⟩
      · rw [second]
        exact Finset.mem_inter.mpr ⟨inY.2, inCarrier.2⟩
    exact unionCard.symm.trans_le (Finset.card_le_card unionInside)
  refine ⟨nativeJ1, selected, fiber, nativeFiber, nativeImage, nativeCard, nativeApart,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro pr member
    have originalMember := decodedMember pr member
    have originalFacts := evidence (decodePair pr) (Finset.mem_filter.mp originalMember).1
    exact ⟨atOne (decodePair pr) originalMember, atOneSecond (decodePair pr) originalMember,
      originalFacts.2.2.2.1, originalFacts.2.2.2.2⟩
  · calc
      J1.card = ∑ c ∈ selected, (fiber c).card := originalSum
      _ = ∑ c ∈ selected, (nativeFiber c).card :=
        Finset.sum_congr rfl (fun c member => (fiberCard c member).symm)
  · intro c member
    have nativeNonempty : (nativeFiber c).Nonempty := by
      obtain ⟨pr, inFiber⟩ := (owners c member).1
      have inImage : pr ∈ (nativeFiber c).image decodePair := by
        rw [fiberImage c member]
        exact inFiber
      obtain ⟨native, inNativeFiber, _same⟩ := Finset.mem_image.mp inImage
      exact ⟨native, inNativeFiber⟩
    refine ⟨(owners c member).1, (owners c member).2.1, (owners c member).2.2,
      nativeNonempty, Finset.filter_subset _ _, fiberImage c member, fiberCard c member, ?_⟩
    rw [fiberCard c member]
    exact capacity c member
  · intro pr member
    obtain ⟨c, selectedMember, inFiber⟩ := covers (decodePair pr) (decodedMember pr member)
    exact ⟨c, selectedMember, Finset.mem_filter.mpr ⟨member, inFiber⟩⟩
  · intro c c' different
    apply Finset.disjoint_left.mpr
    intro pr first second
    exact (Finset.disjoint_left.mp (fibersApart c c' different)
      (Finset.mem_filter.mp first).2) (Finset.mem_filter.mp second).2

end Boltzmann.HardSphere.Proposition97Qualified
end
