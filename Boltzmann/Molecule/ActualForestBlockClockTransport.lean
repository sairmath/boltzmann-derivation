module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalLayers
public import Boltzmann.Molecule.AllLineAtomPrefixTraversal
public import Boltzmann.Molecule.ActualOriginalProjectedClockBound
public import Boltzmann.Molecule.ActualForestRootedBlocks
public import Boltzmann.Molecule.ActualPartitionProjectedClockVolume

/-!
# Literal surviving forest blocks and their projected clocks

Locked arXiv:2408.07818v3, printed90--94, especially(9.91) and(9.97).
The existing all-line raw atom restriction is defined for ANY selected
atoms. Its finite naming retains the original atom labels, internal
bonds, crossing free ends, inherited fixed flags and unused empty lines.
It need not be a well-formed particle-line decomposition for an arbitrary
selection; no such assertion is needed or made here.

Original well-formedness proves that the named Parent relation is exactly
the original relation restricted to selected atoms. Clock projection then
commutes with the literal naming bijection. Its scalar-one finite-product
Lebesgue chart preserves volume. The reverse image proof extends a FULL
selected clock only outside the selected block: omitted clocks inside the
block remain existential witnesses, never assigned fixed values.

For an actual connected surviving forest, its descendant block has one
parent internally by the proved forest lemma, without global one-parent
or C-kind assumptions. Path convexity identifies all of the named
descendants and their cardinalities with the original surviving ones.
The existing rooted projected estimate therefore gives(9.91) on this
literal block with its original layer width and omitted labels.

This is the local descendant-oriented, one-layer block estimate. The
general naming/volume equality allows arbitrary selected blocks and
multiple layers. Alternating block coverage, the ancestor-oriented
estimate, source kernels and general Proposition9.8 are not asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestBlockClockTransport

open Classical MeasureTheory Set MoleculeData
open ActualPartitionProjectedClockVolume
open scoped ENNReal BigOperators

noncomputable section

/-- Actual raw restriction preserves and reflects precisely the original
Parent relation between selected atoms. No target path is assumed. -/
theorem named_parent_iff
    (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (parent child : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixRawIncidence selected).Parent
        (data.allLineAtomPrefixAtomEquivIdentity selected parent)
        (data.allLineAtomPrefixAtomEquivIdentity selected child) ↔
      data.incidence.Parent parent.1 child.1 := by
  constructor
  · intro relation
    simpa only [Equiv.symm_apply_apply] using
      data.allLineAtomPrefixRawIncidence_parent_decode selected _ _ relation
  · rintro ⟨edge, via⟩
    obtain ⟨port, atAtom, _atSide, atEdge⟩ :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp via.2.1
    have retained : EdgeMeetsAtomSubmolecule data selected edge := by
      refine ⟨port, atEdge, ?_⟩
      rw [atAtom]
      exact parent.2
    exact ⟨data.allLineAtomPrefixEdgeEquivIdentity selected (.inl ⟨edge, retained⟩),
      data.allLineAtomPrefixRawIncidence_parentVia_of_original hWF selected
        ⟨edge, retained⟩ parent child via⟩

private def namedOmitted
    (data : MoleculeData) (selected omitted : Finset data.incidence.Atom) :
    Finset (data.allLineAtomPrefixRawIncidence selected).Atom :=
  Finset.univ.filter fun atom =>
    ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1 ∈ omitted

private def retainedNaming
    (data : MoleculeData) (selected omitted : Finset data.incidence.Atom) :
    ↥(selected \ omitted) ≃
      ↥((Finset.univ : Finset (data.allLineAtomPrefixRawIncidence selected).Atom) \
        namedOmitted data selected omitted) where
  toFun atom :=
    ⟨data.allLineAtomPrefixAtomEquivIdentity selected
        ⟨atom.1, (Finset.mem_sdiff.mp atom.2).1⟩, by
      simpa only [Finset.mem_sdiff, Finset.mem_univ, namedOmitted,
        Finset.mem_filter, Equiv.symm_apply_apply, true_and] using
        (Finset.mem_sdiff.mp atom.2).2⟩
  invFun atom :=
    ⟨((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom.1).1, by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom.1).2
      · simpa only [namedOmitted, Finset.mem_filter, Finset.mem_univ, true_and] using
          (Finset.mem_sdiff.mp atom.2).2⟩
  left_inv atom := by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
  right_inv atom := by
    apply Subtype.ext
    exact (data.allLineAtomPrefixAtomEquivIdentity selected).apply_symm_apply _

/-- The actual literal projected block has exactly the volume of its
named raw restriction. This is a derived image equality and scalar-one
chart, not an assumed conditional or marginal volume law. -/
theorem volume_projectedBlockClockDomain_eq_named
    (data : MoleculeData) (hWF : data.WellFormed)
    (selected omitted : Finset data.incidence.Atom) (tau : PositiveLayerWidth) :
    volume (projectedBlockClockDomain data.layers tau selected omitted) =
      volume (ActualProjectedClockDomain.projectedDomain
        (data.allLineAtomPrefixOriginalBoundsLayerData selected) tau
        ((Finset.univ : Finset (data.allLineAtomPrefixRawIncidence selected).Atom).filter
          fun atom => ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1 ∈
            omitted)) := by
  let N := data.allLineAtomPrefixRawIncidence selected
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  let removed := namedOmitted data selected omitted
  let kept := (Finset.univ : Finset N.Atom) \ removed
  let f := retainedNaming data selected omitted
  let chart : (↥kept → ℝ) ≃ᵐ (↥(selected \ omitted) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : ↥kept => ℝ) f).symm
  have chartApply (times : ↥kept → ℝ) (atom : ↥(selected \ omitted)) :
      chart times atom = times (f atom) := rfl
  have preserving : MeasurePreserving chart volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : ↥kept => ℝ) f).symm
  have preimage :
      chart ⁻¹' projectedBlockClockDomain data.layers tau selected omitted =
        ActualProjectedClockDomain.projectedDomain
          (data.allLineAtomPrefixOriginalBoundsLayerData selected) tau removed := by
    ext retained
    constructor
    · rintro ⟨times, member, equal⟩
      let named : Definition73RealAtomTimes N := fun atom => times (e.symm atom).1
      refine ⟨named, ⟨?_, ?_⟩, ?_⟩
      · intro atom
        exact member.1 (e.symm atom).1 (e.symm atom).2
      · intro parent child relation
        exact member.2 (e.symm parent).1 (e.symm parent).2
          (e.symm child).1 (e.symm child).2
          (data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)
      · funext atom
        have read := congrFun equal (f.symm atom)
        rw [chartApply, f.apply_symm_apply] at read
        exact read
    · rintro ⟨times, member, equal⟩
      let original : Definition73RealAtomTimes data.incidence := fun atom =>
        if inside : atom ∈ selected then times (e ⟨atom, inside⟩) else 0
      have originalApply (atom : RetainedSubmoleculeAtom data selected) :
          original atom.1 = times (e atom) := by
        simp only [original, dite_eq_left atom.2]
      refine ⟨original, ⟨?_, ?_⟩, ?_⟩
      · intro atom inside
        rw [originalApply ⟨atom, inside⟩]
        have window := member.1 (e ⟨atom, inside⟩)
        simpa only [MoleculeData.allLineAtomPrefixOriginalBoundsLayerData, e,
          Equiv.symm_apply_apply] using window
      · intro parent parentMember child childMember relation
        rw [originalApply ⟨parent, parentMember⟩, originalApply ⟨child, childMember⟩]
        exact member.2 _ _
          ((named_parent_iff data hWF selected
            ⟨parent, parentMember⟩ ⟨child, childMember⟩).mpr relation)
      · funext atom
        change original atom.1 = chart retained atom
        rw [originalApply ⟨atom.1, (Finset.mem_sdiff.mp atom.2).1⟩, chartApply]
        exact congrFun equal (f atom)
  calc
    _ = volume (chart ⁻¹' projectedBlockClockDomain data.layers tau selected omitted) :=
      (preserving.measure_preimage
        (isOpen_projectedBlockClockDomain data.layers tau selected omitted).measurableSet.nullMeasurableSet).symm
    _ = _ := congrArg volume preimage

private theorem named_descendant_iff
    (data : MoleculeData) (hWF : data.WellFormed)
    (acyclic : data.incidence.ParentAcyclic) (forest : data.incidence.NoBondCycle)
    (selected : Finset data.incidence.Atom)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (first last : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixRawIncidence selected).IsDescendant
        (data.allLineAtomPrefixAtomEquivIdentity selected last)
        (data.allLineAtomPrefixAtomEquivIdentity selected first) ↔
      data.incidence.IsDescendant last.1 first.1 := by
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  constructor
  · intro chain
    change Relation.ReflTransGen _ (e first) (e last) at chain
    change Relation.ReflTransGen data.incidence.Parent first.1 last.1
    simpa only [Function.onFun, e, Equiv.symm_apply_apply] using
      chain.lift (fun atom => (e.symm atom).1)
        (fun parent child relation =>
          data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)
  · intro chain
    have inside :=
      (ActualForestPathConvexity.isDescendant_iff_restricted_parent
        data.incidence acyclic forest selected connected first last).mp chain
    exact inside.lift e (fun parent child relation =>
      (named_parent_iff data hWF selected parent child).mpr relation)

private theorem named_descendant_card
    (data : MoleculeData) (hWF : data.WellFormed)
    (acyclic : data.incidence.ParentAcyclic) (forest : data.incidence.NoBondCycle)
    (selected : Finset data.incidence.Atom)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (atom : RetainedSubmoleculeAtom data selected) :
    ((data.allLineAtomPrefixRawIncidence selected).descendantsOf
      (data.allLineAtomPrefixAtomEquivIdentity selected atom)).card =
      (data.incidence.descendantsIn selected atom.1).card := by
  let N := data.allLineAtomPrefixRawIncidence selected
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  symm
  apply Finset.card_bij
    (fun original member => e ⟨original,
      data.incidence.descendantsIn_subset selected atom.1 member⟩)
  · intro original member
    exact (N.mem_descendantsOf _ _).mpr
      ((named_descendant_iff data hWF acyclic forest selected connected atom _).mpr
        ((data.incidence.toy_mem_descendantsIn_iff selected atom.1 original).mp member).2)
  · intro first firstMember second secondMember equal
    exact congrArg Subtype.val (e.injective equal)
  · intro named member
    refine ⟨(e.symm named).1, ?_, e.apply_symm_apply named⟩
    apply (data.incidence.toy_mem_descendantsIn_iff selected atom.1 _).mpr
    refine ⟨(e.symm named).2, ?_⟩
    apply (named_descendant_iff data hWF acyclic forest selected connected atom
      (e.symm named)).mp
    simpa only [e, Equiv.apply_symm_apply] using (N.mem_descendantsOf _ _).mp member

private theorem named_omitted_card
    (data : MoleculeData) (selected omitted : Finset data.incidence.Atom) :
    (namedOmitted data selected omitted).card = (selected ∩ omitted).card := by
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  symm
  apply Finset.card_bij
    (fun original member => e ⟨original, (Finset.mem_inter.mp member).1⟩)
  · intro original member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [e, Equiv.symm_apply_apply] using (Finset.mem_inter.mp member).2
  · intro first firstMember second secondMember equal
    exact congrArg Subtype.val (e.injective equal)
  · intro named member
    refine ⟨(e.symm named).1, Finset.mem_inter.mpr ⟨(e.symm named).2, ?_⟩,
      e.apply_symm_apply named⟩
    exact (Finset.mem_filter.mp member).2

/-- The rooted projected estimate applies to a literal surviving forest
block, with original omitted labels and surviving descendant counts.
The one-parent condition is DERIVED inside this block, not assumed for M. -/
theorem volume_descendantBlock_projection_le_factorial_quotient
    (data : MoleculeData) (hWF : data.WellFormed)
    (acyclic : data.incidence.ParentAcyclic) (forest : data.incidence.NoBondCycle)
    (carrier : Finset data.incidence.Atom)
    (connected : (data.incidence.bondSimpleGraph carrier).Preconnected)
    (root : data.incidence.Atom) (rootMember : root ∈ carrier)
    (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom ∈ data.incidence.descendantsIn carrier root,
      (data.layers.atomLayer atom).1 = layer)
    (omitted : Finset data.incidence.Atom) :
    let block := data.incidence.descendantsIn carrier root
    volume (projectedBlockClockDomain data.layers tau block omitted) ≤
      ENNReal.ofReal
        ((tau.1 : ℝ) ^ (block.card - (block ∩ omitted).card) /
          (∏ atom ∈ block, ((data.incidence.descendantsIn block atom).card : ℝ)) *
          (block.card.factorial : ℝ) /
          ((block.card - (block ∩ omitted).card).factorial : ℝ)) := by
  let M := data.incidence
  let block := M.descendantsIn carrier root
  let N := data.allLineAtomPrefixRawIncidence block
  let e := data.allLineAtomPrefixAtomEquivIdentity block
  let removed := namedOmitted data block omitted
  have rootInBlock : root ∈ block := M.mem_descendantsIn_self rootMember
  let namedRoot : N.Atom := e ⟨root, rootInBlock⟩
  have structureFacts := ActualForestRootedBlocks.descendantsIn_nonempty_preconnected_oneParent
    M acyclic forest carrier connected root rootMember
  have namedAcyclic : N.ParentAcyclic :=
    data.allLineAtomPrefixRawIncidence_parentAcyclic block acyclic
  have namedOneParent : ∀ {child first second : N.Atom},
      N.Parent first child → N.Parent second child → first = second := by
    intro child first second firstParent secondParent
    apply e.symm.injective
    exact structureFacts.2.2
      (data.allLineAtomPrefixRawIncidence_parent_decode block first child firstParent)
      (data.allLineAtomPrefixRawIncidence_parent_decode block second child secondParent)
  have allDescendants : N.descendantsOf namedRoot = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    apply (N.mem_descendantsOf _ _).mpr
    have original := (M.toy_mem_descendantsIn_iff carrier root (e.symm atom).1).mp
      (e.symm atom).2
    have path := (named_descendant_iff data hWF acyclic forest block structureFacts.2.1
      ⟨root, rootInBlock⟩ (e.symm atom)).mpr original.2
    simpa only [e, Equiv.apply_symm_apply] using path
  have namedSingleLayer (atom : N.Atom) :
      ((data.allLineAtomPrefixOriginalBoundsLayerData block).atomLayer atom).1 = layer :=
    singleLayer (e.symm atom).1 (e.symm atom).2
  have cardinal : Fintype.card N.Atom = block.card := by
    calc
      _ = Fintype.card (RetainedSubmoleculeAtom data block) := Fintype.card_congr e.symm
      _ = _ := Fintype.card_coe block
  have removedCard : removed.card = (block ∩ omitted).card :=
    named_omitted_card data block omitted
  have denominator :
      (∏ atom : N.Atom, ((N.descendantsOf atom).card : ℝ)) =
        ∏ atom ∈ block, ((M.descendantsIn block atom).card : ℝ) := by
    calc
      _ = ∏ atom : RetainedSubmoleculeAtom data block,
          ((M.descendantsIn block atom.1).card : ℝ) := by
        refine Fintype.prod_equiv e.symm _ _ ?_
        intro atom
        have counts := named_descendant_card data hWF acyclic forest block
          structureFacts.2.1 (e.symm atom)
        simpa only [e, Equiv.apply_symm_apply] using congrArg (fun count : ℕ => (count : ℝ)) counts
      _ = _ := Finset.prod_coe_sort block (fun atom => ((M.descendantsIn block atom).card : ℝ))
  calc
    _ = volume (ActualProjectedClockDomain.projectedDomain
        (data.allLineAtomPrefixOriginalBoundsLayerData block) tau removed) :=
      volume_projectedBlockClockDomain_eq_named data hWF block omitted tau
    _ ≤ ENNReal.ofReal
        ((tau.1 : ℝ) ^ (Fintype.card N.Atom - removed.card) /
          (∏ atom : N.Atom, ((N.descendantsOf atom).card : ℝ)) *
          ((Fintype.card N.Atom).factorial : ℝ) /
          ((Fintype.card N.Atom - removed.card).factorial : ℝ)) :=
      ActualOriginalProjectedClockBound.volume_projectedDomain_le_descendant_factorial_quotient
        N namedAcyclic namedOneParent (data.allLineAtomPrefixOriginalBoundsLayerData block)
        tau namedRoot allDescendants layer namedSingleLayer removed
    _ = _ := by rw [cardinal, removedCard, denominator]

end

end Boltzmann.Molecule.ActualForestBlockClockTransport
