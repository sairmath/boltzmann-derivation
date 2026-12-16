module

public import Boltzmann.Molecule.ActualTerminalConsumedMask
public import Boltzmann.Molecule.UnionComplementVectorCoordinates

/-!
# Actual retained original coordinates of a complete cut tree

The actual tree mask deletes original TOP slots, not atom selections.
Each original terminal-split class retains precisely its last high-to-low
bond. Together with every untouched STAR and every original fixed edge,
these are an exact labelled basis, including single-bond and empty cases.
The same retained edges are precisely all original bottoms and unconsumed
ordered atom/Bool TOP coordinates. No source law is inferred from support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalRetainedCoordinates

open Classical MeasureTheory
open ActualProfileCutTree ActualTerminalAtomPartition ActualTerminalClassStarSource
open ActualTerminalConsumedMask ActualTreeConsumedMasks ActualMaskedBranchRemainder
open RawIncidence.OvSegment AffectedSegmentPorts OriginalChainBranchResidual

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

def treeConsumedTopEdges : Finset data.incidence.Edge :=
  (treeConsumedMask tree presentations).image (branchTopEdge presentations)

abbrev RetainedVectorEdge :=
  {edge : data.incidence.Edge // edge ∉ treeConsumedTopEdges tree presentations}

abbrev ComplementVectorCoordinate :=
  {coordinate : data.incidence.Atom × Bool //
    coordinate ∉ treeConsumedMask tree presentations}

theorem mem_treeConsumedTopEdges_iff (edge : data.incidence.Edge) :
    edge ∈ treeConsumedTopEdges tree presentations ↔
      ∃ terminal, edge ∈ ActualComplementVectorTransport.consumedTopEdges
        wf.linePathWellFormed presentations (terminalAtomFiber tree terminal) := by
  constructor
  · rintro member
    obtain ⟨coordinate, marked, same⟩ := Finset.mem_image.mp member
    obtain ⟨terminal, marked⟩ :=
      (mem_treeConsumedMask_iff_terminal tree presentations coordinate).mp marked
    exact ⟨terminal, Finset.mem_image.mpr ⟨coordinate, marked, same⟩⟩
  · rintro ⟨terminal, member⟩
    obtain ⟨coordinate, marked, same⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨coordinate,
      (mem_treeConsumedMask_iff_terminal tree presentations coordinate).mpr
        ⟨terminal, marked⟩, same⟩

private theorem canonicalBond_class (edgeClass : data.incidence.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass)) :
    data.incidence.maximalOvSegmentOf bond.val.val = edgeClass := by
  have member : bond.val.val ∈ edgeClass.val := by
    rw [← canonicalOriginalSegment_edges wf.linePathWellFormed edgeClass]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment wf.linePathWellFormed edgeClass)
        bond.val).mp bond.property)
  exact (data.incidence.existsUnique_maximalOvSegment bond.val.val).unique
    (data.incidence.mem_maximalOvSegmentOf bond.val.val) member

private theorem singleConsumedBond (selection : Finset data.incidence.Atom)
    (edge : data.incidence.Edge)
    (member : edge ∈ ActualComplementVectorTransport.consumedTopEdges
      wf.linePathWellFormed presentations selection) :
    data.incidence.edgeForm edge = .bond ∧
      OriginalClassAffected wf.linePathWellFormed selection
        (data.incidence.maximalOvSegmentOf edge) := by
  obtain ⟨coordinate, marked, same⟩ := Finset.mem_image.mp member
  obtain ⟨⟨edgeClass, neighbor⟩, _, rfl⟩ := Finset.mem_image.mp marked
  have top := (neighborCoordinate_spec wf.linePathWellFormed presentations
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) neighbor).2.2
  change branchTopEdge presentations (neighborCoordinate wf.linePathWellFormed presentations
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) neighbor) = edge at same
  rw [top] at same
  have classEq := canonicalBond_class (wf := wf) edgeClass.val
    (upperBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) neighbor)
  rw [same] at classEq
  refine ⟨?_, ?_⟩
  · rw [← same]
    exact (upperBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
      neighbor).val.property
  · rw [classEq]
    exact edgeClass.property

theorem consumed_isSplitBond (edge : data.incidence.Edge)
    (member : edge ∈ treeConsumedTopEdges tree presentations) : IsSplitBond tree edge := by
  obtain ⟨terminal, consumed⟩ := (mem_treeConsumedTopEdges_iff tree presentations edge).mp member
  have facts := singleConsumedBond (wf := wf) presentations (terminalAtomFiber tree terminal) edge consumed
  exact ⟨facts.1, (originalClassSplit_iff_exists_affected tree _).mpr ⟨terminal, facts.2⟩⟩

/-- The original last bond is the sole retained bond of each split class. -/
theorem split_bond_retained_iff_last (edgeClass : OriginalSplitClass tree)
    (index : Fin (bondEdgesHighToLow
      (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)).length) :
    (bondIndexEquiv (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
        index).val.val ∉ treeConsumedTopEdges tree presentations ↔
      index.val + 1 = (bondEdgesHighToLow
        (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)).length := by
  constructor
  · intro retained
    obtain ⟨terminal, affected⟩ :=
      (originalClassSplit_iff_exists_affected tree edgeClass.val).mp edgeClass.property
    apply (ActualComplementVectorTransport.affected_bond_retained_iff_last
      wf.linePathWellFormed presentations (terminalAtomFiber tree terminal)
        ⟨edgeClass.val, affected⟩ index).mp
    intro consumed
    exact retained ((mem_treeConsumedTopEdges_iff tree presentations _).mpr
      ⟨terminal, consumed⟩)
  · intro last consumed
    obtain ⟨terminal, marked⟩ := (mem_treeConsumedTopEdges_iff tree presentations _).mp consumed
    have affected := (singleConsumedBond (wf := wf) presentations (terminalAtomFiber tree terminal) _ marked).2
    rw [canonicalBond_class (wf := wf) edgeClass.val
      (bondIndexEquiv (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) index)] at affected
    exact ((ActualComplementVectorTransport.affected_bond_retained_iff_last
      wf.linePathWellFormed presentations (terminalAtomFiber tree terminal)
        ⟨edgeClass.val, affected⟩ index).mpr last) marked

def lastBond (edgeClass : OriginalSplitClass tree) :
    OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) :=
  bondIndexEquiv (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
    ⟨(bondEdgesHighToLow (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)).length - 1, by
      have positive := splitClass_bondCount_positive tree edgeClass
      omega⟩

abbrev RootCoordinate :=
  (UntouchedStar tree ⊕ OriginalSplitClass tree) ⊕ Definition73FixedEdge data.incidence

private def fullBlockEquiv : StarBlocks tree ⊕ Definition73FixedEdge data.incidence ≃
    data.incidence.Edge :=
  (Equiv.sumCongr (starBlockEquiv tree) (Equiv.refl _)).trans
    (definition73EdgeEquivStarSumFixed data.incidence).symm

private def rootIntoFull : RootCoordinate tree →
    StarBlocks tree ⊕ Definition73FixedEdge data.incidence
  | .inl (.inl untouched) => .inl (.inl untouched)
  | .inl (.inr edgeClass) => .inl (.inr ⟨edgeClass, lastBond tree edgeClass⟩)
  | .inr fixed => .inr fixed

private theorem rootIntoFull_injective : Function.Injective (rootIntoFull tree) := by
  let forget : StarBlocks tree ⊕ Definition73FixedEdge data.incidence → RootCoordinate tree :=
    fun entry => match entry with
      | .inl (.inl untouched) => .inl (.inl untouched)
      | .inl (.inr entry) => .inl (.inr entry.1)
      | .inr fixed => .inr fixed
  have inverse : Function.LeftInverse forget (rootIntoFull tree) := by
    rintro ((untouched | edgeClass) | fixed) <;> rfl
  exact inverse.injective

private theorem untouched_not_consumed (edge : UntouchedStar tree) :
    edge.val.val ∉ treeConsumedTopEdges tree presentations :=
  fun member => edge.property (consumed_isSplitBond tree presentations _ member)

private theorem lastBond_not_consumed (edgeClass : OriginalSplitClass tree) :
    (lastBond tree edgeClass).val.val ∉ treeConsumedTopEdges tree presentations := by
  unfold lastBond
  apply (split_bond_retained_iff_last tree presentations edgeClass _).mpr
  change (bondEdgesHighToLow (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)).length -
    1 + 1 = _
  have positive := splitClass_bondCount_positive tree edgeClass
  omega

private theorem fixed_not_consumed (edge : Definition73FixedEdge data.incidence) :
    edge.val ∉ treeConsumedTopEdges tree presentations := by
  intro member
  have bond := (consumed_isSplitBond tree presentations _ member).1
  have fixed := (data.incidence.mem_fixedEndEdges edge.val).mp edge.property
  rw [fixed] at bond
  cases bond

private def rootBasisEdge : RootCoordinate tree → RetainedVectorEdge tree presentations
  | .inl (.inl untouched) => ⟨untouched.val.val, untouched_not_consumed tree presentations untouched⟩
  | .inl (.inr edgeClass) =>
      ⟨(lastBond tree edgeClass).val.val, lastBond_not_consumed tree presentations edgeClass⟩
  | .inr fixed => ⟨fixed.val, fixed_not_consumed tree presentations fixed⟩

private theorem rootBasisEdge_value (coordinate : RootCoordinate tree) :
    (rootBasisEdge tree presentations coordinate).val =
      fullBlockEquiv tree (rootIntoFull tree coordinate) := by
  rcases coordinate with (untouched | edgeClass) | fixed <;> rfl

private theorem rootBasisEdge_bijective : Function.Bijective (rootBasisEdge tree presentations) := by
  constructor
  · intro left right same
    apply rootIntoFull_injective tree
    apply (fullBlockEquiv tree).injective
    simpa only [rootBasisEdge_value] using congrArg Subtype.val same
  · intro retained
    obtain ⟨entry, same⟩ := (fullBlockEquiv tree).surjective retained.val
    rcases entry with (untouched | ⟨edgeClass, bond⟩) | fixed
    · exact ⟨.inl (.inl untouched), Subtype.ext same⟩
    · have bondValue : bond.val.val = retained.val := same
      have retainedBond : bond.val.val ∉ treeConsumedTopEdges tree presentations := by
        rw [bondValue]
        exact retained.property
      have last : bond = lastBond tree edgeClass := by
        obtain ⟨index, rfl⟩ := (bondIndexEquiv
          (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)).surjective bond
        have last := (split_bond_retained_iff_last tree presentations edgeClass index).mp retainedBond
        apply congrArg (bondIndexEquiv (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val))
        apply Fin.ext
        change index.val = (bondEdgesHighToLow
          (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)).length - 1
        omega
      refine ⟨.inl (.inr edgeClass), Subtype.ext ?_⟩
      change (lastBond tree edgeClass).val.val = retained.val
      rw [← last]
      exact bondValue
    · exact ⟨.inr fixed, Subtype.ext same⟩

def rootCoordinateEquiv : RootCoordinate tree ≃ RetainedVectorEdge tree presentations :=
  Equiv.ofBijective (rootBasisEdge tree presentations) (rootBasisEdge_bijective tree presentations)

theorem rootCoordinateEquiv_untouched (edge : UntouchedStar tree) :
    (rootCoordinateEquiv tree presentations (.inl (.inl edge))).val = edge.val.val := rfl

theorem rootCoordinateEquiv_class (edgeClass : OriginalSplitClass tree) :
    (rootCoordinateEquiv tree presentations (.inl (.inr edgeClass))).val =
      (lastBond tree edgeClass).val.val := rfl

theorem rootCoordinateEquiv_fixed (edge : Definition73FixedEdge data.incidence) :
    (rootCoordinateEquiv tree presentations (.inr edge)).val = edge.val := rfl

private def bottomOutputEquiv : data.incidence.BottomEnd ⊕ (data.incidence.Atom × Bool) ≃
    data.incidence.Edge :=
  (Equiv.sumCongr (Equiv.refl data.incidence.BottomEnd)
    (Equiv.prodCongr (Equiv.refl data.incidence.Atom) finTwoEquiv.symm)).trans
      (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots wf.linePathWellFormed presentations)

private theorem bottomOutputEquiv_top (coordinate : data.incidence.Atom × Bool) :
    bottomOutputEquiv (wf := wf) presentations (.inr coordinate) =
      branchTopEdge presentations coordinate := by
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> rfl

private theorem bottomOutputEquiv_bottom (bottom : data.incidence.BottomEnd) :
    bottomOutputEquiv (wf := wf) presentations (.inl bottom) = bottom.val :=
  RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inl
    wf.linePathWellFormed presentations bottom

private theorem bottom_not_consumed (bottom : data.incidence.BottomEnd) :
    bottom.val ∉ treeConsumedTopEdges tree presentations := by
  intro member
  obtain ⟨coordinate, _, same⟩ := Finset.mem_image.mp member
  have impossible : Sum.inr coordinate = Sum.inl bottom := by
    apply (bottomOutputEquiv (wf := wf) presentations).injective
    simpa only [bottomOutputEquiv_top, bottomOutputEquiv_bottom] using same
  cases impossible

private theorem top_not_consumed_iff (coordinate : data.incidence.Atom × Bool) :
    branchTopEdge presentations coordinate ∉ treeConsumedTopEdges tree presentations ↔
      coordinate ∉ treeConsumedMask tree presentations := by
  constructor
  · exact fun retained marked => retained (Finset.mem_image.mpr ⟨coordinate, marked, rfl⟩)
  · intro unmarked member
    obtain ⟨other, marked, same⟩ := Finset.mem_image.mp member
    have tagged : (Sum.inr other : data.incidence.BottomEnd ⊕ (data.incidence.Atom × Bool)) =
        Sum.inr coordinate := by
      apply (bottomOutputEquiv (wf := wf) presentations).injective
      simpa only [bottomOutputEquiv_top] using same
    exact unmarked (Sum.inr.inj tagged ▸ marked)

private def retainedEdge : data.incidence.BottomEnd ⊕ ComplementVectorCoordinate tree presentations →
    RetainedVectorEdge tree presentations
  | .inl bottom => ⟨bottom.val, bottom_not_consumed tree presentations bottom⟩
  | .inr coordinate => ⟨branchTopEdge presentations coordinate.val,
      (top_not_consumed_iff tree presentations coordinate.val).mpr coordinate.property⟩

private theorem retainedEdge_injective : Function.Injective (retainedEdge tree presentations) := by
  intro left right same
  have values := congrArg Subtype.val same
  have tagged : Sum.map id Subtype.val left = Sum.map id Subtype.val right := by
    apply (bottomOutputEquiv (wf := wf) presentations).injective
    cases left <;> cases right <;>
      simpa only [retainedEdge, Sum.map_inl, Sum.map_inr,
        bottomOutputEquiv_top, bottomOutputEquiv_bottom, id_eq] using values
  cases left <;> cases right
  · exact congrArg Sum.inl (Sum.inl.inj tagged)
  · cases tagged
  · cases tagged
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj tagged))

private theorem retainedEdge_surjective : Function.Surjective (retainedEdge tree presentations) := by
  intro edge
  obtain ⟨entry, same⟩ := (bottomOutputEquiv (wf := wf) presentations).surjective edge.val
  cases entry with
  | inl bottom => exact ⟨.inl bottom, Subtype.ext same⟩
  | inr coordinate =>
      rw [bottomOutputEquiv_top] at same
      have retained : coordinate ∉ treeConsumedMask tree presentations := by
        apply (top_not_consumed_iff tree presentations coordinate).mp
        rw [same]
        exact edge.property
      exact ⟨.inr ⟨coordinate, retained⟩, Subtype.ext same⟩

def retainedVectorEdgeEquiv :
    data.incidence.BottomEnd ⊕ ComplementVectorCoordinate tree presentations ≃
      RetainedVectorEdge tree presentations :=
  Equiv.ofBijective (retainedEdge tree presentations)
    ⟨retainedEdge_injective tree presentations, retainedEdge_surjective tree presentations⟩

def complementPhaseEquiv (d : ℕ) :
    (RetainedVectorEdge tree presentations → PhasePoint d) ≃ᵐ
      ((data.incidence.BottomEnd → PhasePoint d) ×
        (ComplementVectorCoordinate tree presentations → PhasePoint d)) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : RetainedVectorEdge tree presentations => PhasePoint d)
    (retainedVectorEdgeEquiv tree presentations)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : data.incidence.BottomEnd ⊕ ComplementVectorCoordinate tree presentations =>
          PhasePoint d))

theorem complementPhaseEquiv_apply (d : ℕ)
    (phases : RetainedVectorEdge tree presentations → PhasePoint d) :
    complementPhaseEquiv tree presentations d phases =
      ((fun bottom => phases ⟨bottom.val, bottom_not_consumed tree presentations bottom⟩),
        fun coordinate => phases ⟨branchTopEdge presentations coordinate.val,
          (top_not_consumed_iff tree presentations coordinate.val).mpr coordinate.property⟩) := rfl

end

end Boltzmann.Molecule.ActualTerminalRetainedCoordinates
