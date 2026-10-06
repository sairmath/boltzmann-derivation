module

public import Boltzmann.Molecule.Definition814ActualMaskedBranchRemainder
public import Boltzmann.Molecule.Definition73AtomOutputHistoryVolume

/-!
# The actual complementary vector-coordinate volume chart


The consumed coordinates are the literal original affected-chain neighbors,
with false/true retaining the first/second branch order. Removing their TOP
edges leaves exactly all original bottom ends and the unconsumed atom-output
coordinates. The resulting chart preserves native finite-product phase
volume, with scalar one, also when all signed atom clocks are retained.
Every original fixed edge and every empty edge remains in the carrier.

The last theorem identifies the sole surviving bond of each actual affected
high-to-low chain. This is the concrete carrier input needed to identify the
existing class-root normalization with this complementary volume. That
measure identification is NOT assumed or asserted here. In particular this
file does not restrict ambient volume to a singular diagonal, identify the
full hybrid source, or prove a radial-profile limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementVectorTransport

open Classical MeasureTheory ActualMaskedBranchRemainder
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutStarData
open OriginalChainBranchResidual

noncomputable section

variable {M : RawIncidence}

/-- The exact original edges written by consumed vector coordinates. -/
def consumedTopEdges (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) : Finset M.Edge :=
  (actualConsumedMask hpath presentations selection).image (branchTopEdge presentations)

/-- Literal original edge identities, not an equal-cardinal replacement. -/
abbrev RetainedVectorEdge (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) :=
  {edge : M.Edge // edge ∉ consumedTopEdges hpath presentations selection}

/-- The unconsumed ordered atom/Bool vector coordinates. -/
abbrev ComplementVectorCoordinate (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) :=
  {coordinate : M.Atom × Bool //
    coordinate ∉ actualConsumedMask hpath presentations selection}

private def bottomOutputEquiv (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    M.BottomEnd ⊕ (M.Atom × Bool) ≃ M.Edge :=
  (Equiv.sumCongr (Equiv.refl M.BottomEnd)
    (Equiv.prodCongr (Equiv.refl M.Atom) finTwoEquiv.symm)).trans
      (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots hpath presentations)

private theorem bottomOutputEquiv_top (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (coordinate : M.Atom × Bool) :
    bottomOutputEquiv hpath presentations (.inr coordinate) =
      branchTopEdge presentations coordinate := by
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> rfl

private theorem bottomOutputEquiv_bottom (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : M.BottomEnd) :
    bottomOutputEquiv hpath presentations (.inl bottom) = bottom.val := by
  exact RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inl
    hpath presentations bottom

private theorem branchTopEdge_injective (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Function.Injective (branchTopEdge presentations) := by
  intro first second same
  apply Sum.inr.inj
  apply (bottomOutputEquiv hpath presentations).injective
  simpa only [bottomOutputEquiv_top] using same

private theorem bottom_not_consumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (bottom : M.BottomEnd) :
    bottom.val ∉ consumedTopEdges hpath presentations selection := by
  intro member
  obtain ⟨coordinate, _, same⟩ := Finset.mem_image.mp member
  have impossible : Sum.inr coordinate = Sum.inl bottom := by
    apply (bottomOutputEquiv hpath presentations).injective
    simpa only [bottomOutputEquiv_top, bottomOutputEquiv_bottom] using same
  cases impossible

private theorem top_not_consumed_iff (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (coordinate : M.Atom × Bool) :
    branchTopEdge presentations coordinate ∉ consumedTopEdges hpath presentations selection ↔
      coordinate ∉ actualConsumedMask hpath presentations selection := by
  constructor
  · intro retained marked
    exact retained (Finset.mem_image.mpr ⟨coordinate, marked, rfl⟩)
  · intro unmarked member
    obtain ⟨other, marked, same⟩ := Finset.mem_image.mp member
    have equal := branchTopEdge_injective hpath presentations same
    exact unmarked (equal ▸ marked)

/-- Original fixed inputs and isolated empty coordinates are not removed:
every consumed output is an original bond. -/
theorem nonbond_not_consumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (edge : M.Edge)
    (nonbond : M.edgeForm edge ≠ .bond) :
    edge ∉ consumedTopEdges hpath presentations selection := by
  intro member
  obtain ⟨coordinate, marked, rfl⟩ := Finset.mem_image.mp member
  exact nonbond (consumedBranches_spec hpath presentations selection
    ((mem_actualConsumedMask hpath presentations selection coordinate).mp marked)).2.2

private def retainedEdge (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) :
    M.BottomEnd ⊕ ComplementVectorCoordinate hpath presentations selection →
      RetainedVectorEdge hpath presentations selection
  | .inl bottom => ⟨bottom.val, bottom_not_consumed hpath presentations selection bottom⟩
  | .inr coordinate => ⟨branchTopEdge presentations coordinate.val,
      (top_not_consumed_iff hpath presentations selection coordinate.val).mpr
        coordinate.property⟩

private theorem retainedEdge_injective (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) :
    Function.Injective (retainedEdge hpath presentations selection) := by
  intro first second same
  have values := congrArg Subtype.val same
  have tagged : Sum.map id Subtype.val first = Sum.map id Subtype.val second := by
    apply (bottomOutputEquiv hpath presentations).injective
    cases first <;> cases second <;>
      simpa only [retainedEdge, Sum.map_inl, Sum.map_inr,
        bottomOutputEquiv_top, bottomOutputEquiv_bottom, id_eq] using values
  cases first <;> cases second
  · exact congrArg Sum.inl (Sum.inl.inj tagged)
  · cases tagged
  · cases tagged
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj tagged))

private theorem retainedEdge_surjective (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) :
    Function.Surjective (retainedEdge hpath presentations selection) := by
  intro edge
  obtain ⟨entry, same⟩ := (bottomOutputEquiv hpath presentations).surjective edge.val
  cases entry with
  | inl bottom => exact ⟨.inl bottom, Subtype.ext same⟩
  | inr coordinate =>
      rw [bottomOutputEquiv_top] at same
      have retained : coordinate ∉ actualConsumedMask hpath presentations selection := by
        apply (top_not_consumed_iff hpath presentations selection coordinate).mp
        rw [same]
        exact edge.property
      exact ⟨.inr ⟨coordinate, retained⟩, Subtype.ext same⟩

/-- The actual complementary edge basis: bottom ends plus unconsumed TOP
outputs, with every original label unchanged. -/
def retainedVectorEdgeEquiv (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) :
    M.BottomEnd ⊕ ComplementVectorCoordinate hpath presentations selection ≃
      RetainedVectorEdge hpath presentations selection :=
  Equiv.ofBijective (retainedEdge hpath presentations selection)
    ⟨retainedEdge_injective hpath presentations selection,
      retainedEdge_surjective hpath presentations selection⟩

/-- Exact finite-coordinate phase chart, including all original bottom ends. -/
def complementPhaseEquiv (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) :
    (RetainedVectorEdge hpath presentations selection → PhasePoint d) ≃ᵐ
      ((M.BottomEnd → PhasePoint d) ×
        (ComplementVectorCoordinate hpath presentations selection → PhasePoint d)) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : RetainedVectorEdge hpath presentations selection => PhasePoint d)
    (retainedVectorEdgeEquiv hpath presentations selection)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : M.BottomEnd ⊕ ComplementVectorCoordinate hpath presentations selection =>
          PhasePoint d))

/-- Both components are the literal original coordinate readers. -/
theorem complementPhaseEquiv_apply (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ)
    (phases : RetainedVectorEdge hpath presentations selection → PhasePoint d) :
    complementPhaseEquiv hpath presentations selection d phases =
      ((fun bottom => phases ⟨bottom.val,
          bottom_not_consumed hpath presentations selection bottom⟩),
        fun coordinate => phases ⟨branchTopEdge presentations coordinate.val,
          (top_not_consumed_iff hpath presentations selection coordinate.val).mpr
            coordinate.property⟩) := rfl

attribute [local instance] Fintype.ofFinite

/-- Scalar-one complementary VECTOR volume transport, not a restriction
of ambient volume to the consumed-copy diagonal. -/
theorem measurePreserving_complementPhaseEquiv (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (complementPhaseEquiv hpath presentations selection d)
      (volume : Measure (RetainedVectorEdge hpath presentations selection → PhasePoint d))
      ((volume : Measure (M.BottomEnd → PhasePoint d)).prod
        (volume : Measure
          (ComplementVectorCoordinate hpath presentations selection → PhasePoint d))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : M.BottomEnd ⊕ ComplementVectorCoordinate hpath presentations selection =>
      PhasePoint d)).comp
    (MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft
      (fun _ : RetainedVectorEdge hpath presentations selection => PhasePoint d)
      (retainedVectorEdgeEquiv hpath presentations selection)))

/-- All original signed atom clocks pass through unchanged. There is no
clock ordering, positive-time, flux, or radial premise. -/
theorem measurePreserving_complementPhaseEquiv_prod_clocks
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) :
    MeasurePreserving
      (fun input : (RetainedVectorEdge hpath presentations selection → PhasePoint d) ×
          Definition73RealAtomTimes M =>
        (complementPhaseEquiv hpath presentations selection d input.1, input.2))
      ((volume : Measure
        (RetainedVectorEdge hpath presentations selection → PhasePoint d)).prod volume)
      (((volume : Measure (M.BottomEnd → PhasePoint d)).prod
        (volume : Measure
          (ComplementVectorCoordinate hpath presentations selection → PhasePoint d))).prod
        (volume : Measure (Definition73RealAtomTimes M))) := by
  letI : SigmaFinite (volume : Measure
      (RetainedVectorEdge hpath presentations selection → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (M.BottomEnd → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure
      (ComplementVectorCoordinate hpath presentations selection → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  exact (measurePreserving_complementPhaseEquiv hpath presentations selection d).prod
    (MeasurePreserving.id (volume : Measure (Definition73RealAtomTimes M)))

/-- Each original affected chain contributes precisely its last high-to-low
bond to the complementary edge basis. One-bond classes retain that bond;
there is no empty-class root fabricated by this statement. -/
theorem affected_bond_retained_iff_last (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (edgeClass : AffectedOriginalClass hpath selection)
    (index : Fin (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length) :
    (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val) index).val.val ∉
        consumedTopEdges hpath presentations selection ↔
      index.val + 1 = (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length := by
  constructor
  · intro retained
    by_contra notLast
    have earlier : index.val <
        (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1 := by
      have := index.isLt
      omega
    let neighbor : Neighbor (canonicalOriginalSegment hpath edgeClass.val) := ⟨index.val, earlier⟩
    apply retained
    apply Finset.mem_image.mpr
    refine ⟨affectedNeighborCoordinate hpath presentations selection ⟨edgeClass, neighbor⟩,
      Finset.mem_image.mpr ⟨⟨edgeClass, neighbor⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (neighborCoordinate_spec hpath presentations
      (canonicalOriginalSegment hpath edgeClass.val) neighbor).2.2
  · intro last member
    obtain ⟨coordinate, marked, same⟩ := Finset.mem_image.mp member
    obtain ⟨⟨otherClass, neighbor⟩, _, rfl⟩ := Finset.mem_image.mp marked
    have top := (neighborCoordinate_spec hpath presentations
      (canonicalOriginalSegment hpath otherClass.val) neighbor).2.2
    change branchTopEdge presentations (neighborCoordinate hpath presentations
      (canonicalOriginalSegment hpath otherClass.val) neighbor) = _ at same
    rw [top] at same
    have starSame : originalStarBlockEquiv hpath selection
        (.inr ⟨otherClass, upperBond (canonicalOriginalSegment hpath otherClass.val) neighbor⟩) =
      originalStarBlockEquiv hpath selection
        (.inr ⟨edgeClass, bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val) index⟩) :=
      Subtype.ext same
    have tagged := Sum.inr.inj ((originalStarBlockEquiv hpath selection).injective starSame)
    have classes : otherClass = edgeClass := congrArg Sigma.fst tagged
    subst otherClass
    have bonds := eq_of_heq (Sigma.mk.inj tagged).2
    have indices := (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val)).injective bonds
    have values := congrArg Fin.val indices
    have bound := neighbor.isLt
    change neighbor.val = index.val at values
    omega

end

end Boltzmann.Molecule.ActualComplementVectorTransport
