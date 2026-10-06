module

public import Boltzmann.Molecule.UnionRootPhaseTransport

/-!
# Original bottom/output coordinates for the union retained basis


The actual all-edge bottom/output equivalence restricts to every original
bottom end and exactly those original Atom/Bool TOP slots outside the union
of the two consumed masks. This is NOT the mask of the union of selections.
Injectivity and surjectivity use the original edge equivalence and the
literal mask image, not an equality of cardinalities.

The induced finite-Pi phase chart preserves native volume with coefficient
one. Composing it with C1865 transports the genuine original union block
source times ALL original fixed-phase volume to bottom/complement volume.
Its readback is the SAME original all-edge bottom/output reader, including
all fixed and isolated empty edges and every arbitrary signed clock tuple.

There is no conditional fixed-bottom source law, radial/Jacobian theorem,
causal reconstruction, profile limit or new normalization here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.UnionComplementVectorCoordinates

open Classical MeasureTheory
open ActualMaskedBranchRemainder
open RawIncidence.OvSegment.OriginalChainBranchResidual
open OriginalUnionStarSource UnionRetainedRootBasis UnionRootPhaseTransport

noncomputable section

variable {M : RawIncidence}

/-- Literal original ordered slots outside the union of the two masks. -/
abbrev ComplementVectorCoordinate (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) :=
  {coordinate : M.Atom × Bool // coordinate ∉
    actualConsumedMask hpath presentations first ∪ actualConsumedMask hpath presentations second}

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
    (presentations : M.Definition73AtomBranchPresentationFamily) (bottom : M.BottomEnd) :
    bottomOutputEquiv hpath presentations (.inl bottom) = bottom.val :=
  RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inl hpath presentations bottom

private theorem branchTopEdge_injective (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Function.Injective (branchTopEdge presentations) := by
  intro first second same
  apply Sum.inr.inj
  apply (bottomOutputEquiv hpath presentations).injective
  simpa only [bottomOutputEquiv_top] using same

private theorem bottom_not_consumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (bottom : M.BottomEnd) :
    bottom.val ∉ consumedTopEdges hpath presentations first second := by
  intro member
  obtain ⟨coordinate, _, same⟩ := Finset.mem_image.mp member
  have impossible : Sum.inr coordinate = Sum.inl bottom := by
    apply (bottomOutputEquiv hpath presentations).injective
    simpa only [bottomOutputEquiv_top, bottomOutputEquiv_bottom] using same
  cases impossible

private theorem top_not_consumed_iff (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (coordinate : M.Atom × Bool) :
    branchTopEdge presentations coordinate ∉ consumedTopEdges hpath presentations first second ↔
      coordinate ∉ actualConsumedMask hpath presentations first ∪
        actualConsumedMask hpath presentations second := by
  constructor
  · intro retained marked
    exact retained (Finset.mem_image.mpr ⟨coordinate, marked, rfl⟩)
  · intro unmarked member
    obtain ⟨other, marked, same⟩ := Finset.mem_image.mp member
    have equal := branchTopEdge_injective hpath presentations same
    exact unmarked (equal ▸ marked)

private def retainedEdge (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom) :
    M.BottomEnd ⊕ ComplementVectorCoordinate hpath presentations first second →
      RetainedVectorEdge hpath presentations first second
  | .inl bottom => ⟨bottom.val, bottom_not_consumed hpath presentations first second bottom⟩
  | .inr coordinate => ⟨branchTopEdge presentations coordinate.val,
      (top_not_consumed_iff hpath presentations first second coordinate.val).mpr coordinate.property⟩

private theorem retainedEdge_injective (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom) :
    Function.Injective (retainedEdge hpath presentations first second) := by
  intro left right same
  have values := congrArg Subtype.val same
  have tagged : Sum.map id Subtype.val left = Sum.map id Subtype.val right := by
    apply (bottomOutputEquiv hpath presentations).injective
    cases left <;> cases right <;>
      simpa only [retainedEdge, Sum.map_inl, Sum.map_inr,
        bottomOutputEquiv_top, bottomOutputEquiv_bottom, id_eq] using values
  cases left <;> cases right
  · exact congrArg Sum.inl (Sum.inl.inj tagged)
  · cases tagged
  · cases tagged
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj tagged))

private theorem retainedEdge_surjective (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom) :
    Function.Surjective (retainedEdge hpath presentations first second) := by
  intro edge
  obtain ⟨entry, same⟩ := (bottomOutputEquiv hpath presentations).surjective edge.val
  cases entry with
  | inl bottom => exact ⟨.inl bottom, Subtype.ext same⟩
  | inr coordinate =>
      rw [bottomOutputEquiv_top] at same
      have retained : coordinate ∉ actualConsumedMask hpath presentations first ∪
          actualConsumedMask hpath presentations second := by
        apply (top_not_consumed_iff hpath presentations first second coordinate).mp
        rw [same]
        exact edge.property
      exact ⟨.inr ⟨coordinate, retained⟩, Subtype.ext same⟩

/-- Exact original edge decomposition after removing only union-consumed
TOP slots. All original bottom ends remain, including empty ends. -/
def retainedVectorEdgeEquiv (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom) :
    M.BottomEnd ⊕ ComplementVectorCoordinate hpath presentations first second ≃
      RetainedVectorEdge hpath presentations first second :=
  Equiv.ofBijective (retainedEdge hpath presentations first second)
    ⟨retainedEdge_injective hpath presentations first second,
      retainedEdge_surjective hpath presentations first second⟩

/-- The finite-Pi chart keeps the literal original bottom and TOP readers. -/
def complementPhaseEquiv (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    (RetainedVectorEdge hpath presentations first second → PhasePoint d) ≃ᵐ
      ((M.BottomEnd → PhasePoint d) ×
        (ComplementVectorCoordinate hpath presentations first second → PhasePoint d)) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : RetainedVectorEdge hpath presentations first second => PhasePoint d)
    (retainedVectorEdgeEquiv hpath presentations first second)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : M.BottomEnd ⊕ ComplementVectorCoordinate hpath presentations first second =>
          PhasePoint d))

theorem complementPhaseEquiv_apply (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ)
    (phases : RetainedVectorEdge hpath presentations first second → PhasePoint d) :
    complementPhaseEquiv hpath presentations first second d phases =
      ((fun bottom => phases ⟨bottom.val,
          bottom_not_consumed hpath presentations first second bottom⟩),
        fun coordinate => phases ⟨branchTopEdge presentations coordinate.val,
          (top_not_consumed_iff hpath presentations first second coordinate.val).mpr
            coordinate.property⟩) := rfl

attribute [local instance] Fintype.ofFinite

/-- Scalar-one native coordinate transport, not ambient volume on a diagonal. -/
theorem measurePreserving_complementPhaseEquiv (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (complementPhaseEquiv hpath presentations first second d)
      (volume : Measure (RetainedVectorEdge hpath presentations first second → PhasePoint d))
      ((volume : Measure (M.BottomEnd → PhasePoint d)).prod
        (volume : Measure (ComplementVectorCoordinate hpath presentations first second →
          PhasePoint d))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : M.BottomEnd ⊕ ComplementVectorCoordinate hpath presentations first second =>
      PhasePoint d)).comp
    (MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft
      (fun _ : RetainedVectorEdge hpath presentations first second => PhasePoint d)
      (retainedVectorEdgeEquiv hpath presentations first second)))

/-- The SAME original union all-edge source, read at every bottom end and
each unconsumed original ordered TOP slot. All fixed inputs are unchanged. -/
def originalCoordinates (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ)
    (input : UnionPhaseBlocks hpath first second d × Definition73FixedPhaseConfiguration d M) :
    (M.BottomEnd → PhasePoint d) ×
      (ComplementVectorCoordinate hpath presentations first second → PhasePoint d) :=
  (fun bottom => allEdgeReader hpath first second d input.2 input.1 bottom.val,
    fun coordinate => allEdgeReader hpath first second d input.2 input.1
      (branchTopEdge presentations coordinate.val))

theorem originalCoordinates_eq_comp (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    originalCoordinates hpath presentations first second d =
      complementPhaseEquiv hpath presentations first second d ∘
        originalRetainedReader hpath presentations first second d := rfl

/-- Exact compatibility with the original all-edge history chart for
EVERY signed clock tuple; no contact or source-support assumption is used. -/
theorem originalCoordinates_eq_history (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ)
    (input : UnionPhaseBlocks hpath first second d × Definition73FixedPhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) :
    let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
      (allEdgeReader hpath first second d input.2 input.1, times)
    originalCoordinates hpath presentations first second d input =
      (history.1, fun coordinate : ComplementVectorCoordinate hpath presentations first second =>
        if coordinate.val.2 then (history.2 coordinate.val.1).1.2
        else (history.2 coordinate.val.1).1.1) := by
  dsimp only
  apply Prod.ext
  · funext bottom
    rfl
  · funext coordinate
    rcases coordinate with ⟨⟨atom, branch⟩, remaining⟩
    cases branch <;> rfl

/-- The genuine union block source jointly with ALL fixed-phase volume
pushes to native bottom/complement volume, with coefficient one. This is
not a conditional law at a separately supplied bottom tuple. -/
theorem measurePreserving_originalCoordinates (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (originalCoordinates hpath presentations first second d)
      ((blockMeasure hpath first second hacyclic d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      ((volume : Measure (M.BottomEnd → PhasePoint d)).prod
        (volume : Measure (ComplementVectorCoordinate hpath presentations first second →
          PhasePoint d))) := by
  rw [originalCoordinates_eq_comp]
  exact (measurePreserving_complementPhaseEquiv hpath presentations first second d).comp
    (measurePreserving_originalRetainedReader hpath hacyclic presentations first second d)

end

end Boltzmann.Molecule.UnionComplementVectorCoordinates
