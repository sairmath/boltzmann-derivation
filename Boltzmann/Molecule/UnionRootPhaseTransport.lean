module

public import Boltzmann.Molecule.UnionRetainedRootBasis

/-!
# Scalar-one phase transport for the original union-chain source


The independent coordinates are every untouched original star, one native
phase root per original union class, and ALL original fixed phases. The
proved last-bond basis gives an exact finite-coordinate phase equivalence.
The independently constructed union-chain product is then recovered by
expanding each class root along its genuine original ordered bond chain.

The SAME C1862 all-edge reader, restricted to C1864's retained original
edges, therefore pushes union blockMeasure times ALL fixed-phase volume
to native retained-edge volume, with coefficient one. The proof uses the
actual root-map measure law and composition, never equality of supports.
Empty unions, original free/fixed ends and isolated empty edges remain.

This does not condition on an independently fixed bottom, integrate out
clocks, assert a causal residual decoder, or prove a profile limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.UnionRootPhaseTransport

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open OriginalUnionClassMeasure OriginalUnionStarSource UnionRetainedRootBasis

noncomputable section

variable {M : RawIncidence}

/-- The actual independent root coordinates, followed by ALL fixed phases. -/
abbrev RootPhaseBlocks (hpath : M.LinePathWellFormed)
    (first second : Finset M.Atom) (d : ℕ) :=
  ((UnionUntouchedStar hpath first second → PhasePoint d) ×
    (UnionClass hpath first second → PhasePoint d)) ×
      Definition73FixedPhaseConfiguration d M

private def rootPhaseSplit (hpath : M.LinePathWellFormed)
    (first second : Finset M.Atom) (d : ℕ) :
    (RootCoordinate hpath first second → PhasePoint d) ≃ᵐ
      RootPhaseBlocks hpath first second d :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : RootCoordinate hpath first second => PhasePoint d)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.sumPiEquivProdPi
          (fun _ : UnionUntouchedStar hpath first second ⊕ UnionClass hpath first second =>
            PhasePoint d)) (MeasurableEquiv.refl _))

/-- Finite phase reindexing along the proved literal original root basis. -/
def rootPhaseEquiv (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    RootPhaseBlocks hpath first second d ≃ᵐ
      (RetainedVectorEdge hpath presentations first second → PhasePoint d) :=
  (rootPhaseSplit hpath first second d).symm.trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : RetainedVectorEdge hpath presentations first second => PhasePoint d)
      (rootCoordinateEquiv hpath hacyclic presentations first second))

theorem rootPhaseEquiv_apply_basis (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) (input : RootPhaseBlocks hpath first second d)
    (coordinate : RootCoordinate hpath first second) :
    rootPhaseEquiv hpath hacyclic presentations first second d input
        (rootCoordinateEquiv hpath hacyclic presentations first second coordinate) =
      match coordinate with
      | .inl (.inl untouched) => input.1.1 untouched
      | .inl (.inr edgeClass) => input.1.2 edgeClass
      | .inr fixed => input.2 fixed := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : RetainedVectorEdge hpath presentations first second => PhasePoint d)
    (rootCoordinateEquiv hpath hacyclic presentations first second)
    ((rootPhaseSplit hpath first second d).symm input)
    (rootCoordinateEquiv hpath hacyclic presentations first second coordinate) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rcases coordinate with (untouched | edgeClass) | fixed <;> rfl

attribute [local instance] Fintype.ofFinite

private instance rootUntouchedSigmaFinite (hpath : M.LinePathWellFormed)
    (first second : Finset M.Atom) (d : ℕ) :
    SigmaFinite (volume : Measure (UnionUntouchedStar hpath first second → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance rootClassSigmaFinite (hpath : M.LinePathWellFormed)
    (first second : Finset M.Atom) (d : ℕ) :
    SigmaFinite (volume : Measure (UnionClass hpath first second → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance rootFixedSigmaFinite (d : ℕ) :
    SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Scalar-one native volume under the actual independent-root chart. -/
theorem measurePreserving_rootPhaseEquiv (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (rootPhaseEquiv hpath hacyclic presentations first second d)
      (((volume : Measure (UnionUntouchedStar hpath first second → PhasePoint d)).prod
        (volume : Measure (UnionClass hpath first second → PhasePoint d))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (volume : Measure (RetainedVectorEdge hpath presentations first second → PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure
      ((UnionUntouchedStar hpath first second ⊕ UnionClass hpath first second) → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have outer := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : RootCoordinate hpath first second => PhasePoint d)
  have inner := (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : UnionUntouchedStar hpath first second ⊕ UnionClass hpath first second =>
      PhasePoint d)).prod
    (MeasurePreserving.id (volume : Measure (Definition73FixedPhaseConfiguration d M)))
  have split : MeasurePreserving (rootPhaseSplit hpath first second d)
      (volume : Measure (RootCoordinate hpath first second → PhasePoint d))
      (((volume : Measure (UnionUntouchedStar hpath first second → PhasePoint d)).prod
        (volume : Measure (UnionClass hpath first second → PhasePoint d))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))) :=
    inner.comp outer
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : RetainedVectorEdge hpath presentations first second => PhasePoint d)
    (rootCoordinateEquiv hpath hacyclic presentations first second)).comp
      (MeasurePreserving.symm _ split)

/-- Restrict the SAME original all-edge reader to the literal retained edges. -/
def originalRetainedReader (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ)
    (input : UnionPhaseBlocks hpath first second d × Definition73FixedPhaseConfiguration d M) :
    RetainedVectorEdge hpath presentations first second → PhasePoint d :=
  fun edge => allEdgeReader hpath first second d input.2 input.1 edge.val

theorem measurable_originalRetainedReader (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    Measurable (originalRetainedReader hpath presentations first second d) := by
  have whole : Measurable (fun input : UnionPhaseBlocks hpath first second d ×
      Definition73FixedPhaseConfiguration d M =>
        allEdgeReader hpath first second d input.2 input.1) :=
    (definition73StarFixedPhaseMeasurableEquiv d M).measurable.comp
      ((((starPhaseEquiv hpath first second d).measurable).comp measurable_fst).prodMk
        measurable_snd)
  exact measurable_pi_iff.mpr fun edge => (measurable_pi_apply edge.val).comp whole

/-- Actual untouched/root/fixed source readbacks, before any diagonal or
measure restriction. Only the class branch reads its actual last bond. -/
theorem originalRetainedReader_basis (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ)
    (input : UnionPhaseBlocks hpath first second d × Definition73FixedPhaseConfiguration d M)
    (coordinate : RootCoordinate hpath first second) :
    originalRetainedReader hpath presentations first second d input
        (rootCoordinateEquiv hpath hacyclic presentations first second coordinate) =
      match coordinate with
      | .inl (.inl untouched) => input.1.1 untouched
      | .inl (.inr edgeClass) => input.1.2 edgeClass (lastBond hpath hacyclic first second edgeClass)
      | .inr fixed => input.2 fixed := by
  rcases coordinate with (untouched | edgeClass) | fixed
  · change allEdgeReader hpath first second d input.2 input.1
      (rootCoordinateEquiv hpath hacyclic presentations first second (.inl (.inl untouched))).val = _
    rw [rootCoordinateEquiv_untouched]
    exact allEdgeReader_untouched hpath first second d input.2 input.1 untouched
  · change allEdgeReader hpath first second d input.2 input.1
      (rootCoordinateEquiv hpath hacyclic presentations first second (.inl (.inr edgeClass))).val = _
    rw [rootCoordinateEquiv_class]
    exact allEdgeReader_bond hpath first second d input.2 input.1 edgeClass
      (lastBond hpath hacyclic first second edgeClass)
  · change allEdgeReader hpath first second d input.2 input.1
      (rootCoordinateEquiv hpath hacyclic presentations first second (.inr fixed)).val = _
    rw [rootCoordinateEquiv_fixed]
    exact allEdgeReader_fixed hpath first second d input.2 input.1 fixed

private def expandRoots (hpath : M.LinePathWellFormed)
    (first second : Finset M.Atom) (d : ℕ) (input : RootPhaseBlocks hpath first second d) :
    UnionPhaseBlocks hpath first second d × Definition73FixedPhaseConfiguration d M :=
  ((input.1.1, fun edgeClass _bond => input.1.2 edgeClass), input.2)

private theorem measurePreserving_expandRoots (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (first second : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (expandRoots hpath first second d)
      (((volume : Measure (UnionUntouchedStar hpath first second → PhasePoint d)).prod
        (volume : Measure (UnionClass hpath first second → PhasePoint d))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      ((blockMeasure hpath first second hacyclic d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))) := by
  have roots : MeasurePreserving
      (fun roots : UnionClass hpath first second → PhasePoint d =>
        fun edgeClass (_bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) =>
          roots edgeClass)
      (volume : Measure (UnionClass hpath first second → PhasePoint d))
      (chainProduct hpath first second hacyclic d) :=
    ⟨measurable_pi_iff.mpr fun edgeClass =>
        measurable_pi_iff.mpr fun _ => measurable_pi_apply edgeClass,
      (chainProduct_eq_root_map hpath first second hacyclic d).symm⟩
  exact ((MeasurePreserving.id
    (volume : Measure (UnionUntouchedStar hpath first second → PhasePoint d))).prod roots).prod
      (MeasurePreserving.id (volume : Measure (Definition73FixedPhaseConfiguration d M)))

private theorem originalRetainedReader_expandRoots (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    originalRetainedReader hpath presentations first second d ∘ expandRoots hpath first second d =
      rootPhaseEquiv hpath hacyclic presentations first second d := by
  funext input edge
  obtain ⟨coordinate, rfl⟩ :=
    (rootCoordinateEquiv hpath hacyclic presentations first second).surjective edge
  change originalRetainedReader hpath presentations first second d
    (expandRoots hpath first second d input)
    (rootCoordinateEquiv hpath hacyclic presentations first second coordinate) = _
  rw [rootPhaseEquiv_apply_basis, originalRetainedReader_basis]
  rcases coordinate with (untouched | edgeClass) | fixed <;> rfl

/-- The genuine union-chain block source times ALL original fixed-phase
volume has native volume on the exact retained edge basis, coefficient one.
No conditional bottom marginal or caller-supplied source law is used. -/
theorem measurePreserving_originalRetainedReader (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (originalRetainedReader hpath presentations first second d)
      ((blockMeasure hpath first second hacyclic d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (volume : Measure (RetainedVectorEdge hpath presentations first second → PhasePoint d)) := by
  have expanded := measurePreserving_expandRoots hpath hacyclic first second d
  have composite : MeasurePreserving
      (originalRetainedReader hpath presentations first second d ∘ expandRoots hpath first second d)
      (((volume : Measure (UnionUntouchedStar hpath first second → PhasePoint d)).prod
        (volume : Measure (UnionClass hpath first second → PhasePoint d))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (volume : Measure (RetainedVectorEdge hpath presentations first second → PhasePoint d)) := by
    rw [originalRetainedReader_expandRoots hpath hacyclic presentations first second d]
    exact measurePreserving_rootPhaseEquiv hpath hacyclic presentations first second d
  have result := composite.map_of_comp
    (measurable_originalRetainedReader hpath presentations first second d) expanded.measurable
  rwa [expanded.map_eq] at result

end

end Boltzmann.Molecule.UnionRootPhaseTransport
