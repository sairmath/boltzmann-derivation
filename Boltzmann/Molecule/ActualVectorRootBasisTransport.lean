module

public import Boltzmann.Molecule.ActualComplementVectorTransport

/-!
# Actual class roots, original fixed parameters, and complementary volume


Each affected original chain has positive length by the existing actual
mixed-class theorem. Its last high-to-low bond is the unique retained bond.
Together with untouched original star edges and ALL original fixed edges,
these bonds give an explicit basis of the complementary original carrier.
The coordinate map uses these literal identities, not their cardinalities.

The original independently constructed vector-chain product, jointly with
volume on all original fixed parameters, therefore maps to native retained
edge volume under the SAME originalVectorAllEdgeReader. The proof combines
the existing exact one-root normalization with a finite coordinate chart.
It does not restrict ambient volume to a diagonal or assert a radial,
contact, chronological, or full hybrid-source limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVectorRootBasisTransport

open Classical MeasureTheory ActualComplementVectorTransport
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutStarData
open GeneralCutAnchors OriginalVectorChart OriginalVectorMeasure
open OriginalChainBranchResidual ActualMaskedBranchRemainder

noncomputable section

variable {M : RawIncidence}

/-- Every original independent vector root, untouched integrated edge,
and fixed parameter appears once, with its actual original carrier. -/
abbrev RootCoordinate (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) :=
  (OriginalUntouchedStar hpath selection ⊕ AffectedOriginalClass hpath selection) ⊕
    Definition73FixedEdge M

private def lastIndex (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (edgeClass : AffectedOriginalClass hpath selection) :
    Fin (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length :=
  ⟨(bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1, by
    have positive := affectedOriginalBondCount_positive hpath hacyclic selection edgeClass
    omega⟩

private def lastBond (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (edgeClass : AffectedOriginalClass hpath selection) :
    OriginalBond (canonicalOriginalSegment hpath edgeClass.val) :=
  bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val)
    (lastIndex hpath hacyclic selection edgeClass)

private def fullBlockEquiv (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) :
    OriginalStarBlocks hpath selection ⊕ Definition73FixedEdge M ≃ M.Edge :=
  (Equiv.sumCongr (originalStarBlockEquiv hpath selection)
    (Equiv.refl (Definition73FixedEdge M))).trans
      (definition73EdgeEquivStarSumFixed M).symm

private def rootIntoFull (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) : RootCoordinate hpath selection →
      OriginalStarBlocks hpath selection ⊕ Definition73FixedEdge M
  | .inl (.inl untouched) => .inl (.inl untouched)
  | .inl (.inr edgeClass) => .inl (.inr ⟨edgeClass,
      lastBond hpath hacyclic selection edgeClass⟩)
  | .inr fixed => .inr fixed

private def fullToRoot (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) :
    OriginalStarBlocks hpath selection ⊕ Definition73FixedEdge M →
      RootCoordinate hpath selection
  | .inl (.inl untouched) => .inl (.inl untouched)
  | .inl (.inr bond) => .inl (.inr bond.1)
  | .inr fixed => .inr fixed

private theorem rootIntoFull_injective (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (selection : Finset M.Atom) :
    Function.Injective (rootIntoFull hpath hacyclic selection) := by
  have inverse : Function.LeftInverse (fullToRoot hpath selection)
      (rootIntoFull hpath hacyclic selection) := by
    rintro ((untouched | edgeClass) | fixed) <;> rfl
  exact inverse.injective

private theorem untouched_not_consumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (untouched : OriginalUntouchedStar hpath selection) :
    untouched.val.val ∉ consumedTopEdges hpath presentations selection := by
  intro member
  obtain ⟨coordinate, marked, same⟩ := Finset.mem_image.mp member
  obtain ⟨⟨edgeClass, neighbor⟩, _, rfl⟩ := Finset.mem_image.mp marked
  have top := (neighborCoordinate_spec hpath presentations
    (canonicalOriginalSegment hpath edgeClass.val) neighbor).2.2
  change branchTopEdge presentations (neighborCoordinate hpath presentations
    (canonicalOriginalSegment hpath edgeClass.val) neighbor) = _ at same
  rw [top] at same
  have starSame : originalStarBlockEquiv hpath selection
      (.inr ⟨edgeClass, upperBond (canonicalOriginalSegment hpath edgeClass.val) neighbor⟩) =
    originalStarBlockEquiv hpath selection (.inl untouched) := Subtype.ext same
  have impossible := (originalStarBlockEquiv hpath selection).injective starSame
  cases impossible

private theorem lastBond_not_consumed (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (edgeClass : AffectedOriginalClass hpath selection) :
    (lastBond hpath hacyclic selection edgeClass).val.val ∉
      consumedTopEdges hpath presentations selection := by
  apply (affected_bond_retained_iff_last hpath presentations selection edgeClass
    (lastIndex hpath hacyclic selection edgeClass)).mpr
  change (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1 + 1 = _
  have positive := affectedOriginalBondCount_positive hpath hacyclic selection edgeClass
  omega

private theorem fixed_not_consumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (fixed : Definition73FixedEdge M) :
    fixed.val ∉ consumedTopEdges hpath presentations selection := by
  apply nonbond_not_consumed hpath presentations selection fixed.val
  have form := (M.mem_fixedEndEdges fixed.val).mp fixed.property
  rw [form]
  decide

private def rootBasisEdge (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) : RootCoordinate hpath selection →
      RetainedVectorEdge hpath presentations selection
  | .inl (.inl untouched) => ⟨untouched.val.val,
      untouched_not_consumed hpath presentations selection untouched⟩
  | .inl (.inr edgeClass) => ⟨(lastBond hpath hacyclic selection edgeClass).val.val,
      lastBond_not_consumed hpath hacyclic presentations selection edgeClass⟩
  | .inr fixed => ⟨fixed.val, fixed_not_consumed hpath presentations selection fixed⟩

private theorem rootBasisEdge_value (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (coordinate : RootCoordinate hpath selection) :
    (rootBasisEdge hpath hacyclic presentations selection coordinate).val =
      fullBlockEquiv hpath selection (rootIntoFull hpath hacyclic selection coordinate) := by
  rcases coordinate with (untouched | edgeClass) | fixed <;> rfl

private theorem rootBasisEdge_bijective (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) :
    Function.Bijective (rootBasisEdge hpath hacyclic presentations selection) := by
  constructor
  · intro first second same
    apply rootIntoFull_injective hpath hacyclic selection
    apply (fullBlockEquiv hpath selection).injective
    simpa only [rootBasisEdge_value] using congrArg Subtype.val same
  · intro retained
    obtain ⟨entry, same⟩ := (fullBlockEquiv hpath selection).surjective retained.val
    rcases entry with (untouched | ⟨edgeClass, bond⟩) | fixed
    · exact ⟨.inl (.inl untouched), Subtype.ext same⟩
    · have bondValue : bond.val.val = retained.val := same
      have bondRetained : bond.val.val ∉ consumedTopEdges hpath presentations selection := by
        rw [bondValue]
        exact retained.property
      have bondLast : bond = lastBond hpath hacyclic selection edgeClass := by
        obtain ⟨index, rfl⟩ :=
          (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val)).surjective bond
        have last := (affected_bond_retained_iff_last hpath presentations selection edgeClass
          index).mp bondRetained
        apply congrArg (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val))
        apply Fin.ext
        change index.val =
          (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1
        omega
      refine ⟨.inl (.inr edgeClass), Subtype.ext ?_⟩
      change (lastBond hpath hacyclic selection edgeClass).val.val = retained.val
      rw [← bondLast]
      exact bondValue
    · exact ⟨.inr fixed, Subtype.ext same⟩

/-- Exact last-bond basis: no artificial root for an empty class, no lost
untouched or fixed coordinate, and no equality-of-cardinalities shortcut. -/
def rootCoordinateEquiv (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) :
    RootCoordinate hpath selection ≃ RetainedVectorEdge hpath presentations selection :=
  Equiv.ofBijective (rootBasisEdge hpath hacyclic presentations selection)
    (rootBasisEdge_bijective hpath hacyclic presentations selection)

/-- Untouched phases and one phase per affected class, followed by every
original fixed phase. This is the actual independent root carrier. -/
abbrev RootPhaseBlocks (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) (d : ℕ) :=
  ((OriginalUntouchedStar hpath selection → PhasePoint d) ×
    (AffectedOriginalClass hpath selection → PhasePoint d)) ×
      Definition73FixedPhaseConfiguration d M

private def rootPhaseSplit (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (d : ℕ) :
    (RootCoordinate hpath selection → PhasePoint d) ≃ᵐ RootPhaseBlocks hpath selection d :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : RootCoordinate hpath selection => PhasePoint d)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : OriginalUntouchedStar hpath selection ⊕ AffectedOriginalClass hpath selection =>
          PhasePoint d)) (MeasurableEquiv.refl _))

/-- Scalar-one phase reindexing on the proved original root basis. -/
def rootPhaseEquiv (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) :
    RootPhaseBlocks hpath selection d ≃ᵐ
      (RetainedVectorEdge hpath presentations selection → PhasePoint d) :=
  (rootPhaseSplit hpath selection d).symm.trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : RetainedVectorEdge hpath presentations selection => PhasePoint d)
      (rootCoordinateEquiv hpath hacyclic presentations selection))

private theorem rootPhaseEquiv_apply_basis (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) (input : RootPhaseBlocks hpath selection d)
    (coordinate : RootCoordinate hpath selection) :
    rootPhaseEquiv hpath hacyclic presentations selection d input
        (rootCoordinateEquiv hpath hacyclic presentations selection coordinate) =
      match coordinate with
      | .inl (.inl untouched) => input.1.1 untouched
      | .inl (.inr edgeClass) => input.1.2 edgeClass
      | .inr fixed => input.2 fixed := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : RetainedVectorEdge hpath presentations selection => PhasePoint d)
    (rootCoordinateEquiv hpath hacyclic presentations selection)
    ((rootPhaseSplit hpath selection d).symm input)
    (rootCoordinateEquiv hpath hacyclic presentations selection coordinate) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rcases coordinate with (untouched | edgeClass) | fixed <;> rfl

attribute [local instance] Fintype.ofFinite

private instance rootUntouchedSigmaFinite (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (d : ℕ) :
    SigmaFinite (volume : Measure (OriginalUntouchedStar hpath selection → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance rootClassSigmaFinite (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (d : ℕ) :
    SigmaFinite (volume : Measure (AffectedOriginalClass hpath selection → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance rootFixedSigmaFinite (d : ℕ) :
    SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- No scale factor occurs in the exact independent-root chart. -/
theorem measurePreserving_rootPhaseEquiv (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (rootPhaseEquiv hpath hacyclic presentations selection d)
      (((volume : Measure (OriginalUntouchedStar hpath selection → PhasePoint d)).prod
        (volume : Measure (AffectedOriginalClass hpath selection → PhasePoint d))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (volume : Measure (RetainedVectorEdge hpath presentations selection → PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure
      ((OriginalUntouchedStar hpath selection ⊕ AffectedOriginalClass hpath selection) →
        PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have outer := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : RootCoordinate hpath selection => PhasePoint d)
  have inner := (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : OriginalUntouchedStar hpath selection ⊕ AffectedOriginalClass hpath selection =>
      PhasePoint d)).prod
    (MeasurePreserving.id (volume : Measure (Definition73FixedPhaseConfiguration d M)))
  have split : MeasurePreserving (rootPhaseSplit hpath selection d)
      (volume : Measure (RootCoordinate hpath selection → PhasePoint d))
      (((volume : Measure (OriginalUntouchedStar hpath selection → PhasePoint d)).prod
        (volume : Measure (AffectedOriginalClass hpath selection → PhasePoint d))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))) :=
    inner.comp outer
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : RetainedVectorEdge hpath presentations selection => PhasePoint d)
    (rootCoordinateEquiv hpath hacyclic presentations selection)).comp
      (MeasurePreserving.symm _ split)

/-- Restrict the SAME all-edge source reader to the proved retained basis.
The original fixed block is integrated jointly, not conditionally replaced. -/
def originalRetainedReader (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ)
    (input : OriginalVectorPhaseBlocks hpath selection d ×
      Definition73FixedPhaseConfiguration d M) :
    RetainedVectorEdge hpath presentations selection → PhasePoint d :=
  fun edge => originalVectorAllEdgeReader hpath selection d input.2 input.1 edge.val

private theorem measurable_originalRetainedReader (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) :
    Measurable (originalRetainedReader hpath presentations selection d) := by
  have whole : Measurable (fun input : OriginalVectorPhaseBlocks hpath selection d ×
      Definition73FixedPhaseConfiguration d M =>
      originalVectorAllEdgeReader hpath selection d input.2 input.1) :=
    (definition73StarFixedPhaseMeasurableEquiv d M).measurable.comp
      (((measurable_originalVectorStarReader hpath selection d).comp measurable_fst).prodMk
        measurable_snd)
  exact measurable_pi_iff.mpr fun edge => (measurable_pi_apply edge.val).comp whole

private def expandRoots (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) (d : ℕ)
    (input : RootPhaseBlocks hpath selection d) :
    OriginalVectorPhaseBlocks hpath selection d × Definition73FixedPhaseConfiguration d M :=
  ((input.1.1, fun edgeClass _bond => input.1.2 edgeClass), input.2)

private theorem measurePreserving_expandRoots (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (selection : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (expandRoots hpath selection d)
      (((volume : Measure (OriginalUntouchedStar hpath selection → PhasePoint d)).prod
        (volume : Measure (AffectedOriginalClass hpath selection → PhasePoint d))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      ((originalVectorBlockMeasure hpath hacyclic selection d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))) := by
  have roots : MeasurePreserving
      (fun roots : AffectedOriginalClass hpath selection → PhasePoint d =>
        fun edgeClass (_bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) =>
          roots edgeClass)
      (volume : Measure (AffectedOriginalClass hpath selection → PhasePoint d))
      (affectedOriginalVectorChainProduct hpath hacyclic selection d) :=
    ⟨measurable_pi_iff.mpr fun edgeClass =>
        measurable_pi_iff.mpr fun _ => measurable_pi_apply edgeClass,
      (affectedOriginalVectorChainProduct_eq_root_map hpath hacyclic selection d).symm⟩
  exact ((MeasurePreserving.id
    (volume : Measure (OriginalUntouchedStar hpath selection → PhasePoint d))).prod roots).prod
      (MeasurePreserving.id (volume : Measure (Definition73FixedPhaseConfiguration d M)))

private theorem originalRetainedReader_expandRoots (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) :
    originalRetainedReader hpath presentations selection d ∘ expandRoots hpath selection d =
      rootPhaseEquiv hpath hacyclic presentations selection d := by
  funext input edge
  obtain ⟨coordinate, rfl⟩ :=
    (rootCoordinateEquiv hpath hacyclic presentations selection).surjective edge
  rw [rootPhaseEquiv_apply_basis]
  rcases coordinate with (untouched | edgeClass) | fixed
  · exact originalVectorAllEdgeReader_untouched hpath selection d input.2
      (expandRoots hpath selection d input).1 untouched
  · exact originalVectorAllEdgeReader_bond hpath selection d input.2
      (expandRoots hpath selection d input).1 edgeClass
      (lastBond hpath hacyclic selection edgeClass)
  · exact originalVectorAllEdgeReader_fixed hpath selection d input.2
      (expandRoots hpath selection d input).1 fixed

/-- The actual independently constructed vector-chain measure, jointly
with ALL original fixed-parameter volume, has scalar-one native volume on
the complementary retained-edge basis under its unchanged source reader. -/
theorem measurePreserving_originalRetainedReader (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (d : ℕ) :
    MeasurePreserving (originalRetainedReader hpath presentations selection d)
      ((originalVectorBlockMeasure hpath hacyclic selection d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (volume : Measure (RetainedVectorEdge hpath presentations selection → PhasePoint d)) := by
  have expanded := measurePreserving_expandRoots hpath hacyclic selection d
  have composite : MeasurePreserving
      (originalRetainedReader hpath presentations selection d ∘ expandRoots hpath selection d)
      (((volume : Measure (OriginalUntouchedStar hpath selection → PhasePoint d)).prod
        (volume : Measure (AffectedOriginalClass hpath selection → PhasePoint d))).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      (volume : Measure (RetainedVectorEdge hpath presentations selection → PhasePoint d)) := by
    rw [originalRetainedReader_expandRoots hpath hacyclic presentations selection d]
    exact measurePreserving_rootPhaseEquiv hpath hacyclic presentations selection d
  have result := composite.map_of_comp
    (measurable_originalRetainedReader hpath presentations selection d) expanded.measurable
  rwa [expanded.map_eq] at result

end

end Boltzmann.Molecule.ActualVectorRootBasisTransport
