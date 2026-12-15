module

public import Boltzmann.HardSphere.Section5ActualAEInteractionPresentation
public import Boltzmann.HardSphere.Section5TopologicalPenroseSource
public import Boltzmann.HardSphere.Section5PhysicalPenroseAllowedNaturality

/-!
# Original actual Penrose factors on physical source presentations

The existing complete-restriction comparison constructs the isomorphism
between the independently canonical components. Its original line and
edge readers identify the actual component events and precise overlap
edges. The full original AL multiplier then uses the published ordered
Penrose allowed-set transport of the physical source isomorphism.

This is pointwise physical-presentation invariance of actual factors,
including their neutral off-support values. The relation preserves every
physical label; no coarser root-label quotient or output operator identity
is asserted by these factor theorems. Body consumers reuse the same physical
component isomorphisms, line/edge readers and allowed-set transport; the
original stronger factor statements and their proofs remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

private abbrev componentRestriction {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (edge : base.1.data.incidence.Edge) :=
  definition55Canonical_componentRestriction base
    (definition510Equation527ComponentIndexOfEdge (definition55CanonicalIndexedComponentFamily base) edge)

private theorem componentSet_map {N ell : ℕ}
    {source target : Definition55FullOneLayerCMolecule N ell}
    (iso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule source)
      (definition510BaseLabeledMolecule target))
    {edge : source.1.data.incidence.Edge} {edge' : target.1.data.incidence.Edge}
    (edgeMap : iso.dataIso.incidenceIso.edgeEquiv edge = edge') :
    ({((definition55CanonicalIndexedComponentFamily source).componentEquiv
      (definition510Equation527ComponentIndexOfEdge (definition55CanonicalIndexedComponentFamily source) edge))} :
      Finset source.1.data.incidence.MoleculeComponent).map iso.exactComponentEquiv.toEmbedding =
    {(definition55CanonicalIndexedComponentFamily target).componentEquiv
      (definition510Equation527ComponentIndexOfEdge (definition55CanonicalIndexedComponentFamily target) edge')} := by
  simp only [definition510Equation527ComponentIndexOfEdge, Equiv.apply_symm_apply]
  change Finset.map iso.dataIso.incidenceIso.moleculeComponentEquiv.toEmbedding
    {source.1.data.incidence.moleculeComponentOfEdge edge} =
      {target.1.data.incidence.moleculeComponentOfEdge edge'}
  exact (Finset.map_singleton iso.dataIso.incidenceIso.moleculeComponentEquiv.toEmbedding
    (source.1.data.incidence.moleculeComponentOfEdge edge)).trans
      (congrArg (fun component => ({component} : Finset _))
        ((iso.exactComponentEquiv_componentOfEdge edge).trans
          (congrArg target.1.data.incidence.moleculeComponentOfEdge edgeMap)))

private def componentIso {N ell : ℕ}
    {source target : Definition55FullOneLayerCMolecule N ell}
    (iso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule source)
      (definition510BaseLabeledMolecule target))
    {edge : source.1.data.incidence.Edge} {edge' : target.1.data.incidence.Edge}
    (edgeMap : iso.dataIso.incidenceIso.edgeEquiv edge = edge') :
    MoleculeDataIso (componentMolecule source edge).data (componentMolecule target edge').data :=
  iso.section5RealizationDataIso _ _ (componentSet_map iso edgeMap)
    (componentRestriction source edge) (componentRestriction target edge')

private theorem componentIso_labels {N ell : ℕ}
    {source target : Definition55FullOneLayerCMolecule N ell}
    (iso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule source)
      (definition510BaseLabeledMolecule target))
    {edge : source.1.data.incidence.Edge} {edge' : target.1.data.incidence.Edge}
    (edgeMap : iso.dataIso.incidenceIso.edgeEquiv edge = edge')
    (line : (componentMolecule source edge).data.incidence.Line) :
    (componentMolecule target edge').particleLabel
        ((componentIso iso edgeMap).incidenceIso.lineEquiv line) =
      (componentMolecule source edge).particleLabel line := by
  let moved := (componentIso iso edgeMap).incidenceIso.lineEquiv line
  have right := definition55Canonical_componentLineLabel target _
    ((componentRestriction target edge').lineEquiv.symm moved)
  have left := definition55Canonical_componentLineLabel source _
    ((componentRestriction source edge).lineEquiv.symm line)
  simp only [Equiv.apply_symm_apply] at right left
  rw [right]
  have reader := iso.section5RealizationDataIso_lineReader _ _ (componentSet_map iso edgeMap)
    (componentRestriction source edge) (componentRestriction target edge') line
  change ((componentRestriction target edge').lineEquiv.symm moved).1 =
    iso.dataIso.incidenceIso.lineEquiv ((componentRestriction source edge).lineEquiv.symm line).1 at reader
  rw [reader]
  apply Subtype.ext
  change (definition510BaseLabeledMolecule target).labels
      (iso.dataIso.incidenceIso.lineEquiv ((componentRestriction source edge).lineEquiv.symm line).1) = _
  rw [iso.label_map]
  exact congrArg Subtype.val left.symm

private theorem componentIso_edge {N ell : ℕ}
    {source target : Definition55FullOneLayerCMolecule N ell}
    (iso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule source)
      (definition510BaseLabeledMolecule target))
    {edge : source.1.data.incidence.Edge} {edge' : target.1.data.incidence.Edge}
    (edgeMap : iso.dataIso.incidenceIso.edgeEquiv edge = edge') :
    (componentIso iso edgeMap).incidenceIso.edgeEquiv (componentEdge source edge) =
      componentEdge target edge' := by
  apply (componentRestriction target edge').edgeEquiv.symm.injective
  apply Subtype.ext
  have reader := iso.section5RealizationDataIso_edgeReader _ _ (componentSet_map iso edgeMap)
    (componentRestriction source edge) (componentRestriction target edge') (componentEdge source edge)
  have first : ((componentRestriction source edge).edgeEquiv.symm (componentEdge source edge)).1 = edge := by
    simp only [componentEdge, componentRestriction, Equiv.symm_apply_apply]
  have second : ((componentRestriction target edge').edgeEquiv.symm (componentEdge target edge')).1 = edge' := by
    simp only [componentEdge, componentRestriction, Equiv.symm_apply_apply]
  exact reader.trans ((congrArg iso.dataIso.incidenceIso.edgeEquiv first).trans (edgeMap.trans second.symm))

/-- Actual possible-overlap events agree under complete physical base
isomorphism and the original exact two-edge correspondence. -/
theorem possibleOverlapInteraction_presentation_iff
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    {source target : Definition55FullOneLayerCMolecule N ell}
    (iso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule source)
      (definition510BaseLabeledMolecule target))
    (overlap : Definition510PossibleOverlap source) (overlap' : Definition510PossibleOverlap target)
    (firstEdge : iso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge = overlap'.firstEdge)
    (secondEdge : iso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge = overlap'.secondEdge)
    (initial : Definition51FullConfiguration d N) :
    PossibleOverlapInteraction source hd positive Lambda Gamma tau overlap initial ↔
      PossibleOverlapInteraction target hd positive Lambda Gamma tau overlap' initial := by
  have events := exists_edgeInteraction_iso_iff (hd := hd) (positive := positive)
    (Lambda := Lambda) (Gamma := Gamma) (tau := tau) (initial := initial)
    (source := possibleOverlapMolecules source overlap) (target := possibleOverlapMolecules target overlap')
    (componentIso iso firstEdge) (componentIso_labels iso firstEdge)
    (componentIso iso secondEdge) (componentIso_labels iso secondEdge)
    (componentEdge source overlap.firstEdge) (componentEdge source overlap.secondEdge)
  apply events.trans
  apply exists_congr
  intro context
  exact iff_of_eq (congrArg₂ (EdgeInteraction context)
    (componentIso_edge iso firstEdge) (componentIso_edge iso secondEdge))

/-- The literal actual noninteraction factors, including neutral values
off support, are pointwise independent of physical source presentation. -/
theorem possibleOverlapNoninteractionFactor_presentation_eq
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    {source target : Definition55FullOneLayerCMolecule N ell}
    (iso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule source)
      (definition510BaseLabeledMolecule target))
    (overlap : Definition510PossibleOverlap source) (overlap' : Definition510PossibleOverlap target)
    (firstEdge : iso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge = overlap'.firstEdge)
    (secondEdge : iso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge = overlap'.secondEdge)
    (initial : Definition51FullConfiguration d N) :
    possibleOverlapNoninteractionFactor source hd positive Lambda Gamma tau overlap initial =
      possibleOverlapNoninteractionFactor target hd positive Lambda Gamma tau overlap' initial := by
  unfold possibleOverlapNoninteractionFactor
  rw [propext (possibleOverlapInteraction_presentation_iff hd positive Lambda Gamma tau
    iso overlap overlap' firstEdge secondEdge initial)]

/-- The complete actual original AL product descends along the existing
physical source-presentation relation, retaining regular and error forests
and all discarded-component factors. No factor or allowed-set law is assumed. -/
theorem allowedNoninteractionMultiplier_presentation_eq
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0)
    {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second)
    (initial : Definition51FullConfiguration d N) :
    allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase first.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two first.2.1 initial =
      allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase second.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two second.2.1 initial := by
  unfold allowedNoninteractionMultiplier
  apply Finset.prod_equiv iso.overlapEquiv (fun overlap => iso.section5_allowed_mem_iff two overlap)
  intro overlap _
  exact possibleOverlapNoninteractionFactor_presentation_eq hd positive parameters.Lambda parameters.Gamma tau
    iso.baseIso overlap (iso.overlapEquiv overlap) (iso.firstEdge_map overlap) (iso.secondEdge_map overlap) initial

namespace Topological

/-- Actual possible-overlap events agree under complete physical base
isomorphism and the original exact two-edge correspondence. -/
theorem possibleOverlapInteraction_presentation_iff
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    {source target : Definition55FullOneLayerCMolecule N ell}
    (iso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule source)
      (definition510BaseLabeledMolecule target))
    (overlap : Definition510PossibleOverlap source) (overlap' : Definition510PossibleOverlap target)
    (firstEdge : iso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge = overlap'.firstEdge)
    (secondEdge : iso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge = overlap'.secondEdge)
    (initial : Definition51FullConfiguration d N) :
    PossibleOverlapInteraction source hd positive Lambda Gamma tau overlap initial ↔
      PossibleOverlapInteraction target hd positive Lambda Gamma tau overlap' initial := by
  have events := exists_edgeInteraction_iso_iff (hd := hd) (positive := positive)
    (Lambda := Lambda) (Gamma := Gamma) (tau := tau) (initial := initial)
    (source := possibleOverlapMolecules source overlap) (target := possibleOverlapMolecules target overlap')
    (componentIso iso firstEdge) (componentIso_labels iso firstEdge)
    (componentIso iso secondEdge) (componentIso_labels iso secondEdge)
    (componentEdge source overlap.firstEdge) (componentEdge source overlap.secondEdge)
  apply events.trans
  apply exists_congr
  intro context
  exact iff_of_eq (congrArg₂ (EdgeInteraction context)
    (componentIso_edge iso firstEdge) (componentIso_edge iso secondEdge))

/-- The literal actual noninteraction factors, including neutral values
off support, are pointwise independent of physical source presentation. -/
theorem possibleOverlapNoninteractionFactor_presentation_eq
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    {source target : Definition55FullOneLayerCMolecule N ell}
    (iso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule source)
      (definition510BaseLabeledMolecule target))
    (overlap : Definition510PossibleOverlap source) (overlap' : Definition510PossibleOverlap target)
    (firstEdge : iso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge = overlap'.firstEdge)
    (secondEdge : iso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge = overlap'.secondEdge)
    (initial : Definition51FullConfiguration d N) :
    possibleOverlapNoninteractionFactor source hd positive Lambda Gamma tau overlap initial =
      possibleOverlapNoninteractionFactor target hd positive Lambda Gamma tau overlap' initial := by
  unfold possibleOverlapNoninteractionFactor
  rw [propext (possibleOverlapInteraction_presentation_iff hd positive Lambda Gamma tau
    iso overlap overlap' firstEdge secondEdge initial)]

/-- The complete actual original AL product descends along the existing
physical source-presentation relation, retaining regular and error forests
and all discarded-component factors. No factor or allowed-set law is assumed. -/
theorem allowedNoninteractionMultiplier_presentation_eq
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0)
    {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second)
    (initial : Definition51FullConfiguration d N) :
    allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase first.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two first.2.1 initial =
      allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase second.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two second.2.1 initial := by
  unfold allowedNoninteractionMultiplier
  apply Finset.prod_equiv iso.overlapEquiv (fun overlap => iso.section5_allowed_mem_iff two overlap)
  intro overlap _
  exact possibleOverlapNoninteractionFactor_presentation_eq hd positive parameters.Lambda parameters.Gamma tau
    iso.baseIso overlap (iso.overlapEquiv overlap) (iso.firstEdge_map overlap) (iso.secondEdge_map overlap) initial

end Topological

end
end Boltzmann.HardSphere.Section5ActualAE
