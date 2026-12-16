module

public import Boltzmann.HardSphere.ComponentRestrictionPossibleOverlapOrder
public import Boltzmann.Combinatorics.RootedPenroseInducedCarrier
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.HardSphere.ComponentRestrictionExternalRoots

/-!
# Actual physical rooted graph of a component restriction

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47. The physical local graph is defined from actual local raw
edges and their actual complete-component owners. Its root map reads the
actual local line carrying each surviving external label in [s]. Neither
graph is defined by pulling back the Penrose selection algorithm.

For any selected region of original base C-components, the genuine
component, all-possible-pair, and external-root equivalences identify this
physical data with the existing generic induced data. The endpoint square
holds in Sym2 of the selected component subtype, and the root square holds
in that subtype itself. Original raw edge identities, physical pair order,
root labels, and numeric root order remain unchanged. No competing global
order instance is introduced. The generalized graph and rooted data also
have exact bridges back to the existing full-base definitions.

The static adapter requires no connectivity closure or regularity. It does
NOT assert selection or AL-prime naturality on differently named carriers.
The separate generic induced selection/AL-prime theorems additionally use
closure under the input/forest graph and Case-1 smallness; none is hidden
as an alignment premise here. No multiplier or operator identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

/-! Explicit local finite carriers, without exporting competing instances. -/

@[reducible] private def physicalComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _

@[reducible] private def physicalPossibleOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _

@[reducible] private def physicalExternalRootLineFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _

attribute [local instance] physicalComponentFintype physicalPossibleOverlapFintype
  physicalExternalRootLineFintype

/-- The graph of ALL actual canonically oriented raw-edge pairs in different
complete components of the supplied labeled molecule. -/
def definition510LabeledPossibleOverlapGraph (M : LabeledMolecule) :
    FiniteUndirectedMultigraph M.data.incidence.MoleculeComponent
      (Definition510LabeledPossibleOverlap M) where
  endpoints overlap := Sym2.mk
    (M.data.incidence.moleculeComponentOfEdge overlap.1.1.1)
    (M.data.incidence.moleculeComponentOfEdge overlap.1.1.2)

/-- The physical rooted data reads component ownership directly from actual
raw edges and actual externally-root-labeled lines of the molecule. -/
def definition510LabeledRootedTruncatedPenroseData (M : LabeledMolecule) (s : ℕ) :
    RootedTruncatedPenroseData M.data.incidence.MoleculeComponent
      (Definition510LabeledPossibleOverlap M) (Definition510ExternalRootLine M s) where
  clusterGraph := definition510LabeledPossibleOverlapGraph M
  rootCluster root := M.data.incidence.moleculeComponentOfLine
    M.wellFormed.lineEndWellFormed root.1

/-- The full-base physical graph is literally the original possible graph. -/
@[simp] theorem definition510LabeledPossibleOverlapGraph_fullBase
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell) :
    definition510LabeledPossibleOverlapGraph (definition510BaseLabeledMolecule base) =
      definition510PossibleOverlapGraph base := rfl

/-- On a full base, actual external root lines correspond to the ORIGINAL
root labels, with inverse exactly the existing physical root-line reader. -/
def definition510FullBaseExternalRootLineEquiv
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N) :
    Definition510ExternalRootLine (definition510BaseLabeledMolecule base) s ≃
      Definition510Root s where
  toFun line := ⟨definition510BaseLineLabeling base line.1, line.2⟩
  invFun root := ⟨definition510RootLine base s_le_N root, by
    change definition510BaseLineLabeling base
      (definition510RootLine base s_le_N root) ∈ Finset.Icc 1 s
    have hlabel : definition510BaseLineLabeling base
        (definition510RootLine base s_le_N root) = root.1 :=
      definition510RootLine_particleLabel base s_le_N root
    rw [hlabel]
    exact root.2⟩
  left_inv line := by
    apply Subtype.ext
    apply (definition510BaseLineLabeling base).injective
    exact definition510RootLine_particleLabel base s_le_N
      ⟨definition510BaseLineLabeling base line.1, line.2⟩
  right_inv root := by
    apply Subtype.ext
    exact definition510RootLine_particleLabel base s_le_N root

@[simp] theorem definition510FullBaseExternalRootLineEquiv_val
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (line : Definition510ExternalRootLine (definition510BaseLabeledMolecule base) s) :
    (definition510FullBaseExternalRootLineEquiv base s_le_N line).1 =
      (definition510BaseLabeledMolecule base).labels line.1 := rfl

/-- Exact old full-base DATA bridge, not merely equality of graph endpoints:
after the literal root-line/label equivalence, both stored fields are the
original definition. The graph and possible-edge carriers are unchanged. -/
theorem definition510LabeledRootedTruncatedPenroseData_fullBase
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N) :
    ({ clusterGraph := (definition510LabeledRootedTruncatedPenroseData
          (definition510BaseLabeledMolecule base) s).clusterGraph
       rootCluster := fun root =>
         (definition510LabeledRootedTruncatedPenroseData
           (definition510BaseLabeledMolecule base) s).rootCluster
             ((definition510FullBaseExternalRootLineEquiv base s_le_N).symm root) } :
      RootedTruncatedPenroseData (Definition510BaseCluster base)
        (Definition510PossibleOverlap base) (Definition510Root s)) =
      definition510RootedTruncatedPenroseData base s_le_N := rfl

/-- The generic internal-endpoint predicate is exactly independent survival
of BOTH original raw edges, without any selected-forest condition. -/
theorem definition510PossibleOverlap_endpoints_selected_iff
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (selected : Finset base.1.data.incidence.MoleculeComponent)
    (overlap : Definition510PossibleOverlap base) :
    (∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap,
      component ∈ selected) ↔
      overlap.firstEdge ∈ base.1.data.edgesInMoleculeComponents selected ∧
      overlap.secondEdge ∈ base.1.data.edgesInMoleculeComponents selected := by
  constructor
  · intro internal
    constructor
    · apply (base.1.data.mem_edgesInMoleculeComponents_iff selected _).mpr
      exact internal _ (Sym2.mem_mk_left _ _)
    · apply (base.1.data.mem_edgesInMoleculeComponents_iff selected _).mpr
      exact internal _ (Sym2.mem_mk_right _ _)
  · rintro ⟨first, second⟩ component member
    change component ∈ Sym2.mk
      (base.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
      (base.1.data.incidence.moleculeComponentOfEdge overlap.secondEdge) at member
    rw [Sym2.mem_iff] at member
    rcases member with rfl | rfl
    · exact (base.1.data.mem_edgesInMoleculeComponents_iff selected _).mp first
    · exact (base.1.data.mem_edgesInMoleculeComponents_iff selected _).mp second

/-- This bridge changes only membership proofs, retaining the same original
possible-overlap identity and both of its ordered raw edges. -/
def definition510PossibleOverlapSelectedEdgeEquivInduced
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (selected : Finset base.1.data.incidence.MoleculeComponent) :
    {overlap : Definition510PossibleOverlap base //
      overlap.firstEdge ∈ base.1.data.edgesInMoleculeComponents selected ∧
      overlap.secondEdge ∈ base.1.data.edgesInMoleculeComponents selected} ≃
    {overlap : Definition510PossibleOverlap base //
      ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap,
        component ∈ selected} where
  toFun overlap := ⟨overlap.1,
    (definition510PossibleOverlap_endpoints_selected_iff base selected overlap.1).mpr
      overlap.2⟩
  invFun overlap := ⟨overlap.1,
    (definition510PossibleOverlap_endpoints_selected_iff base selected overlap.1).mp
      overlap.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule} {s_le_N : s ≤ N}
    {selected : Finset base.1.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization base.1.data target.data selected)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) =
      definition510BaseLineLabeling base line.1)

/-- ALL physical local pairs, with exact raw-edge decoder, are the generic
induced possible-edge carrier. The target fiber is independently defined. -/
def definition510RestrictionPossibleOverlapEquivInduced :
    Definition510LabeledPossibleOverlap target ≃
      {overlap : Definition510PossibleOverlap base //
        ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap,
          component ∈ selected} :=
  (definition510LabeledPossibleOverlapEquivSelectedSource
    (source := definition510BaseLabeledMolecule base) restriction labels).trans
      (definition510PossibleOverlapSelectedEdgeEquivInduced base selected)

/-- The induced index keeps the SAME original ordered raw-edge pair. -/
@[simp] theorem definition510RestrictionPossibleOverlapEquivInduced_val
    (overlap : Definition510LabeledPossibleOverlap target) :
    (definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap).1.1.1 =
      ((restriction.edgeEquiv.symm overlap.1.1.1).1,
        (restriction.edgeEquiv.symm overlap.1.1.2).1) := rfl

/-- The endpoint square holds in the actual selected component subtype,
with the orientation required by the existing multigraph isomorphism API. -/
theorem definition510RestrictionPossibleOverlapEquivInduced_endpoints
    (s_le_N : s ≤ N) (overlap : Definition510LabeledPossibleOverlap target) :
    ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
      ).clusterGraph.endpoints
        (definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap) =
      Sym2.map restriction.moleculeComponentEquivSelectedSource
        ((definition510LabeledPossibleOverlapGraph target).endpoints overlap) := by
  apply Sym2.map.injective Subtype.val_injective
  calc
    Sym2.map Subtype.val
        (((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
          ).clusterGraph.endpoints
            (definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap)) =
        (definition510PossibleOverlapGraph base).endpoints
          (definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap).1 :=
      (definition510RootedTruncatedPenroseData base s_le_N).inducedOn_endpoints_map
        selected (definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap)
    _ = Sym2.mk
        (base.1.data.incidence.moleculeComponentOfEdge
          (restriction.edgeEquiv.symm overlap.1.1.1).1)
        (base.1.data.incidence.moleculeComponentOfEdge
          (restriction.edgeEquiv.symm overlap.1.1.2).1) := rfl
    _ = Sym2.map Subtype.val
        (Sym2.map restriction.moleculeComponentEquivSelectedSource
          ((definition510LabeledPossibleOverlapGraph target).endpoints overlap)) := by
      simp only [definition510LabeledPossibleOverlapGraph, Sym2.map_mk,
        restriction.moleculeComponentEquivSelectedSource_moleculeComponentOfEdge]

/-- Genuine component and all-pair equivalences form an exact multigraph
isomorphism for ANY selected base-component region. -/
def definition510RestrictionPhysicalGraphIso
    (s_le_N : s ≤ N) :
    FiniteUndirectedMultigraphIso (definition510LabeledPossibleOverlapGraph target)
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
        ).clusterGraph where
  vertexEquiv := restriction.moleculeComponentEquivSelectedSource
  edgeEquiv := definition510RestrictionPossibleOverlapEquivInduced restriction labels
  endpoints_map := definition510RestrictionPossibleOverlapEquivInduced_endpoints
    restriction labels s_le_N

/-- The exact ROOT square for these same data and same actual component
equivalence. Original roots retain labels and multiplicity within a cluster. -/
theorem definition510RestrictionPhysicalRootSquare
    (line : Definition510ExternalRootLine target s) :
    (definition510RestrictionPhysicalGraphIso restriction labels s_le_N).vertexEquiv
        ((definition510LabeledRootedTruncatedPenroseData target s).rootCluster line) =
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected).rootCluster
        (definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
          restriction labels line) :=
  definition510RestrictionExternalRootEquiv_component
    (s_le_N := s_le_N) restriction labels line

/-- The exact physical pair order matches the induced original order;
this does not introduce a second global order on the generalized carrier. -/
theorem definition510RestrictionPossibleOverlapEquivInduced_precedes_iff
    (first second : Definition510LabeledPossibleOverlap target) :
    Definition510LabeledPossibleOverlapPrecedes target first second ↔
      (definition510RestrictionPossibleOverlapEquivInduced restriction labels first).1 <
        (definition510RestrictionPossibleOverlapEquivInduced restriction labels second).1 :=
  definition510LabeledPossibleOverlapPrecedes_iff_selectedSource
    (source := definition510BaseLabeledMolecule base) restriction labels first second

/-- The unconditionally constructed canonical local graph is isomorphic to
the generic induced graph, with no connectivity or regularity premise. -/
def definition510CanonicalRestrictionPhysicalGraphIso
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent) :
    letI : Fintype
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected).data.incidence.MoleculeComponent :=
      Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected)) := Fintype.ofFinite _
    FiniteUndirectedMultigraphIso
      (definition510LabeledPossibleOverlapGraph
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          (definition510BaseLabeledMolecule base) selected))
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
        ).clusterGraph := by
  letI : Fintype
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected).data.incidence.MoleculeComponent :=
    Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected)) := Fintype.ofFinite _
  let h := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected
  let realization := ComponentRestrictionConstruction.realizationOfWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected h
  exact definition510RestrictionPhysicalGraphIso (N := N) (ell := ell) (s := s)
    (base := base)
    (target := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      (definition510BaseLabeledMolecule base) selected)
    (selected := selected) realization
    (fun line => ComponentRestrictionConstruction.componentRestrictionLabeling_naming
      (definition510BaseLabeledMolecule base) selected line) s_le_N

/-- The canonical physical graph isomorphism and canonical external-root
equivalence commute with the two actual rooted-data maps. -/
theorem definition510CanonicalRestrictionPhysicalRootSquare
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent)
    (line : Definition510ExternalRootLine
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected) s) :
    letI : Fintype (Definition510ExternalRootLine
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected) s) := Fintype.ofFinite _
    letI : Fintype
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected).data.incidence.MoleculeComponent :=
      Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected)) := Fintype.ofFinite _
    (definition510CanonicalRestrictionPhysicalGraphIso base s_le_N selected).vertexEquiv
        ((definition510LabeledRootedTruncatedPenroseData
          (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
            (definition510BaseLabeledMolecule base) selected) s).rootCluster line) =
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected).rootCluster
        (definition510CanonicalRestrictionExternalRootEquiv base s_le_N selected line) := by
  letI : Fintype (Definition510ExternalRootLine
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected) s) := Fintype.ofFinite _
  letI : Fintype
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected).data.incidence.MoleculeComponent :=
    Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected)) := Fintype.ofFinite _
  let h := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected
  let realization := ComponentRestrictionConstruction.realizationOfWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected h
  exact definition510RestrictionPhysicalRootSquare (N := N) (ell := ell) (s := s)
    (base := base)
    (target := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      (definition510BaseLabeledMolecule base) selected)
    (selected := selected) (s_le_N := s_le_N) realization
    (fun current => ComponentRestrictionConstruction.componentRestrictionLabeling_naming
      (definition510BaseLabeledMolecule base) selected current) line

end

end Boltzmann.HardSphere
