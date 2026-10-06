module

public import Boltzmann.HardSphere.ComponentRestrictionPhysicalGraph
public import Boltzmann.HardSphere.PhysicalRestrictionOrders
public import Boltzmann.Combinatorics.RootedPenroseCarrierIso

/-!
# Actual physical restriction as an ordered rooted-carrier isomorphism

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47. Both rooted data values already exist independently: the
physical local data reads actual raw-edge and root-line ownership, whereas
the target is the original generic induced data. Their primitive squares
are the proved actual component/pair/root squares, not algorithm-alignment
premises. The ALL-pair map retains original raw edge identities, and both
orders are the literal physical label/serial-edge and numeric-root orders.

The explicit finite instances are the SAME Fintype.ofFinite values used by
the physical graph definitions. All instance attributes here are local;
physical orders remain explicit values and no global instance is added.
The canonical consumer has no extra alignment, labeling, closure, or
regularity premise. Exact rooted vertex-fiber and cardinality consumers
follow from the independently proved generic carrier-isomorphism API.

No selection, distance, chosen-parent, forbidden-set, AL-prime, multiplier,
or operator naturality is claimed by this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

@[reducible] private def carrierIsoComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _

@[reducible] private def carrierIsoPossibleOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _

@[reducible] private def carrierIsoExternalRootLineFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _

attribute [local instance] carrierIsoComponentFintype carrierIsoPossibleOverlapFintype
  carrierIsoExternalRootLineFintype

/-- The proof-only bridge to the induced edge carrier also preserves the
inherited original order, since its original edge value does not change. -/
def definition510PossibleOverlapSelectedEdgeOrderIsoInduced
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (selected : Finset base.1.data.incidence.MoleculeComponent) :
    {overlap : Definition510PossibleOverlap base //
      overlap.firstEdge ∈ base.1.data.edgesInMoleculeComponents selected ∧
      overlap.secondEdge ∈ base.1.data.edgesInMoleculeComponents selected} ≃o
    {overlap : Definition510PossibleOverlap base //
      ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap,
        component ∈ selected} where
  toEquiv := definition510PossibleOverlapSelectedEdgeEquivInduced base selected
  map_rel_iff' := Iff.rfl

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule}
    {selected : Finset base.1.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization base.1.data target.data selected)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) =
      definition510BaseLineLabeling base line.1)

/-- The actual ALL-pair decoder is ordered on the exact generic induced
edge carrier, not merely on a freely supplied finite presentation. -/
def definition510RestrictionPossibleOverlapOrderIsoInduced :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    Definition510LabeledPossibleOverlap target ≃o
      {overlap : Definition510PossibleOverlap base //
        ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap,
          component ∈ selected} := by
  letI := definition510LabeledPossibleOverlapLinearOrder
    (definition510BaseLabeledMolecule base)
  letI := definition510LabeledPossibleOverlapLinearOrder target
  exact (definition510RestrictionPossibleOverlapOrderIso
      (source := definition510BaseLabeledMolecule base)
      (target := target) (components := selected) restriction labels).trans
    (definition510PossibleOverlapSelectedEdgeOrderIsoInduced base selected)

/-- Forgetting order gives precisely the already proved actual induced
pair equivalence, retaining both original ordered raw-edge identities. -/
theorem definition510RestrictionPossibleOverlapOrderIsoInduced_toEquiv :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    (definition510RestrictionPossibleOverlapOrderIsoInduced restriction labels).toEquiv =
      definition510RestrictionPossibleOverlapEquivInduced restriction labels := rfl

/-- The concrete primitive-only ordered carrier isomorphism from ACTUAL
physical local rooted data to the original generic induced data. -/
def definition510RestrictionPhysicalCarrierIso (s_le_N : s ≤ N) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    RootedTruncatedPenroseData.CarrierIso
      (definition510LabeledRootedTruncatedPenroseData target s)
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected) := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  refine
    { vertexEquiv := restriction.moleculeComponentEquivSelectedSource
      edgeOrderIso := definition510RestrictionPossibleOverlapOrderIsoInduced restriction labels
      rootOrderIso := definition510RestrictionExternalRootOrderIso
        (base := base) (target := target) (s_le_N := s_le_N) restriction labels
      endpoints_map := ?_
      rootCluster_map := ?_ }
  · intro overlap
    exact definition510RestrictionPossibleOverlapEquivInduced_endpoints
      restriction labels s_le_N overlap
  · intro root
    exact (definition510RestrictionPhysicalRootSquare
      (s_le_N := s_le_N) restriction labels root).symm

/-- The bundled vertex map remains the genuine actual component decoder. -/
@[simp] theorem definition510RestrictionPhysicalCarrierIso_vertex
    (s_le_N : s ≤ N) (component : target.data.incidence.MoleculeComponent) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N).vertexEquiv component =
      restriction.moleculeComponentEquivSelectedSource component := rfl

/-- The bundled edge map retains BOTH actual original raw edges. -/
@[simp] theorem definition510RestrictionPhysicalCarrierIso_edge_val
    (s_le_N : s ≤ N) (overlap : Definition510LabeledPossibleOverlap target) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    ((definition510RestrictionPhysicalCarrierIso restriction labels s_le_N).edgeOrderIso
      overlap).1.1.1 =
      ((restriction.edgeEquiv.symm overlap.1.1.1).1,
        (restriction.edgeEquiv.symm overlap.1.1.2).1) := rfl

/-- The bundled root map still reads the literal physical label, not a
compressed root number or an intrinsic-root surrogate. -/
@[simp] theorem definition510RestrictionPhysicalCarrierIso_root_val
    (s_le_N : s ≤ N) (root : Definition510ExternalRootLine target s) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    ((definition510RestrictionPhysicalCarrierIso restriction labels s_le_N).rootOrderIso root
      ).1.1 = target.labels root.1 := rfl

/-- Forgetting the orders and root map recovers the SAME actual static
multigraph isomorphism, not merely an isomorphic substitute. -/
theorem definition510RestrictionPhysicalCarrierIso_clusterGraphIso
    (s_le_N : s ≤ N) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N).clusterGraphIso =
      definition510RestrictionPhysicalGraphIso restriction labels s_le_N := rfl

/-- The complete rooted vertex fibers of the two actual finite-edge graphs
are equivalent via the same actual component decoder. No closure is needed:
the target is the independently existing induced data with the mapped set. -/
def definition510RestrictionPhysicalRootComponentVertexEquiv
    (s_le_N : s ≤ N) (G : Finset (Definition510LabeledPossibleOverlap target))
    (root : Definition510ExternalRootLine target s) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    {component : target.data.incidence.MoleculeComponent //
      component ∈ (definition510LabeledRootedTruncatedPenroseData target s
        ).rootComponentVertices G root} ≃
    {component : {original : Definition510BaseCluster base // original ∈ selected} //
      component ∈ ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
        ).rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root)} := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  exact (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    ).rootComponentVertexEquiv G root

/-- Reading the rooted-fiber equivalence returns precisely the actual
component restriction decoder of its original local component. -/
@[simp] theorem definition510RestrictionPhysicalRootComponentVertexEquiv_val
    (s_le_N : s ≤ N) (G : Finset (Definition510LabeledPossibleOverlap target))
    (root : Definition510ExternalRootLine target s)
    (component : {component : target.data.incidence.MoleculeComponent //
      component ∈ (definition510LabeledRootedTruncatedPenroseData target s
        ).rootComponentVertices G root}) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    (definition510RestrictionPhysicalRootComponentVertexEquiv restriction labels
      s_le_N G root component).1 =
      restriction.moleculeComponentEquivSelectedSource component.1 := rfl

/-- Equal rooted component sizes are a consequence of the exact vertex
fiber equivalence, not a supplied capacity or algorithm premise. -/
theorem definition510RestrictionPhysicalRootComponent_card_eq
    (s_le_N : s ≤ N) (G : Finset (Definition510LabeledPossibleOverlap target))
    (root : Definition510ExternalRootLine target s) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    (((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
      ).rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root)).card =
      ((definition510LabeledRootedTruncatedPenroseData target s).rootComponentVertices
        G root).card := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  exact (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    ).rootComponentVertices_card_eq G root

/-- For the actual canonical restriction, the ordered rooted-carrier
isomorphism requires NO extra label, alignment, closure, or regularity premise. -/
def definition510CanonicalRestrictionPhysicalCarrierIso
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent) :
    let localM := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      (definition510BaseLabeledMolecule base) selected
    letI : Fintype localM.data.incidence.MoleculeComponent := Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap localM) := Fintype.ofFinite _
    letI : Fintype (Definition510ExternalRootLine localM s) := Fintype.ofFinite _
    letI := definition510LabeledPossibleOverlapLinearOrder localM
    letI := definition510ExternalRootLineLinearOrder localM s
    RootedTruncatedPenroseData.CarrierIso
      (definition510LabeledRootedTruncatedPenroseData localM s)
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected) := by
  let localM := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
    (definition510BaseLabeledMolecule base) selected
  letI : Fintype localM.data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap localM) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine localM s) := Fintype.ofFinite _
  letI := definition510LabeledPossibleOverlapLinearOrder localM
  letI := definition510ExternalRootLineLinearOrder localM s
  let h := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected
  let realization := ComponentRestrictionConstruction.realizationOfWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected h
  exact definition510RestrictionPhysicalCarrierIso (N := N) (ell := ell) (s := s)
    (base := base) (target := localM) (selected := selected) realization
    (fun line => ComponentRestrictionConstruction.componentRestrictionLabeling_naming
      (definition510BaseLabeledMolecule base) selected line) s_le_N

end

end Boltzmann.HardSphere
