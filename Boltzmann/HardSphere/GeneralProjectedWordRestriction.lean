module

public import Boltzmann.HardSphere.GeneralProjectedWordComponentClosure
public import Boltzmann.HardSphere.GeneralProjectedWordPorts
public import Boltzmann.HardSphere.CanonicalCollisionWordMoleculeData
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionTargetIso

/-!
# Actual complete-component restriction of general projected collision words

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.8, the final
all-O-deletion paragraph of Definition 3.17, and Definition 5.14.

The source and target here are the independently constructed canonical
collision-WORD molecule data of the ambient trajectory and its actual
component projection. The selected components are components of the
ambient WORD, not components copied from the original O-containing source.
The existing actual atom, edge, port and physical-particle maps give an
exact isomorphism to the canonical whole-component restriction. Every
layer, lifespan, endpoint and initial-link field is included.

Both words use the SAME explicitly supplied wordEll, positive layer width
and closed horizon bound. These parameters are not identified with the
original prescribed molecule's layer parameters. Closed layers allow zero
and grid events; the common strict query excludes query-time collisions.
Untouched lines and empty words are included. No no-grid, containment,
orientation, local-oracle acceptance or associated-flow premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem portRetained_iff_atomRetained
    (source : MoleculeData) (components : Finset source.incidence.MoleculeComponent)
    (port : source.incidence.Port) :
    port ∈ source.portsInMoleculeComponents components ↔
      source.incidence.portAtom port ∈ source.atomsInMoleculeComponents components := by
  constructor
  · intro member
    exact (ComponentRestrictionPort.atom
      (⟨port, member⟩ : ComponentRestrictionPort source components)).2
  · intro member
    exact (ComponentRestrictionConstruction.portAtRetainedAtom components
      (⟨source.incidence.portAtom port, member⟩ : ComponentRestrictionAtom source components)
      port rfl).2

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (wordEll : ℕ) (wordEllPositive : 1 ≤ wordEll)
    (layerWidth : PositiveLayerWidth)
    (queryBound : query ≤ (wordEll : ℝ≥0) * layerWidth.1)

local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientIncidence" => physicalCollisionWordRawIncidence AmbientWord
local notation "LocalIncidence" => physicalCollisionWordRawIncidence LocalWord
local notation "AmbientData" => RegularTrajectoryOn.strictPastCollisionWordMoleculeData regular
  wordEll wordEllPositive layerWidth queryBound
local notation "LocalData" => RegularTrajectoryOn.strictPastCollisionWordMoleculeData Projected
  wordEll wordEllPositive layerWidth queryBound
local notation "AmbientWF" => RegularTrajectoryOn.strictPastCollisionWordMoleculeData_wellFormed
  regular wordEll wordEllPositive layerWidth queryBound
local notation "LocalWF" => RegularTrajectoryOn.strictPastCollisionWordMoleculeData_wellFormed
  Projected wordEll wordEllPositive layerWidth queryBound
local notation "Components" => definition514GeneralProjectedWordComponents M Hprev context
  ambientLabels z0 certificate part componentLabels regular
local notation "RestrictionData" => componentRestrictionData AmbientData AmbientWF Components
local notation "Embedding" => definition514ComponentIndexEmbedding M Hprev ambientLabels
  part componentLabels
local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "PortEquiv" => definition514GeneralProjectedComponentWordPortEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular

private def projectedWordRetainedAtomEquiv :
    (LocalIncidence).Atom ≃ ComponentRestrictionAtom AmbientData Components :=
  (AtomEquiv).trans (Equiv.subtypeEquivRight (fun atom =>
    (((AmbientData).mem_atomsInMoleculeComponents_iff Components atom).trans
      (definition514GeneralProjectedWord_atom_retained_iff M Hprev context ambientLabels
        z0 certificate part componentLabels regular atom)).symm))

private def projectedWordRetainedEdgeEquiv :
    (LocalIncidence).Edge ≃ ComponentRestrictionEdge AmbientData Components :=
  (EdgeEquiv).trans (Equiv.subtypeEquivRight (fun edge =>
    (((AmbientData).mem_edgesInMoleculeComponents_iff Components edge).trans
      (definition514GeneralProjectedWord_componentOfEdge_mem_iff M Hprev context ambientLabels
        z0 certificate part componentLabels regular edge)).symm))

private theorem projectedWordPort_retained_iff (port : (AmbientIncidence).Port) :
    regular.strictPastCollisionWordAtomTime ((AmbientIncidence).portAtom port) ∈
        definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
          certificate.trajectory part ↔
      port ∈ (AmbientData).portsInMoleculeComponents Components := by
  exact ((portRetained_iff_atomRetained AmbientData Components port).trans
    (((AmbientData).mem_atomsInMoleculeComponents_iff Components
      ((AmbientIncidence).portAtom port)).trans
        (definition514GeneralProjectedWord_atom_retained_iff M Hprev context ambientLabels
          z0 certificate part componentLabels regular ((AmbientIncidence).portAtom port)))).symm

private def projectedWordRetainedPortEquiv :
    (LocalIncidence).Port ≃ ComponentRestrictionPort AmbientData Components :=
  (PortEquiv).trans (Equiv.subtypeEquivRight
    (projectedWordPort_retained_iff M Hprev context ambientLabels z0 certificate part
      componentLabels regular wordEll wordEllPositive layerWidth queryBound))

private def projectedWordRetainedLineEquiv :
    (LocalIncidence).Line ≃
      ComponentRestrictionLine AmbientData (AmbientWF).lineEndWellFormed Components := by
  let forward : (LocalIncidence).Line →
      ComponentRestrictionLine AmbientData (AmbientWF).lineEndWellFormed Components :=
    fun line => ⟨physicalCollisionWordLineEquivIdentity AmbientWord
      ((Embedding) ((physicalCollisionWordLineEquivIdentity LocalWord).symm line)), by
        apply ((AmbientData).mem_linesInMoleculeComponents_iff _ Components _).mpr
        apply (definition514GeneralProjectedWord_componentOfLine_mem_iff M Hprev context
          ambientLabels z0 certificate part componentLabels regular _).mpr
        rw [Equiv.symm_apply_apply]
        exact ⟨_, rfl⟩⟩
  apply Equiv.ofBijective forward
  constructor
  · intro first second equal
    apply (physicalCollisionWordLineEquivIdentity LocalWord).symm.injective
    apply (Embedding).injective
    exact (physicalCollisionWordLineEquivIdentity AmbientWord).injective
      (congrArg Subtype.val equal)
  · intro line
    have inRange := (definition514GeneralProjectedWord_componentOfLine_mem_iff M Hprev context
      ambientLabels z0 certificate part componentLabels regular line.1).mp
        (((AmbientData).mem_linesInMoleculeComponents_iff _ Components line.1).mp line.2)
    obtain ⟨particle, equal⟩ := inRange
    refine ⟨physicalCollisionWordLineEquivIdentity LocalWord particle, ?_⟩
    apply Subtype.ext
    change physicalCollisionWordLineEquivIdentity AmbientWord
      ((Embedding) ((physicalCollisionWordLineEquivIdentity LocalWord).symm
        (physicalCollisionWordLineEquivIdentity LocalWord particle))) = line.1
    rw [Equiv.symm_apply_apply, equal, Equiv.apply_symm_apply]

private def projectedWordRetainedLinkEquiv :
    (LocalIncidence).Link ≃ ComponentRestrictionLink AmbientData Components where
  toFun link := (Identity.equivFin link).elim0
  invFun link := (Identity.equivFin link.1).elim0
  left_inv link := (Identity.equivFin link).elim0
  right_inv link := (Identity.equivFin link.1).elim0

local notation "RetainedAtoms" => projectedWordRetainedAtomEquiv M Hprev context ambientLabels
  z0 certificate part componentLabels regular wordEll wordEllPositive layerWidth queryBound
local notation "RetainedEdges" => projectedWordRetainedEdgeEquiv M Hprev context ambientLabels
  z0 certificate part componentLabels regular wordEll wordEllPositive layerWidth queryBound
local notation "RetainedPorts" => projectedWordRetainedPortEquiv M Hprev context ambientLabels
  z0 certificate part componentLabels regular wordEll wordEllPositive layerWidth queryBound
local notation "RetainedLines" => projectedWordRetainedLineEquiv M Hprev context ambientLabels
  z0 certificate part componentLabels regular wordEll wordEllPositive layerWidth queryBound
local notation "RetainedLinks" => projectedWordRetainedLinkEquiv M Hprev context ambientLabels
  z0 certificate part componentLabels regular wordEll wordEllPositive layerWidth queryBound

private def projectedWordRestrictionRawIso :
    RawIncidenceIso (LocalIncidence) (RestrictionData).incidence where
  atomEquiv := (RetainedAtoms).trans (componentRestrictionAtomNaming AmbientData Components)
  edgeEquiv := (RetainedEdges).trans (componentRestrictionEdgeNaming AmbientData Components)
  portEquiv := (RetainedPorts).trans (componentRestrictionPortNaming AmbientData Components)
  lineEquiv := (RetainedLines).trans
    (componentRestrictionLineNaming AmbientData AmbientWF Components)
  linkEquiv := (RetainedLinks).trans (componentRestrictionLinkNaming AmbientData Components)
  atomKind_map atom := by
    exact (ComponentRestrictionConstruction.atomKind_naming (source := AmbientData)
      AmbientWF Components ((RetainedAtoms) atom)).trans rfl
  edgeForm_map edge := by
    exact (ComponentRestrictionConstruction.edgeForm_naming (source := AmbientData)
      AmbientWF Components ((RetainedEdges) edge)).trans
        (definition514GeneralProjectedComponentWordEdgeEquiv_form M Hprev context
          ambientLabels z0 certificate part componentLabels regular edge)
  portEdge_map port := by
    refine (ComponentRestrictionConstruction.portEdge_naming (source := AmbientData)
      AmbientWF Components ((RetainedPorts) port)).trans ?_
    apply congrArg (componentRestrictionEdgeNaming AmbientData Components)
    apply Subtype.ext
    exact definition514GeneralProjectedComponentWordPortEquiv_edge M Hprev context
      ambientLabels z0 certificate part componentLabels regular port
  portAtom_map port := by
    refine (ComponentRestrictionConstruction.portAtom_naming (source := AmbientData)
      AmbientWF Components ((RetainedPorts) port)).trans ?_
    apply congrArg (componentRestrictionAtomNaming AmbientData Components)
    apply Subtype.ext
    exact definition514GeneralProjectedComponentWordPortEquiv_atom M Hprev context
      ambientLabels z0 certificate part componentLabels regular port
  portSide_map port := by
    exact (ComponentRestrictionConstruction.portSide_naming (source := AmbientData)
      AmbientWF Components ((RetainedPorts) port)).trans
        (definition514GeneralProjectedComponentWordPortEquiv_side M Hprev context
          ambientLabels z0 certificate part componentLabels regular port)
  lineOfEdge_map edge := by
    refine (ComponentRestrictionConstruction.lineOfEdge_naming (source := AmbientData)
      AmbientWF Components ((RetainedEdges) edge)).trans ?_
    apply congrArg (componentRestrictionLineNaming AmbientData AmbientWF Components)
    apply Subtype.ext
    apply (physicalCollisionWordLineEquivIdentity AmbientWord).symm.injective
    change (physicalCollisionWordLineEquivIdentity AmbientWord).symm
      ((AmbientIncidence).lineOfEdge ((EdgeEquiv) edge).1) =
        (physicalCollisionWordLineEquivIdentity AmbientWord).symm
          (physicalCollisionWordLineEquivIdentity AmbientWord
            ((Embedding) ((physicalCollisionWordLineEquivIdentity LocalWord).symm
              ((LocalIncidence).lineOfEdge edge))))
    rw [Equiv.symm_apply_apply]
    exact definition514GeneralProjectedComponentWordEdgeEquiv_line M Hprev context
      ambientLabels z0 certificate part componentLabels regular edge

local notation "RawIso" => projectedWordRestrictionRawIso M Hprev context ambientLabels
  z0 certificate part componentLabels regular wordEll wordEllPositive layerWidth queryBound

/-- The independently constructed projected WORD is exactly isomorphic to
the canonical restriction of the ambient WORD to its proved selected whole
components. This includes the stored layers, lifespans and empty links. -/
def definition514GeneralProjectedWordRestrictionDataIso :
    MoleculeDataIso LocalData RestrictionData where
  incidenceIso := RawIso
  bounds_eq := rfl
  atomLayer_map atom := by
    refine (congrArg Subtype.val
      (ComponentRestrictionConstruction.atomLayer_naming (source := AmbientData)
        AmbientWF Components ((RetainedAtoms) atom))).trans ?_
    change physicalCollisionWordClosedLayer layerWidth
      (regular.strictPastCollisionWordAtomTime ((AtomEquiv) atom).1) =
        physicalCollisionWordClosedLayer layerWidth
          (RegularTrajectoryOn.strictPastCollisionWordAtomTime Projected atom)
    exact congrArg (physicalCollisionWordClosedLayer layerWidth)
      (definition514GeneralProjectedComponentWordAtomEquiv_time M Hprev context ambientLabels
        z0 certificate part componentLabels regular atom)
  startLayer_map _ := rfl
  finishLayer_map _ := rfl
  linkEnds_map link := (Identity.equivFin link).elim0

local notation "DataIso" => definition514GeneralProjectedWordRestrictionDataIso M Hprev context
  ambientLabels z0 certificate part componentLabels regular wordEll wordEllPositive layerWidth
  queryBound

/-- Full actual component-restriction realization, with independently
constructed ambient and projected canonical WORD molecule data. No original
O-owner/word identification or local semantic closure is asserted. -/
def definition514GeneralProjectedWordRestriction :
    ComponentRestrictionRealization AmbientData LocalData Components :=
  (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization AmbientWF
    Components).mapTargetIso (DataIso).symm LocalWF

local notation "Restriction" => definition514GeneralProjectedWordRestriction M Hprev context
  ambientLabels z0 certificate part componentLabels regular wordEll wordEllPositive layerWidth
  queryBound

/-- The realization's inverse raw-edge decoder is the SAME literal
physical gap-edge map already proved for the independently enumerated words. -/
theorem definition514GeneralProjectedWordRestriction_edge
    (edge : (LocalIncidence).Edge) :
    ((Restriction).edgeEquiv.symm edge).1 = ((EdgeEquiv) edge).1 := by
  change ((componentRestrictionEdgeNaming AmbientData Components).symm
    (componentRestrictionEdgeNaming AmbientData Components ((RetainedEdges) edge))).1 = _
  exact congrArg Subtype.val
    ((componentRestrictionEdgeNaming AmbientData Components).symm_apply_apply
      ((RetainedEdges) edge))

/-- The realization's inverse atom decoder is the SAME exact physical
collision-occurrence map; no replacement atom correspondence is introduced. -/
theorem definition514GeneralProjectedWordRestriction_atom
    (atom : (LocalIncidence).Atom) :
    ((Restriction).atomEquiv.symm atom).1 = ((AtomEquiv) atom).1 := by
  change ((componentRestrictionAtomNaming AmbientData Components).symm
    (componentRestrictionAtomNaming AmbientData Components ((RetainedAtoms) atom))).1 = _
  exact congrArg Subtype.val
    ((componentRestrictionAtomNaming AmbientData Components).symm_apply_apply
      ((RetainedAtoms) atom))

end

end Boltzmann.HardSphere
