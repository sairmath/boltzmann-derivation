module

public import Boltzmann.HardSphere.GeneralProjectedWordRestriction
public import Boltzmann.HardSphere.CanonicalPositiveBandPrescribedReduction

/-!
# Actual projected-word restriction on a positive prescribed band

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.8, Definition 3.17
including its complete Footnote 6 and final all-O-deletion paragraph, and
Definition 5.14.

Both molecule data are independently constructed from their actual strict
collision words. On the SAME supplied positive band, their stored atom
layers are min prescribedEll (max 1 (ceil (time / layerWidth))), equal to the
unclipped closed layers for every event in the corrected query band.
The exact raw incidence isomorphism already proved for the closed words is
reused at the same grid horizon prescribedEll*layerWidth; this
does not replace either prescribed molecule's actual layer data.

The full realization includes every selected word component, atom, edge,
port, line, endpoint and empty link carrier, with the SAME literal atom and
gap-edge decoders. Untouched lines, empty words, time-zero collisions and
closed grid ties are retained. Query-time events remain outside both strict
words. No separate zero-time construction, independent local-oracle
compatibility, semantic reduction acceptance or original O-owner/word
identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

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
    (prescribedEll : ℕ) (prescribedEllPositive : 1 ≤ prescribedEll)
    (layerWidth : PositiveLayerWidth)
    (band : InPrescribedLayerBand prescribedEll layerWidth.1 query)

local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "LocalIncidence" => physicalCollisionWordRawIncidence LocalWord
local notation "AmbientData" => RegularTrajectoryOn.strictPastCollisionWordPrescribedMoleculeData
  regular prescribedEll prescribedEllPositive layerWidth
local notation "LocalData" => RegularTrajectoryOn.strictPastCollisionWordPrescribedMoleculeData
  Projected prescribedEll prescribedEllPositive layerWidth
local notation "AmbientWF" =>
  RegularTrajectoryOn.strictPastCollisionWordPrescribedMoleculeData_wellFormed regular
    prescribedEll prescribedEllPositive layerWidth
local notation "LocalWF" =>
  RegularTrajectoryOn.strictPastCollisionWordPrescribedMoleculeData_wellFormed Projected
    prescribedEll prescribedEllPositive layerWidth
local notation "Components" => definition514GeneralProjectedWordComponents M Hprev context
  ambientLabels z0 certificate part componentLabels regular
local notation "RestrictionData" => componentRestrictionData AmbientData AmbientWF Components
local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "ClosedDataIso" => definition514GeneralProjectedWordRestrictionDataIso M Hprev
  context ambientLabels z0 certificate part componentLabels regular prescribedEll
  prescribedEllPositive layerWidth (InPrescribedLayerBand.upper band)

private def projectedPrescribedWordRawIso :
    RawIncidenceIso (LocalData).incidence (RestrictionData).incidence :=
  (ClosedDataIso).incidenceIso

local notation "RawIso" => projectedPrescribedWordRawIso M Hprev context ambientLabels z0
  certificate part componentLabels regular prescribedEll prescribedEllPositive layerWidth band

private theorem projectedPrescribedWordRawIso_atom (atom : (LocalIncidence).Atom) :
    ((componentRestrictionAtomNaming AmbientData Components).symm
      ((RawIso).atomEquiv atom)).1 = ((AtomEquiv) atom).1 :=
  definition514GeneralProjectedWordRestriction_atom M Hprev context ambientLabels z0
    certificate part componentLabels regular prescribedEll
    prescribedEllPositive layerWidth band.upper atom

/-- Exact data isomorphism to the canonical ambient WORD restriction, using
the actual clipped Footnote-6 layers on both independently constructed words. -/
def definition514GeneralProjectedPrescribedWordRestrictionDataIso :
    MoleculeDataIso LocalData RestrictionData where
  incidenceIso := RawIso
  bounds_eq := rfl
  atomLayer_map atom := by
    change physicalCollisionWordPrescribedLayer layerWidth prescribedEll
      (regular.strictPastCollisionWordAtomTime
        ((componentRestrictionAtomNaming AmbientData Components).symm
          ((RawIso).atomEquiv atom)).1) =
        physicalCollisionWordPrescribedLayer layerWidth prescribedEll
          (RegularTrajectoryOn.strictPastCollisionWordAtomTime Projected atom)
    exact congrArg (physicalCollisionWordPrescribedLayer layerWidth prescribedEll)
      ((congrArg (RegularTrajectoryOn.strictPastCollisionWordAtomTime regular)
        (projectedPrescribedWordRawIso_atom M Hprev context ambientLabels z0 certificate
          part componentLabels regular prescribedEll prescribedEllPositive layerWidth band atom)).trans
        (definition514GeneralProjectedComponentWordAtomEquiv_time M Hprev context
          ambientLabels z0 certificate part componentLabels regular atom))
  startLayer_map _ := rfl
  finishLayer_map _ := rfl
  linkEnds_map link := (Identity.equivFin link).elim0

local notation "DataIso" => definition514GeneralProjectedPrescribedWordRestrictionDataIso M Hprev
  context ambientLabels z0 certificate part componentLabels regular prescribedEll
  prescribedEllPositive layerWidth band

/-- Full actual component restriction between the independently constructed
ambient and projected prescribed WORD molecule data on the SAME positive band. -/
def definition514GeneralProjectedPrescribedWordRestriction :
    ComponentRestrictionRealization AmbientData LocalData Components :=
  (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization AmbientWF
    Components).mapTargetIso (DataIso).symm LocalWF

local notation "Restriction" => definition514GeneralProjectedPrescribedWordRestriction M Hprev
  context ambientLabels z0 certificate part componentLabels regular prescribedEll
  prescribedEllPositive layerWidth band

/-- The full prescribed realization retains the SAME raw physical edge
decoder, including every boundary gap and every untouched line. -/
theorem definition514GeneralProjectedPrescribedWordRestriction_edge
    (edge : (LocalIncidence).Edge) :
    ((Restriction).edgeEquiv.symm edge).1 = ((EdgeEquiv) edge).1 :=
  definition514GeneralProjectedWordRestriction_edge M Hprev context ambientLabels z0
    certificate part componentLabels regular prescribedEll
    prescribedEllPositive layerWidth band.upper edge

/-- The full prescribed realization retains the SAME actual occurrence
decoder; changing stored layers does not change the raw atom correspondence. -/
theorem definition514GeneralProjectedPrescribedWordRestriction_atom
    (atom : (LocalIncidence).Atom) :
    ((Restriction).atomEquiv.symm atom).1 = ((AtomEquiv) atom).1 :=
  projectedPrescribedWordRawIso_atom M Hprev context ambientLabels z0 certificate part
    componentLabels regular prescribedEll prescribedEllPositive layerWidth band atom

end

end Boltzmann.HardSphere
