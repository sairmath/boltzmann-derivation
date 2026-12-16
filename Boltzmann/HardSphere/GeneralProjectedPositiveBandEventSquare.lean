module

public import Boltzmann.HardSphere.GeneralProjectedPrescribedWordRestriction
public import Boltzmann.HardSphere.Definition514AssociatedForwardEvents

/-!
# The exact existing positive-band collision-occurrence square

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
Definition 3.17 with its complete Footnote 6 and final all-O-deletion
paragraph, together with Definition 5.14.

The EXISTING local positive-band reduction's collision equivalence,
followed by the EXISTING projected-collision-occurrence equivalence, agrees
with the EXISTING ambient positive-band reduction at the SAME literal
atom decoded by the full prescribed-word restriction. No replacement
event constructor or compatibility premise is introduced.

This is equality of complete collision occurrences. Their carrier is a
time subtype with the actual collision and closed-window proofs, so
extensionality at the time coordinate is exact, not a forgotten pair field.
The existing atom map already preserves the actual unordered participant
pair; no ordered collision-slot agreement is asserted. Both word O-atom
carriers are empty, which does NOT say that incidental overlaps are absent.

Both reduced paths are the incoming-history free continuations, and their
projections agree coordinatewise. The same positive prescribed band is
retained. No original O-owner/word identification, independent local-oracle
acceptance, first-band repair or unrestricted-future identity is claimed.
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

local notation "LocalCertificate" => definition514GeneralPrescriptionProjectedDynamicsCertificate
  M Hprev context ambientLabels z0 certificate part componentLabels
local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "LocalIncidence" => physicalCollisionWordRawIncidence LocalWord
local notation "AmbientIncidence" => physicalCollisionWordRawIncidence AmbientWord
local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "Restriction" => definition514GeneralProjectedPrescribedWordRestriction M Hprev
  context ambientLabels z0 certificate part componentLabels regular prescribedEll
  prescribedEllPositive layerWidth band
local notation "AmbientContinuation" => historyFreeContinuation
  (restrictTrajectory certificate.trajectory query)
local notation "AmbientReduction" =>
  ModifiedDynamicsCertificate.strictPastCollisionWordPositiveBandReduction certificate regular
    prescribedEll prescribedEllPositive layerWidth band
local notation "LocalReduction" =>
  ModifiedDynamicsCertificate.strictPastCollisionWordPositiveBandReduction LocalCertificate Projected
    prescribedEll prescribedEllPositive layerWidth band

/-- Full collision-occurrence equality through the existing projection
equivalence and the SAME literal inverse atom map of the actual restriction.
The existing equivalences include every component-internal target collision. -/
theorem definition514GeneralProjectedPositiveBandReduction_collision
    (atom : (LocalIncidence).CollisionAtom) :
    (definition514AssociatedProjectedCollisionOccurrenceEquiv M Hprev ambientLabels part
      componentLabels AmbientContinuation query (AmbientReduction).trajectoryAdmissible
      ((LocalReduction).events.collisionEquiv atom)).1 =
        (AmbientReduction).events.collisionEquiv
          ⟨((Restriction).atomEquiv.symm atom.1).1, rfl⟩ := by
  let sourceAtom : (AmbientIncidence).CollisionAtom :=
    ⟨((Restriction).atomEquiv.symm atom.1).1, rfl⟩
  have decode := definition514GeneralProjectedPrescribedWordRestriction_atom M Hprev context
    ambientLabels z0 certificate part componentLabels regular prescribedEll prescribedEllPositive
    layerWidth band atom.1
  have clock := definition514GeneralProjectedComponentWordAtomEquiv_time M Hprev context
    ambientLabels z0 certificate part componentLabels regular atom.1
  apply Subtype.ext
  change ((LocalReduction).events.collisionEquiv atom).time =
    ((AmbientReduction).events.collisionEquiv sourceAtom).time
  calc
    _ = RegularTrajectoryOn.strictPastCollisionWordAtomTime Projected atom.1 :=
      (LocalCertificate).strictPastCollisionWordPositiveBandReduction_collision_time
        Projected prescribedEll prescribedEllPositive layerWidth band atom
    _ = regular.strictPastCollisionWordAtomTime ((AtomEquiv) atom.1).1 := clock.symm
    _ = regular.strictPastCollisionWordAtomTime sourceAtom.1 :=
      congrArg (RegularTrajectoryOn.strictPastCollisionWordAtomTime regular) decode.symm
    _ = _ := (certificate.strictPastCollisionWordPositiveBandReduction_collision_time
      regular prescribedEll prescribedEllPositive layerWidth band sourceAtom).symm

end

end Boltzmann.HardSphere
