module

public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Ordinary joint volume in the exact nonfull fixed-coordinate chart

Locked source: Definition 7.3(4), Remark 7.4 and the fixed-bottom
construction in Proposition 7.5, printed pages 64--67.

The existing nonfull chart retains every original fixed-end phase and every
real atom time. Its ambient volume identity follows from the proved literal
star/fixed phase partition followed only by product reassociation and swap.
No molecule fullness, atom orientation, all-C condition, schedule, dimension
positivity or contact assumption is used, and empty carriers are retained.

This is an ordinary AMBIENT product-volume statement. It does not identify
the singular regular joint measure with this volume or with a product of a
star/time measure and fixed-parameter volume. In particular it supplies no
pointwise fixed-parameter disintegration or source/cut measure equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullFixedJointVolume

open Classical MeasureTheory

noncomputable section

/-- The literal nonfull joint chart has ambient Jacobian one. The target
retains the original fixed phases as a separate ordinary-volume block;
there is no assertion here about the singular regular joint measure. -/
theorem measurePreserving_nonfullFixedCoordinateMeasurableEquiv
    (d : ℕ) (M : RawIncidence) :
    MeasurePreserving
      (NonfullFixedCoordinateTransfer.nonfullFixedCoordinateMeasurableEquiv
        (d := d) (M := M))
      ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M)))
      ((definition73RealAssociatedLebesgueVolume d M).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))) := by
  letI : SigmaFinite (volume : Measure (Definition73StarPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73AllEdgePhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hphase := MeasurePreserving.symm
    (definition73StarFixedPhaseMeasurableEquiv d M)
    (measurePreserving_definition73StarFixedPhaseMeasurableEquiv d M)
  have hwithTime := hphase.prod
    (MeasurePreserving.id (volume : Measure (Definition73RealAtomTimes M)))
  have hassoc := measurePreserving_prodAssoc
    (volume : Measure (Definition73StarPhaseConfiguration d M))
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
    (volume : Measure (Definition73RealAtomTimes M))
  have hswap : MeasurePreserving
      (Prod.swap : Definition73FixedPhaseConfiguration d M ×
        Definition73RealAtomTimes M →
          Definition73RealAtomTimes M × Definition73FixedPhaseConfiguration d M)
      ((volume : Measure (Definition73FixedPhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M)))
      ((volume : Measure (Definition73RealAtomTimes M)).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))) :=
    Measure.measurePreserving_swap
  have hinterchange := (MeasurePreserving.id
    (volume : Measure (Definition73StarPhaseConfiguration d M))).prod hswap
  have hunassoc := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc :
      ((Definition73StarPhaseConfiguration d M × Definition73RealAtomTimes M) ×
        Definition73FixedPhaseConfiguration d M) ≃ᵐ
      (Definition73StarPhaseConfiguration d M ×
        (Definition73RealAtomTimes M × Definition73FixedPhaseConfiguration d M)))
    (measurePreserving_prodAssoc
      (volume : Measure (Definition73StarPhaseConfiguration d M))
      (volume : Measure (Definition73RealAtomTimes M))
      (volume : Measure (Definition73FixedPhaseConfiguration d M)))
  change MeasurePreserving
    (NonfullFixedCoordinateTransfer.nonfullFixedCoordinateMeasurableEquiv
      (d := d) (M := M))
    ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M)))
    (((volume : Measure (Definition73StarPhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))).prod
      (volume : Measure (Definition73FixedPhaseConfiguration d M)))
  refine (hunassoc.comp (hinterchange.comp (hassoc.comp hwithTime))).congr
    (NonfullFixedCoordinateTransfer.nonfullFixedCoordinateMeasurableEquiv
      (d := d) (M := M)).measurable ?_
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

/-- Inverse ordinary-volume transport for gluing the original star and fixed
phase blocks while retaining every original real atom time. -/
theorem measurePreserving_nonfullFixedCoordinateMeasurableEquiv_symm
    (d : ℕ) (M : RawIncidence) :
    MeasurePreserving
      (NonfullFixedCoordinateTransfer.nonfullFixedCoordinateMeasurableEquiv
        (d := d) (M := M)).symm
      ((definition73RealAssociatedLebesgueVolume d M).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M)))
      ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M))) :=
  MeasurePreserving.symm
    (NonfullFixedCoordinateTransfer.nonfullFixedCoordinateMeasurableEquiv
      (d := d) (M := M))
    (measurePreserving_nonfullFixedCoordinateMeasurableEquiv d M)

end

end Boltzmann.Molecule.NonfullFixedJointVolume
