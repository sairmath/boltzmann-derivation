module

public import Boltzmann.HardSphere.Definition53PhysicalInitialBottomCoordinates
public import Boltzmann.HardSphere.Definition51DisjointPairConfigurationMeasure

/-!
# Joint bottom null avoidance on the original physical initial configuration

For an actual disjoint molecule pair, the two existing physical-to-bottom
charts preserve their respective subset phase volumes. The original full
configuration chart retains the complement of their union. Projection away
from that complement is used ONLY as a quasi-measure-preserving map; it is
not asserted to preserve volume or to have a probability complement.

Composition gives a null-preserving map from the original full physical
initial configuration to the pair of ALL original bottom tuples, with both
fixed clock origins retained. Any joint-bottom almost-everywhere predicate
then transfers without assuming its measurability or selecting reductions.
This is a coordinate result, not a relation between independent partial
trajectories and a dynamics on their union.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Measure Boltzmann.Molecule

noncomputable section

variable {d N ell : ℕ}

/-- The two actual bottom charts on the respective physical restrictions
preserve null sets from the original full initial phase volume. The full
complement is retained in the proved chart and removed only by a null-
preserving projection, never by an unjustified volume equality. -/
theorem quasiMeasurePreserving_definition53DisjointPhysicalInitialBottom
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstOrigin secondOrigin : ℝ) :
    QuasiMeasurePreserving
      (fun initial : Definition51FullConfiguration d N =>
        (definition53PhysicalInitialBottomMeasurableEquiv d molecules.first firstOrigin
          (definition51RestrictConfiguration molecules.first.particleSet initial),
        definition53PhysicalInitialBottomMeasurableEquiv d molecules.second secondOrigin
          (definition51RestrictConfiguration molecules.second.particleSet initial)))
      (volume : Measure (Definition51FullConfiguration d N))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d
        molecules.first.data.incidence)).prod
        (volume : Measure (Definition73BottomEndPhaseConfiguration d
          molecules.second.data.incidence))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition51PartialConfiguration d molecules.first.particleSet)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite
      (volume : Measure (Definition51PartialConfiguration d molecules.second.particleSet)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have charts :=
    (measurePreserving_definition53PhysicalInitialBottomMeasurableEquiv
      d molecules.first firstOrigin).prod
      (measurePreserving_definition53PhysicalInitialBottomMeasurableEquiv
        d molecules.second secondOrigin)
  have coordinates := measurePreserving_definition51DisjointPairConfigurationMeasurableEquiv
    d molecules.first.particleSet molecules.second.particleSet molecules.particleSets_disjoint
  have composite := charts.quasiMeasurePreserving.comp
    (MeasureTheory.QuasiMeasurePreserving.fst coordinates.quasiMeasurePreserving)
  simpa only [Function.comp_def, Prod.map,
    definition51DisjointPairConfigurationMeasurableEquiv_first,
    definition51DisjointPairConfigurationMeasurableEquiv_second] using composite

/-- Any joint ALL-bottom AE predicate holds at the actual clocked bottom
coordinates for almost every ORIGINAL physical initial configuration.
No measurability of the predicate or of a reduction selector is assumed. -/
theorem ae_definition53DisjointPhysicalInitialBottom_of_ae
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstOrigin secondOrigin : ℝ)
    {predicate : (Definition73BottomEndPhaseConfiguration d molecules.first.data.incidence ×
      Definition73BottomEndPhaseConfiguration d molecules.second.data.incidence) → Prop}
    (almostEverywhere :
      ∀ᵐ bottom ∂((volume : Measure (Definition73BottomEndPhaseConfiguration d
        molecules.first.data.incidence)).prod
        (volume : Measure (Definition73BottomEndPhaseConfiguration d
          molecules.second.data.incidence))), predicate bottom) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      predicate
        (definition53PhysicalInitialBottomMeasurableEquiv d molecules.first firstOrigin
          (definition51RestrictConfiguration molecules.first.particleSet initial),
        definition53PhysicalInitialBottomMeasurableEquiv d molecules.second secondOrigin
          (definition51RestrictConfiguration molecules.second.particleSet initial)) :=
  (quasiMeasurePreserving_definition53DisjointPhysicalInitialBottom
    molecules firstOrigin secondOrigin).ae almostEverywhere

end

end Boltzmann.HardSphere
