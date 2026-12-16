module

public import Boltzmann.Molecule.AssociatedReductionPhysicalQueryReachability
public import Boltzmann.Molecule.AssociatedReductionInitialBottomPhases
public import Boltzmann.Kinetic.Mass
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Physical initial null sets have null images under actual normalized reductions

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24 and Appendix A, printed pages 27--28, 32--33 and 187.
At a FIXED query in the original closed window, every actual normalized
C/O reduction has a finite genuine C-contact path between its absolute
virtual bottom and its inverse-clock physical query. The physical particle
count here is exactly the original line count.

The original line/particle equivalence induced by a reduction can vary.
For each of the finitely many actual label bijections, one genuine measurable
equivalence transports an arbitrary physical initial null set to the ALL-line
phase carrier. Finite collision reachability preserves its outer nullity.
The SAME labeling and the fixed query clock then pull that null set back to
physical output coordinates. The finite union contains every actual reduction.
No measurable trajectory or reduction selector, initial genericity, strict
time-domain condition, all-atom regularity, or supplied finite-word premise
is needed. Every original line, including empty lines, remains present.

The query is fixed before the volume assertion; there is no uncountable
union over query times. The actual incoming convention at events and both
closed-window endpoints are retained. This is a relational image theorem,
not coverage by an independently selected prescribed flow, a flow uniqueness
theorem, an L1 integral law, or a physical-indicator identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The literal physical-label chart followed by inverse free transport
at the specified clock, retaining every original line coordinate. -/
def definition73PhysicalLineClockMeasurableEquiv
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (clock : ℝ) :
    Configuration d M.lineCount ≃ᵐ Definition73LinePhaseConfiguration d M :=
  MeasurableEquiv.arrowCongr' labels.symm
    (Kinetic.freeTransportMeasurableEquiv (-clock))

/-- The forward chart uses the given actual labeling, not a cardinality-only
replacement of the original line carrier. -/
theorem definition73PhysicalLineClockMeasurableEquiv_apply
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (clock : ℝ) (configuration : Configuration d M.lineCount) (line : M.Line) :
    definition73PhysicalLineClockMeasurableEquiv labels clock configuration line =
      Kinetic.freeTransport (-clock) (configuration (labels line)) := rfl

/-- The inverse chart uses the inverse of that SAME labeling and the
opposite free-flight clock. -/
theorem definition73PhysicalLineClockMeasurableEquiv_symm_apply
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (clock : ℝ) (phases : Definition73LinePhaseConfiguration d M)
    (particle : Fin M.lineCount) :
    (definition73PhysicalLineClockMeasurableEquiv labels clock).symm phases particle =
      Kinetic.freeTransport clock (phases (labels.symm particle)) := by
  change Kinetic.freeTransport (-(-clock)) (phases (labels.symm particle)) = _
  rw [neg_neg]

/-- Ordinary physical phase volume is transported to ordinary ALL-line
phase volume by the genuine label and clock equivalence. -/
theorem measurePreserving_definition73PhysicalLineClockMeasurableEquiv
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (clock : ℝ) :
    MeasurePreserving
      (definition73PhysicalLineClockMeasurableEquiv (d := d) labels clock)
      volume volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have phase : MeasurePreserving
      (Kinetic.freeTransportMeasurableEquiv (d := d) (-clock)) := by
    change MeasurePreserving (Kinetic.freeTransport (-clock)) volume volume
    exact Kinetic.measurePreserving_freeTransport (-clock)
  exact volume_preserving_arrowCongr' labels.symm
    (Kinetic.freeTransportMeasurableEquiv (d := d) (-clock)) phase

/-- The literal inverse chart also preserves volume, so direct images of
arbitrary outer-null sets are null without a measurability hypothesis. -/
theorem measurePreserving_definition73PhysicalLineClockMeasurableEquiv_symm
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (clock : ℝ) :
    MeasurePreserving
      (definition73PhysicalLineClockMeasurableEquiv (d := d) labels clock).symm
      volume volume :=
  (measurePreserving_definition73PhysicalLineClockMeasurableEquiv
    (d := d) labels clock).symm
      (definition73PhysicalLineClockMeasurableEquiv labels clock)

namespace AssociatedTopologicalReduction

/-- The actual original bottom tuple is this physical chart applied to
the actual initial configuration, with the reduction's OWN line labeling.
The phase equality follows from the derived bottom-piece initial reader. -/
theorem absoluteBottom_eq_physicalLineClock
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    (fun line => r.absoluteClockEdgePhase
      (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) =
      definition73PhysicalLineClockMeasurableEquiv
        r.lineParticleEquiv r.realClockOrigin (gamma 0) := by
  funext line
  rw [definition73PhysicalLineClockMeasurableEquiv_apply]
  exact r.absoluteClockEdgePhase_bottomEndOf_eq_initial line

end AssociatedTopologicalReduction

/-- At any FIXED query in the original closed window, the physical output
image of an arbitrary outer-null initial set over ALL actual normalized
C/O reductions is outer-null. No reduction selection is made measurable. -/
theorem volume_associatedReduction_physicalQuery_image_eq_zero
    {data : MoleculeData} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (exceptional : Set (Configuration d data.incidence.lineCount))
    (hexceptional : volume exceptional = 0) :
    volume {output : Configuration d data.incidence.lineCount |
      ∃ (gamma : HardSphere.RawTrajectory d data.incidence.lineCount)
        (_r : AssociatedTopologicalReduction data epsilon gamma tau),
        gamma 0 ∈ exceptional ∧ output = gamma query} = 0 := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  let initialImage (labels : NormalizedLineLabeling data.incidence) :
      Set (Definition73LinePhaseConfiguration d data.incidence) :=
    definition73PhysicalLineClockMeasurableEquiv labels origin '' exceptional
  let reached (labels : NormalizedLineLabeling data.incidence) :
      Set (Definition73LinePhaseConfiguration d data.incidence) :=
    {output | ∃ initial ∈ initialImage labels,
      Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) initial output}
  let physicalImage (labels : NormalizedLineLabeling data.incidence) :
      Set (Configuration d data.incidence.lineCount) :=
    definition73PhysicalLineClockMeasurableEquiv labels ((query : ℝ) + origin) ⁻¹'
      reached labels
  have initialImageNull (labels : NormalizedLineLabeling data.incidence) :
      volume (initialImage labels) = 0 := by
    dsimp only [initialImage]
    rw [(definition73PhysicalLineClockMeasurableEquiv labels origin).image_eq_preimage_symm]
    exact (measurePreserving_definition73PhysicalLineClockMeasurableEquiv_symm
      (d := d) labels origin).quasiMeasurePreserving.preimage_null hexceptional
  have reachedNull (labels : NormalizedLineLabeling data.incidence) :
      volume (reached labels) = 0 :=
    volume_definition73ActualCollision_reflTransGen_image_eq_zero
      hd he (initialImage labels) (initialImageNull labels)
  have physicalImageNull (labels : NormalizedLineLabeling data.incidence) :
      volume (physicalImage labels) = 0 :=
    (measurePreserving_definition73PhysicalLineClockMeasurableEquiv
      (d := d) labels ((query : ℝ) + origin)).quasiMeasurePreserving.preimage_null
        (reachedNull labels)
  have unionNull :
      volume (⋃ labels : NormalizedLineLabeling data.incidence, physicalImage labels) = 0 :=
    measure_iUnion_null physicalImageNull
  apply measure_mono_null (t :=
    ⋃ labels : NormalizedLineLabeling data.incidence, physicalImage labels) ?_ unionNull
  rintro output ⟨gamma, r, initialExceptional, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨r.lineParticleEquiv, ?_⟩
  change ∃ initial ∈ initialImage r.lineParticleEquiv,
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) initial
      (definition73PhysicalLineClockMeasurableEquiv
        r.lineParticleEquiv ((query : ℝ) + origin) (gamma query))
  refine ⟨(fun line => r.absoluteClockEdgePhase
    (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1), ?_, ?_⟩
  · exact ⟨gamma 0, initialExceptional, r.absoluteBottom_eq_physicalLineClock.symm⟩
  · exact r.absoluteClock_physicalQuery_finiteCollisionReachability query queryIn

end

end Boltzmann.Molecule
