module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Actual overlap locality strictly before a closed history endpoint

Locked source: arXiv:2408.07818v3, Definition 3.7(3), Definitions
3.8--3.9 and 3.15--3.17, including Footnote 6, printed pages 27--30.
Equal closed histories agree on a full relative neighborhood of any
strictly earlier nonnegative time. Thus the literal pre-collisional
condition and continuity of each specified velocity agree there.

This uses the ORIGINAL non-strict pre-collisional condition, including
grazing. No admissibility, regularity, positive diameter, governing rule
or finiteness of the overlap carrier is required. Different pairs at one
time remain different overlap occurrences: the equivalence retains BOTH
the exact time and the specified unordered physical pair.

The strict endpoint inequality is essential. An actual zero-time overlap
is retained when the endpoint is positive; at endpoint zero the strict
carriers are empty without an added positivity assumption. No overlap
invariance at the terminal time, outgoing-germ identification there,
closed-occurrence equivalence, oracle or reduction existence is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.TrajectoryPrefixEquivalent

open Filter Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {gamma delta : RawTrajectory d N} {terminal : ℝ≥0}

/-- Strictly earlier ordered overlaps have the SAME labels and normal
in equal closed histories, using the original non-strict contact law. -/
theorem overlapAtPair_iff_of_lt
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    {query : ℝ≥0} (before : query < terminal) (epsilon : ℝ)
    (first second : Fin N) (normal : Boltzmann.Velocity d) :
    OverlapAtPair epsilon gamma query first second normal ↔
      OverlapAtPair epsilon delta query first second normal := by
  have equal : gamma =ᶠ[nhds query] delta := by
    filter_upwards [Iio_mem_nhds before] with time timeBefore
    exact (trajectoryPrefixEquivalent_iff.mp history) time timeBefore.le
  have atQuery : gamma query = delta query := equal.eq_of_nhds
  have continuous (particle : Fin N) :
      VelocityContinuousAt gamma particle query ↔
        VelocityContinuousAt delta particle query := by
    unfold VelocityContinuousAt
    apply continuousAt_congr
    exact equal.mono fun time timeEqual ↦
      congrArg (fun configuration : Boltzmann.Configuration d N ↦
        Boltzmann.velocity (configuration particle)) timeEqual
  constructor
  · intro overlap
    refine ⟨?_, (continuous first).mp overlap.firstContinuous,
      (continuous second).mp overlap.secondContinuous⟩
    simpa only [PrecollisionalAt, atQuery] using overlap.precollisional
  · intro overlap
    refine ⟨?_, (continuous first).mpr overlap.firstContinuous,
      (continuous second).mpr overlap.secondContinuous⟩
    simpa only [PrecollisionalAt, atQuery] using overlap.precollisional

/-- The SAME specified unordered overlap pair is preserved and reflected
strictly before the endpoint; no unique-pair hypothesis is imposed. -/
theorem overlapAtUnorderedPair_iff_of_lt
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    {query : ℝ≥0} (before : query < terminal) (epsilon : ℝ)
    (pair : Sym2 (Fin N)) :
    OverlapAtUnorderedPair epsilon gamma query pair ↔
      OverlapAtUnorderedPair epsilon delta query pair := by
  constructor
  · rintro ⟨first, second, normal, pairEq, overlap⟩
    exact ⟨first, second, normal, pairEq,
      (history.overlapAtPair_iff_of_lt before epsilon first second normal).mp overlap⟩
  · rintro ⟨first, second, normal, pairEq, overlap⟩
    exact ⟨first, second, normal, pairEq,
      (history.overlapAtPair_iff_of_lt before epsilon first second normal).mpr overlap⟩

/-- Literal strict subtypes of the existing CLOSED overlap carriers are
equivalent, with their time-and-pair coordinates unchanged. No finite
overlap enumeration or terminal overlap locality is assumed. -/
def strictOverlapOccurrenceEquiv
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ) :
    {event : OverlapOccurrenceOn epsilon gamma terminal // event.time < terminal} ≃
      {event : OverlapOccurrenceOn epsilon delta terminal // event.time < terminal} where
  toFun event :=
    ⟨⟨(event.1.time, event.1.pair), event.1.time_mem_window,
      (history.overlapAtUnorderedPair_iff_of_lt event.2 epsilon event.1.pair).mp
        event.1.overlapAtUnorderedPair⟩, event.2⟩
  invFun event :=
    ⟨⟨(event.1.time, event.1.pair), event.1.time_mem_window,
      (history.overlapAtUnorderedPair_iff_of_lt event.2 epsilon event.1.pair).mpr
        event.1.overlapAtUnorderedPair⟩, event.2⟩
  left_inv event := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv event := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The forward occurrence keeps its literal nonnegative time. -/
theorem strictOverlapOccurrenceEquiv_time
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (event : {event : OverlapOccurrenceOn epsilon gamma terminal // event.time < terminal}) :
    (history.strictOverlapOccurrenceEquiv epsilon event).1.time = event.1.time := rfl

/-- The forward occurrence keeps its specified unordered physical pair. -/
theorem strictOverlapOccurrenceEquiv_pair
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (event : {event : OverlapOccurrenceOn epsilon gamma terminal // event.time < terminal}) :
    (history.strictOverlapOccurrenceEquiv epsilon event).1.pair = event.1.pair := rfl

/-- The inverse occurrence also keeps its literal nonnegative time. -/
theorem strictOverlapOccurrenceEquiv_symm_time
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (event : {event : OverlapOccurrenceOn epsilon delta terminal // event.time < terminal}) :
    ((history.strictOverlapOccurrenceEquiv epsilon).symm event).1.time = event.1.time := rfl

/-- The inverse occurrence also keeps its specified unordered physical pair. -/
theorem strictOverlapOccurrenceEquiv_symm_pair
    (history : TrajectoryPrefixEquivalent terminal gamma delta) (epsilon : ℝ)
    (event : {event : OverlapOccurrenceOn epsilon delta terminal // event.time < terminal}) :
    ((history.strictOverlapOccurrenceEquiv epsilon).symm event).1.pair = event.1.pair := rfl

end

end Boltzmann.HardSphere.TrajectoryPrefixEquivalent
