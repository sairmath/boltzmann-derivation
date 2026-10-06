module

public import Boltzmann.Molecule.Definition73AssembledFiniteCandidateSourceCriterion

/-!
# The exact assembled governing-source criterion in a shifted clock

Locked source: arXiv:2408.07818v3, Definitions 3.15--3.17 and 3.22,
Remark 3.24, Definition 7.3, Remark 7.4(1), and Proposition 7.5,
printed pages 29--33 and 64--67. The actual inverse all-edge clock change
transports each virtual phase by freeTransport(origin) and each original
real event time by subtraction of that SAME origin.

The original complete regular C/O state supplies the transformed contact
equations, strict parent order and time injectivity; none is added as a
transformed-state premise. The concrete candidate source criterion then
retains the original C-atom identities and normalized physical pair,
while displaying its event time literally as originalTime - origin.

The origin is arbitrary real. Negative transformed times are excluded by
equality to a nonnegative query, not clamped. The actual shifted initial
configuration, actual source certificate and its finite query horizon
remain explicit. No layer-domain covariance or bottom-weight equality is
asserted, and no assumption says that a real shift preserves a nonnegative
time axis.

The ORIGINAL Pro is evaluated on the actual shifted candidate's closed
history in its own local clock. It is not replaced by its value on an
unshifted history, a completedBefore gate, or another selected oracle.
The test is strictly before the query but compares the original closed
prefixes, retaining their incoming endpoint values. Terminal outgoing
germs, closed event graphs, measurability, and Proposition 7.5 closure
are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Inverse clock transport gives the original governing-source criterion
with literal shifted C-times and unchanged physical particle pairs. -/
theorem prefixEquivalent_definition73AssembledTrajectory_clockOrigin_symm_iff_governingCollisionCatalogue
    {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (origin : ℝ)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (source : ModifiedDynamicsCertificate epsilon Pro initial) (query : ℝ≥0)
    (sourceRegular : RegularTrajectoryOn epsilon source.trajectory query)
    (initialEq :
      let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
      hpath.definition73AssembledTrajectory labels shifted.1 shifted.2 0 = initial) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
    let candidate := hpath.definition73AssembledTrajectory labels shifted.1 shifted.2
    let admissible :=
      (hpath.regularTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm
        labels presentations hepsilon state hregular horder hinjective origin query).admissible
    TrajectoryPrefixEquivalent query source.trajectory candidate ↔
      ∀ time : ℝ≥0, time < query → ∀ pair : DistinctParticlePair M.lineCount,
        (ParticlePairPrecollisionalAt epsilon candidate time pair ∧
          Pro time (admissibleHistoryOfTrajectory candidate admissible time) pair = true) ↔
        ∃ atom : M.CollisionAtom, state.2 atom.1 - origin = (time : ℝ) ∧
          pair.1 = Sym2.mk
            (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomFirst)))
            (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomSecond))) := by
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  have shiftedRegular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have shiftedOrder : ∀ parent child, M.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child relation
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (horder parent child relation) origin
  have shiftedInjective : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  exact hpath.prefixEquivalent_definition73AssembledTrajectory_iff_governingCollisionCatalogue
    labels presentations hepsilon shifted shiftedRegular shiftedOrder shiftedInjective
    source query sourceRegular initialEq

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
