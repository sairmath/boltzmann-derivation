module

public import Boltzmann.Molecule.Definition73AssembledGeneralPositionContinuity
public import Boltzmann.Molecule.Definition73AssembledOverlapContinuity

/-!
# Actual global admissibility for complete regular C/O states

Locked source: arXiv:2408.07818v3, Definition 3.7, Definition 3.8,
equations (7.3)--(7.4) and Remark 7.4(1), printed pages 27--28 and
64--65. The actual original line assembly is globally admissible for
complete regular data of either atom kind. No C-only premise is used.

Every actual velocity jump is at an original real atom time by the
existing finite original-traversal result. A regular O-event has continuous
velocity for every actual particle, so that atom must be C. Conversely
each nonnegative C-event produces the already proved genuine collision.
Thus the exact discontinuity carrier is the nonnegative-query preimage
of the original COLLISION-ATOM time range, not the range of all atoms.

No global nonnegative-time hypothesis is needed: a physical query gives
nonnegativity only for its matching event. Negative real event times are
omitted by the literal preimage and are never clamped. Empty atom carriers
and particle lines, zero-time events, original normalized labels, strict
parent order and explicit time injectivity are preserved.

All five original global admissibility fields are derived. This does not
make each O-edge a maximal piece: original maximal ov-segments must be
used for a future general reduction. No general piece/event equivalence,
prescribed dynamics, physical indicator, singular tie-nullity or
Proposition 7.5 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Exactly the original nonnegative C-event times, not O-event times,
are velocity discontinuities of the actual complete regular assembly. -/
theorem velocityDiscontinuityTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) :
    velocityDiscontinuityTimes
        (hpath.definition73AssembledTrajectory labels state.1 state.2) =
      (fun query : ℝ≥0 ↦ (query : ℝ)) ⁻¹'
        Set.range (fun atom : M.CollisionAtom ↦ state.2 atom.1) := by
  apply Set.Subset.antisymm
  · intro query discontinuity
    obtain ⟨atom, equal⟩ :=
      hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_subset
        labels state.1 state.2 discontinuity
    have hzero : 0 ≤ state.2 atom := by
      rw [equal]
      exact query.2
    have timeEqual : (⟨state.2 atom, hzero⟩ : ℝ≥0) = query := Subtype.ext equal
    cases kind : M.atomKind atom with
    | C => exact ⟨⟨atom, kind⟩, equal⟩
    | O =>
        obtain ⟨particle, jump⟩ := discontinuity
        apply False.elim
        apply jump
        simpa only [timeEqual] using
          hpath.velocityContinuousAt_definition73AssembledTrajectory_of_regularO_of_injectiveTimes
            labels state hinjective horder (presentations atom) kind (hregular atom) hzero particle
  · rintro query ⟨atom, equal⟩
    change state.2 atom.1 = (query : ℝ) at equal
    have hzero : 0 ≤ state.2 atom.1 := by
      rw [equal]
      exact query.2
    have collision := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
      labels hepsilon state hinjective horder (presentations atom.1) atom.2
      (hregular atom.1) hzero
    have timeEqual : (⟨state.2 atom.1, hzero⟩ : ℝ≥0) = query := Subtype.ext equal
    refine ⟨labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomFirst)), ?_⟩
    simpa only [timeEqual] using collision.discontinuities.first

/-- Complete regular C/O data give all five actual global admissibility
fields, with no C-only or global nonnegative-time assumption. -/
theorem admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) :
    AdmissibleTrajectory epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) := by
  refine
    { piecewiseAffine := fun particle ↦
        hpath.piecewiseAffineParticle_definition73AssembledTrajectory
          labels state.1 state.2 particle
      positionContinuous := fun particle ↦
        hpath.continuous_position_definition73AssembledTrajectory_of_allRegular
          labels presentations epsilon state hregular horder particle
      velocityLeftContinuous := fun particle query ↦
        hpath.velocityLeftContinuousAt_definition73AssembledTrajectory
          labels state.1 state.2 particle query
      discontinuityTimesDiscrete :=
        hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_isDiscrete
          labels state.1 state.2
      collisionLaw := ?_ }
  intro query discontinuity
  rw [hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
    labels presentations hepsilon state hregular horder hinjective] at discontinuity
  obtain ⟨atom, equal⟩ := discontinuity
  change state.2 atom.1 = (query : ℝ) at equal
  have hzero : 0 ≤ state.2 atom.1 := by
    rw [equal]
    exact query.2
  have collision := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
    labels hepsilon state hinjective horder (presentations atom.1) atom.2
    (hregular atom.1) hzero
  have timeEqual : (⟨state.2 atom.1, hzero⟩ : ℝ≥0) = query := Subtype.ext equal
  refine ⟨labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomFirst)),
    labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomSecond)),
    definition73ContactNormal epsilon
      (state.2 atom.1, (presentations atom.1).incomingPhasePair state.1), ?_⟩
  simpa only [timeEqual] using collision

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
