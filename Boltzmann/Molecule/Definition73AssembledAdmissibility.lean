module

public import Boltzmann.Molecule.Definition73AssembledTrajectoryRegularity
public import Boltzmann.Molecule.Definition73AssembledCollision

/-!
# Genuine admissibility of the assembled regular C-trajectory

Locked source: arXiv:2408.07818v3, Definition 3.7, Definition 3.8,
Remark 7.4(1), and equation (7.15), printed pages 27--28 and 64--67.
The already defined all-line trajectory satisfies every original
admissibility field for complete regular C-data with strict parent order
and an explicitly injective real event-time map.

No global nonnegativity premise is added. A physical discontinuity supplies
an actual atom whose real time equals the nonnegative query, and conversely
each such atom produces the genuine collision already proved for the
assembled trajectory. Negative atom times are absent from the exact
nonnegative-axis event carrier; they are not clamped to zero. Empty lines
and empty atom carriers are retained.

Injectivity remains an explicit separation hypothesis, not a consequence
of the paper's partial-order domain. No same-component tie-nullity,
maximal-piece or topological-reduction equivalence, prescribed governing
rule, physical-indicator equality, or Proposition 7.5 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The global discontinuity carrier is exactly the preimage of the
original real atom-time range, with no substitution for negative times. -/
theorem velocityDiscontinuityTimes_definition73AssembledTrajectory_eq_of_injectiveTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hC : M.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) :
    velocityDiscontinuityTimes
        (hpath.definition73AssembledTrajectory labels state.1 state.2) =
      (fun query : ℝ≥0 ↦ (query : ℝ)) ⁻¹' Set.range state.2 := by
  apply Set.Subset.antisymm
  · exact hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_subset
      labels state.1 state.2
  · rintro query ⟨atom, equal⟩
    have hzero : 0 ≤ state.2 atom := by
      rw [equal]
      exact query.2
    have collision := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
      labels hepsilon state hinjective horder (presentations atom) (hC atom)
      (hregular atom) hzero
    have timeEqual : (⟨state.2 atom, hzero⟩ : ℝ≥0) = query := Subtype.ext equal
    refine ⟨labels (M.lineOfEdge (M.portEdge (presentations atom).bottomFirst)), ?_⟩
    simpa only [timeEqual] using collision.discontinuities.first

/-- All five fields of the original global admissible-trajectory predicate
are derived for the actual assembly. Only each queried collision time is
shown nonnegative; the entire real event-time tuple need not be. -/
theorem admissibleTrajectory_definition73AssembledTrajectory_of_injectiveTimes
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hC : M.IsCMolecule)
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
        hpath.continuous_position_definition73AssembledTrajectory_of_regular
          labels presentations epsilon state hC hregular horder particle
      velocityLeftContinuous := fun particle query ↦
        hpath.velocityLeftContinuousAt_definition73AssembledTrajectory
          labels state.1 state.2 particle query
      discontinuityTimesDiscrete :=
        hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_isDiscrete
          labels state.1 state.2
      collisionLaw := ?_ }
  intro query hquery
  rcases hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_subset
      labels state.1 state.2 hquery with ⟨atom, equal⟩
  have hzero : 0 ≤ state.2 atom := by
    rw [equal]
    exact query.2
  have collision := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
    labels hepsilon state hinjective horder (presentations atom) (hC atom)
    (hregular atom) hzero
  have timeEqual : (⟨state.2 atom, hzero⟩ : ℝ≥0) = query := Subtype.ext equal
  refine ⟨labels (M.lineOfEdge (M.portEdge (presentations atom).bottomFirst)),
    labels (M.lineOfEdge (M.portEdge (presentations atom).bottomSecond)),
    definition73ContactNormal epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1), ?_⟩
  simpa only [timeEqual] using collision

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
