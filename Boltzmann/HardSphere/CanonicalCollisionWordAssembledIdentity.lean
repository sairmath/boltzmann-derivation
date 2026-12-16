module

public import Boltzmann.HardSphere.CanonicalCollisionWordGapTrajectory
public import Boltzmann.HardSphere.PhysicalCollisionWordActualStructure
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader

/-!
# The actual canonical word assembles the incoming history continuation

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8 and
3.15--3.17, and Definition 7.3 with Remark 7.4(1), printed pages
25--30 and 64--65. The original word's constructed line paths, genuine
all-edge phases and SAME real event clocks give exactly the literal
incoming-history free continuation, at EVERY nonnegative time and on
EVERY original physical particle.

The actual parent-time order provides an owned edge cell at each time.
Its original edge identity is decoded to the SAME physical particle and
gap. Both the genuine assembled reader and the independently proved
continuation reader therefore evaluate to free transport of that exact
gap phase. No phase alignment or edge-coverage premise is supplied.

This equality includes isolated particles, query zero, original zero-time
events, and the unbounded final gaps. A query-time collision is not
executed: the continuation keeps the original incoming query value.
There is no equality to the original trajectory's unrestricted future,
layer/noGrid hypothesis, reduction, governing-oracle identification,
measurable event-code selection or almost-everywhere assertion here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- Exact global equality of the constructed actual assembly with the
literal free continuation of the SAME original closed incoming history. -/
theorem strictPastCollisionWordAssembledTrajectory_eq_historyFreeContinuation :
    (physicalCollisionWordRawIncidence_linePathWellFormed
      regular.strictPastCollisionOrderedPairs).definition73AssembledTrajectory
        regular.strictPastCollisionWordLineLabeling
        (certificate.strictPastCollisionWordEdgePhases regular)
        (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) =
      historyFreeContinuation (restrictTrajectory certificate.trajectory query) := by
  let word := regular.strictPastCollisionOrderedPairs
  let hpath := physicalCollisionWordRawIncidence_linePathWellFormed word
  let times : Definition73RealAtomTimes (physicalCollisionWordRawIncidence word) :=
    fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)
  have order : ∀ parent child, (physicalCollisionWordRawIncidence word).Parent parent child →
      times child < times parent := by
    intro parent child related
    exact regular.strictPastCollisionWordAtomTime_lt_of_parent parent child related
  funext time particle
  obtain ⟨edge, ⟨owner, cell⟩, _⟩ :=
    hpath.existsUnique_edge_mem_definition73EdgeTimeCell times order
      (physicalCollisionWordLineEquivIdentity word particle) time
  obtain ⟨⟨original, gap⟩, rfl⟩ :=
    (physicalCollisionWordEdgeEquivIdentity word).surjective edge
  rw [physicalCollisionWordRawIncidence_lineOfEdge_naming] at owner
  have sameParticle : original = particle :=
    (physicalCollisionWordLineEquivIdentity word).injective owner
  subst original
  have assembled := hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell
    regular.strictPastCollisionWordLineLabeling
    (certificate.strictPastCollisionWordEdgePhases regular) times order
    (physicalCollisionWordEdgeEquivIdentity word ⟨particle, gap⟩) time cell
  rw [physicalCollisionWordRawIncidence_lineOfEdge_naming,
    regular.strictPastCollisionWordLineLabeling_naming,
    certificate.strictPastCollisionWordEdgePhases_naming regular] at assembled
  have gapCell : time ∈ definition73EdgeTimeCell
      (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ))
      (physicalCollisionWordGapEdge regular.strictPastCollisionOrderedPairs particle gap) := cell
  exact assembled.trans
    (certificate.historyFreeContinuation_eq_freeTransport_gapPhase
      regular particle gap time gapCell).symm

/-- The constructed assembly retains the entire original CLOSED history,
including its incoming query endpoint; no original future equality is used. -/
theorem restrictTrajectory_strictPastCollisionWordAssembledTrajectory :
    restrictTrajectory
      ((physicalCollisionWordRawIncidence_linePathWellFormed
        regular.strictPastCollisionOrderedPairs).definition73AssembledTrajectory
          regular.strictPastCollisionWordLineLabeling
          (certificate.strictPastCollisionWordEdgePhases regular)
          (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ))) query =
      restrictTrajectory certificate.trajectory query := by
  rw [certificate.strictPastCollisionWordAssembledTrajectory_eq_historyFreeContinuation regular]
  exact restrictTrajectory_historyFreeContinuation (restrictTrajectory certificate.trajectory query)

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
