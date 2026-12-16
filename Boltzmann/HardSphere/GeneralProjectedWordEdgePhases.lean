module

public import Boltzmann.HardSphere.GeneralProjectedWordSideIncidence
public import Boltzmann.HardSphere.CanonicalCollisionWordEdgePhases

/-!
# Actual inverse-clock edge phases under general component projection

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8,
3.15--3.17 and 5.14, with Definition 7.3 and Remark 7.4(1).

The local certificate is the EXISTING general-prescription projected
certificate for the global-history pullback rule. Its actual trajectory
is literally the ambient trajectory on the embedded physical coordinates.
At corresponding actual collision atoms, both certificates' derived full
outgoing right limits therefore have the same coordinate limit. Uniqueness
of that limit and injectivity of free transport identify their actual
outgoing inverse-clock phases, without aligning ordered collision witnesses.

The actual edge-phase definition uses the original projected initial datum
on gap zero. On a positive gap it uses the previous OWN touching event.
The already proved exact touch-atom enumeration identifies that event and
the SAME existing edge map retains its literal gap rank. Consequently the
actual edge phases agree on every raw edge, including untouched lines.

No local-oracle agreement, future free-flight hypothesis, phase alignment,
terminal noncollision condition, layer correspondence, or new dynamics
certificate is supplied. Query-time collisions are not executed by either
strict word. This does not identify independently prescribed local flow or
prove semantic component restriction closure or an operator factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Filter Set Classical
open scoped NNReal Topology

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

local notation "LocalCertificate" => definition514GeneralPrescriptionProjectedDynamicsCertificate
  M Hprev context ambientLabels z0 certificate part componentLabels
local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "Embedding" => definition514ComponentIndexEmbedding M Hprev ambientLabels
  part componentLabels
local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular

/-- Actual outgoing phase equality at the SAME corresponding collision
atom, on every embedded physical coordinate. Both limits are derived from
the supplied certificates; their pair-slot orientation is irrelevant. -/
theorem definition514GeneralProjectedComponentWord_outgoingLinePhases_eq
    (atom : (physicalCollisionWordRawIncidence LocalWord).Atom)
    (particle : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    (LocalCertificate).strictPastOutgoingLinePhases
      (M := physicalCollisionWordRawIncidence LocalWord)
      (Projected).strictPastCollisionWordLineLabeling Projected
      (Fin.cast (Projected).strictPastCollisionOrderedPairs_length
        ((physicalCollisionWordAtomEquivIdentity LocalWord).symm atom))
      (physicalCollisionWordLineEquivIdentity LocalWord particle) =
    certificate.strictPastOutgoingLinePhases
      (M := physicalCollisionWordRawIncidence AmbientWord)
      regular.strictPastCollisionWordLineLabeling regular
      (Fin.cast regular.strictPastCollisionOrderedPairs_length
        ((physicalCollisionWordAtomEquivIdentity AmbientWord).symm ((AtomEquiv) atom).1))
      (physicalCollisionWordLineEquivIdentity AmbientWord ((Embedding) particle)) := by
  let localIndex := Fin.cast (Projected).strictPastCollisionOrderedPairs_length
    ((physicalCollisionWordAtomEquivIdentity LocalWord).symm atom)
  let ambientIndex := Fin.cast regular.strictPastCollisionOrderedPairs_length
    ((physicalCollisionWordAtomEquivIdentity AmbientWord).symm ((AtomEquiv) atom).1)
  let localOutgoing := (LocalCertificate).strictPastOutgoingLinePhases
    (M := physicalCollisionWordRawIncidence LocalWord)
    (Projected).strictPastCollisionWordLineLabeling Projected localIndex
    (physicalCollisionWordLineEquivIdentity LocalWord particle)
  let ambientOutgoing := certificate.strictPastOutgoingLinePhases
    (M := physicalCollisionWordRawIncidence AmbientWord)
    regular.strictPastCollisionWordLineLabeling regular ambientIndex
    (physicalCollisionWordLineEquivIdentity AmbientWord ((Embedding) particle))
  have timeEq : regular.strictPastCollisionTime ambientIndex =
      (Projected).strictPastCollisionTime localIndex :=
    definition514GeneralProjectedComponentWordAtomEquiv_time M Hprev context ambientLabels
      z0 certificate part componentLabels regular atom
  have localLimit : Tendsto (fun time => certificate.trajectory time ((Embedding) particle))
      (𝓝[Ioi ((Projected).strictPastCollisionTime localIndex)]
        ((Projected).strictPastCollisionTime localIndex))
      (𝓝 (Kinetic.freeTransport ((Projected).strictPastCollisionTime localIndex : ℝ)
        localOutgoing)) := by
    exact (tendsto_pi_nhds.mp
      ((LocalCertificate).strictPastLinePhases_actualUpdate
        (M := physicalCollisionWordRawIncidence LocalWord)
        (Projected).strictPastCollisionWordLineLabeling Projected localIndex).2.2) particle
  have ambientLimit : Tendsto (fun time => certificate.trajectory time ((Embedding) particle))
      (𝓝[Ioi (regular.strictPastCollisionTime ambientIndex)]
        (regular.strictPastCollisionTime ambientIndex))
      (𝓝 (Kinetic.freeTransport (regular.strictPastCollisionTime ambientIndex : ℝ)
        ambientOutgoing)) := by
    exact (tendsto_pi_nhds.mp
      (certificate.strictPastLinePhases_actualUpdate
        (M := physicalCollisionWordRawIncidence AmbientWord)
        regular.strictPastCollisionWordLineLabeling regular ambientIndex).2.2)
      ((Embedding) particle)
  rw [timeEq] at ambientLimit
  change localOutgoing = ambientOutgoing
  apply (Kinetic.freeTransportEquiv ((Projected).strictPastCollisionTime localIndex : ℝ)).injective
  exact tendsto_nhds_unique localLimit ambientLimit

/-- Actual projected edge phases equal the ambient actual edge phases
through the SAME literal component gap-edge equivalence. Gap zero uses
the original initial datum; positive gaps use the previous OWN event. -/
theorem definition514GeneralProjectedComponentWordEdgePhases_eq
    (edge : (physicalCollisionWordRawIncidence LocalWord).Edge) :
    (LocalCertificate).strictPastCollisionWordEdgePhases Projected edge =
      certificate.strictPastCollisionWordEdgePhases regular ((EdgeEquiv) edge).1 := by
  obtain ⟨⟨particle, gap⟩, rfl⟩ :=
    (physicalCollisionWordEdgeEquivIdentity LocalWord).surjective edge
  change (LocalCertificate).strictPastCollisionWordEdgePhases Projected
      (physicalCollisionWordGapEdge LocalWord particle gap) =
    certificate.strictPastCollisionWordEdgePhases regular
      ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord particle gap)).1
  rw [definition514GeneralProjectedComponentWordEdgeEquiv_gap]
  simp only [physicalCollisionWordGapEdge]
  refine ((LocalCertificate).strictPastCollisionWordEdgePhases_naming Projected
    ⟨particle, gap⟩).trans ?_
  rw [certificate.strictPastCollisionWordEdgePhases_naming regular]
  by_cases zeroGap : gap.val = 0
  · simp only [ModifiedDynamicsCertificate.strictPastCollisionWordGapPhase,
      Fin.val_cast, dite_eq_left zeroGap]
    rfl
  · have previousBound : gap.val - 1 < physicalCollisionWordTouchCount LocalWord particle := by
      have bound := gap.isLt
      omega
    let previous : Fin (physicalCollisionWordTouchCount LocalWord particle) :=
      ⟨gap.val - 1, previousBound⟩
    have outgoing := definition514GeneralProjectedComponentWord_outgoingLinePhases_eq M Hprev
      context ambientLabels z0 certificate part componentLabels regular
      (physicalCollisionWordTouchAtom LocalWord particle previous) particle
    rw [definition514GeneralProjectedComponentWordAtomEquiv_touchAtom] at outgoing
    simp only [physicalCollisionWordTouchAtom, Equiv.symm_apply_apply] at outgoing
    simp only [ModifiedDynamicsCertificate.strictPastCollisionWordGapPhase,
      Fin.val_cast, Fin.cast_mk, dite_eq_right zeroGap, physicalCollisionWordTouchEvent, previous]
      at outgoing ⊢
    exact outgoing

end

end Boltzmann.HardSphere
