module

public import Boltzmann.HardSphere.ExactPenroseEquation510
public import Boltzmann.Molecule.LabeledAssociatedTopologicalReduction

/-!
# The certified overlap factor is exact labeled associated support

The O-atom particle-pair law in the existing certified schedule follows from
the full reduction's actual overlap incidence and its canonical line-label
agreement.  Both genuine bottom-port particles belong to the embedded
unordered overlap pair, and their molecular line identities are distinct.

Consequently the existing certified order event is exactly nonempty labeled
associated reduction support on the SAME entire-particle-set truncated
partial trajectory.  Neither the trajectory nor its physical local clock is
changed.  This does not identify the full reduction with the literal paper
order event, pair-composed cluster trajectories, or independently evolved
component partial trajectories.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Canonical line-label agreement and the actual bottom-port incidences
determine the complete unordered particle pair of every embedded O-atom. -/
theorem definition57ExactOverlapPair_eq_of_matchesCanonicalLabels
    {d ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (M : Definition57OneLayerMolecule ell)
    {trajectory : RawTrajectory d M.molecule.data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction M.molecule.data epsilon trajectory tau)
    (matchesLabels : AssociatedTopologicalReduction.MatchesNormalizedLineLabels
      Identity.equivFin reduction)
    (atom : Definition57LayerOAtom M) :
    (reduction.events.overlapEmbedding atom.1).pair =
      definition57ExactOAtomParticlePair M atom := by
  let ports := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  let firstEdge := M.molecule.data.incidence.portEdge ports.first
  let secondEdge := M.molecule.data.incidence.portEdge ports.second
  let firstParticle : Fin M.molecule.data.incidence.lineCount :=
    Identity.equivFin (M.molecule.data.incidence.lineOfEdge firstEdge)
  let secondParticle : Fin M.molecule.data.incidence.lineCount :=
    Identity.equivFin (M.molecule.data.incidence.lineOfEdge secondEdge)
  have hfirstTouch := reduction.overlap_incidence atom.1
    (M.molecule.data.incidence.maximalOvSegmentOf firstEdge) .bottom
    ⟨firstEdge, M.molecule.data.incidence.mem_maximalOvSegmentOf firstEdge,
      RawIncidence.edgeAtAtomOnBottom_portEdge ports.first_mem⟩
  have hsecondTouch := reduction.overlap_incidence atom.1
    (M.molecule.data.incidence.maximalOvSegmentOf secondEdge) .bottom
    ⟨secondEdge, M.molecule.data.incidence.mem_maximalOvSegmentOf secondEdge,
      RawIncidence.edgeAtAtomOnBottom_portEdge ports.second_mem⟩
  have hfirst : firstParticle ∈ (reduction.events.overlapEmbedding atom.1).pair := by
    change Identity.equivFin (M.molecule.data.incidence.lineOfEdge firstEdge) ∈ _
    rw [← matchesLabels firstEdge]
    exact hfirstTouch.2
  have hsecond : secondParticle ∈ (reduction.events.overlapEmbedding atom.1).pair := by
    change Identity.equivFin (M.molecule.data.incidence.lineOfEdge secondEdge) ∈ _
    rw [← matchesLabels secondEdge]
    exact hsecondTouch.2
  have hne : firstParticle ≠ secondParticle := by
    intro heq
    exact ports.lineOfPortEdge_ne M.molecule.wellFormed.linePathWellFormed
      (Identity.equivFin.injective heq)
  have hpair := (Sym2.mem_and_mem_iff hne).mp ⟨hfirst, hsecond⟩
  simpa only [definition57ExactOAtomParticlePair, definition57ExactOAtomLinePair,
    Sym2.map_mk, firstParticle, secondParticle, firstEdge, secondEdge, ports] using hpair

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}

/-- Construct the existing certified schedule from the existing labeled
reduction of its exact original truncated partial trajectory.  The reduction
and canonical line law are retained literally; the event-pair field is proved. -/
def definition57ExactCertifiedOverlapScheduleOfLabeledReduction
    (labeled : LabeledAssociatedTopologicalReduction M.molecule.data epsilon
      (definition57ExactMoleculePartialTrajectory truncated M ambient z0)
      tau Identity.equivFin) :
    Definition57ExactCertifiedOverlapSchedule truncated M ambient z0 where
  reduction := labeled.reduction
  particleLines := labeled.matchesLabels
  event_pair_eq := definition57ExactOverlapPair_eq_of_matchesCanonicalLabels
    M labeled.reduction labeled.matchesLabels

/-- The full certified schedule and the label-compatible support contain
exactly the same existence information on the SAME physical trajectory. -/
theorem definition57ExactCertifiedOverlapOrderEvent_iff_nonemptyLabeledReduction :
    Definition57ExactCertifiedOverlapOrderEvent truncated M ambient z0 ↔
      Nonempty (LabeledAssociatedTopologicalReduction M.molecule.data epsilon
        (definition57ExactMoleculePartialTrajectory truncated M ambient z0)
        tau Identity.equivFin) := by
  constructor
  · rintro ⟨schedule⟩
    exact ⟨⟨schedule.reduction, schedule.particleLines⟩⟩
  · rintro ⟨labeled⟩
    exact ⟨definition57ExactCertifiedOverlapScheduleOfLabeledReduction labeled⟩

/-- The same exact bridge expressed using the pre-existing labeled
associated-support predicate at a positive physical layer width. -/
theorem definition57ExactCertifiedOverlapOrderEvent_iff_labeledAssociatedSupport
    {width : PositiveLayerWidth}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon width.1 Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M)
    (z0 : Definition51FullConfiguration d N) :
    Definition57ExactCertifiedOverlapOrderEvent truncated M ambient z0 ↔
      reducesByLabeledAssociatedTopologicalReductionCertificate d M.molecule.data
        epsilon width Identity.equivFin
        (definition57ExactMoleculePartialTrajectory truncated M ambient z0) :=
  definition57ExactCertifiedOverlapOrderEvent_iff_nonemptyLabeledReduction

end

end Boltzmann.HardSphere
