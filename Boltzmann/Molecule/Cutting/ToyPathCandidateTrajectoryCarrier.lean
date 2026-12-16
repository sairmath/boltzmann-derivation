module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateParticleLabels
public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonTrajectory
public import Boltzmann.Molecule.AssociatedSupportNaturality
public import Boltzmann.HardSphere.Remark513Equation532PhysicalConfigurationEquiv

/-!
# Actual candidate trajectory on its original line-count carrier

The coordinate equivalence first recovers the original line identity and
then reads its already constructed positive physical label. It does not
use an equality of carrier cardinalities. The trajectory is pulled back by
the existing configuration equivalence. The full associated reduction is
transported by the existing molecule-isomorphism/conjugacy theorem, with
the molecule isomorphism equal to the identity. Thus the candidate, all
original port/segment incidences, clock and horizon remain unchanged.

The certificate interface requires a supplied actual reduction on the
native appended carrier; this file does not assert its existence or any
kernel mass or prescribed-dynamics realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂

/-- Read each actual line-count coordinate through its original line
identity and the original positive physical label. -/
def candidateParticleEquiv :
    Fin (M).data.incidence.lineCount ≃ Fin ((2 * m + 2) + 2) :=
  Identity.equivFin.symm.trans
    (candidateLineEquivParticle parameters hL m hcap₁ hcap₂)

/-- Pull a native trajectory back to the original candidate line-count
carrier using the existing finite-coordinate configuration transport. -/
def candidateTrajectoryOnLineCount {d : ℕ}
    (gamma : RawTrajectory d ((2 * m + 2) + 2)) :
    RawTrajectory d (M).data.incidence.lineCount :=
  fun time => configurationEquivOfFinEquiv d
    (candidateParticleEquiv parameters hL m hcap₁ hcap₂) (gamma time)

/-- Literal pointwise conjugacy, including both position and velocity. -/
theorem candidateTrajectoryOnLineCount_conjugate {d : ℕ}
    (gamma : RawTrajectory d ((2 * m + 2) + 2)) :
    TrajectoryConjugate
      (candidateTrajectoryOnLineCount parameters hL m hcap₁ hcap₂ gamma)
      gamma (candidateParticleEquiv parameters hL m hcap₁ hcap₂) :=
  fun _ _ => rfl

/-- Every original line reads exactly its actual physical particle. -/
theorem candidateTrajectoryOnLineCount_line {d : ℕ}
    (gamma : RawTrajectory d ((2 * m + 2) + 2))
    (time : ℝ≥0) (line : (M).data.incidence.Line) :
    candidateTrajectoryOnLineCount parameters hL m hcap₁ hcap₂ gamma time
        (Identity.equivFin line) =
      gamma time (candidateLineEquivParticle parameters hL m hcap₁ hcap₂ line) := by
  change gamma time
    (candidateLineEquivParticle parameters hL m hcap₁ hcap₂
      (Identity.equivFin.symm (Identity.equivFin line))) = _
  rw [Equiv.symm_apply_apply]

/-- Original pointwise non-overlap is preserved in both directions. -/
theorem candidateTrajectoryOnLineCount_nonoverlap_iff {d : ℕ}
    (gamma : RawTrajectory d ((2 * m + 2) + 2)) (epsilon : ℝ) (time : ℝ≥0) :
    Boltzmann.Nonoverlap epsilon
        (candidateTrajectoryOnLineCount parameters hL m hcap₁ hcap₂ gamma time) ↔
      Boltzmann.Nonoverlap epsilon (gamma time) := by
  let e := candidateParticleEquiv parameters hL m hcap₁ hcap₂
  constructor
  · intro h first second hne
    have hne' : e.symm first ≠ e.symm second := fun heq =>
      hne (e.symm.injective heq)
    have hpair := h (e.symm first) (e.symm second) hne'
    change epsilon ≤ dist (Boltzmann.position (gamma time (e (e.symm first))))
      (Boltzmann.position (gamma time (e (e.symm second)))) at hpair
    simpa only [Equiv.apply_symm_apply] using hpair
  · intro h first second hne
    exact h (e first) (e second) (fun heq => hne (e.injective heq))

/-- Transport the complete supplied associated reduction, using the
identity on the original candidate molecule and the actual particle map. -/
def candidateAssociatedReductionOnLineCount {d : ℕ}
    {gamma : RawTrajectory d ((2 * m + 2) + 2)} {epsilon : ℝ} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction (M).data epsilon gamma tau) :
    AssociatedTopologicalReduction (M).data epsilon
      (candidateTrajectoryOnLineCount parameters hL m hcap₁ hcap₂ gamma) tau :=
  reduction.isoTransport (MoleculeDataIso.refl (M).data)
    (candidateTrajectoryOnLineCount_conjugate parameters hL m hcap₁ hcap₂ gamma).symm
    reduction.moleculeWellFormed

private theorem identity_segment (segment : (M).data.incidence.MaximalOvSegment) :
    (MoleculeDataIso.refl (M).data).incidenceIso.cSkeletonEdgeEquiv segment = segment := by
  apply Subtype.ext
  ext edge
  simp [RawIncidenceIso.cSkeletonEdgeEquiv, MoleculeDataIso.refl, RawIncidenceIso.refl]

/-- The actual atom clock and complete global piece time carriers stay
fixed; piece particles are read back through the same original equivalence. -/
theorem candidateAssociatedReductionOnLineCount_preserves {d : ℕ}
    {gamma : RawTrajectory d ((2 * m + 2) + 2)} {epsilon : ℝ} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction (M).data epsilon gamma tau) :
    (∀ atom, (candidateAssociatedReductionOnLineCount parameters hL m hcap₁ hcap₂
        reduction).events.eventTime atom = reduction.events.eventTime atom) ∧
    (∀ segment, ((candidateAssociatedReductionOnLineCount parameters hL m hcap₁ hcap₂
        reduction).segmentPieceEquiv segment).val.times =
      (reduction.segmentPieceEquiv segment).val.times) ∧
    (∀ segment, ((candidateAssociatedReductionOnLineCount parameters hL m hcap₁ hcap₂
        reduction).segmentPieceEquiv segment).val.particle =
      (candidateParticleEquiv parameters hL m hcap₁ hcap₂).symm
        (reduction.segmentPieceEquiv segment).val.particle) := by
  let iso := MoleculeDataIso.refl (M).data
  let h := (candidateTrajectoryOnLineCount_conjugate parameters hL m hcap₁ hcap₂ gamma).symm
  refine ⟨?_, ?_, ?_⟩
  · intro atom
    exact reduction.isoTransport_eventTime iso h reduction.moleculeWellFormed atom
  · intro segment
    have hp := reduction.isoTransport_segmentPieceEquiv_times iso h
      reduction.moleculeWellFormed segment
    rw [show iso.incidenceIso.cSkeletonEdgeEquiv segment = segment from
      identity_segment parameters hL m hcap₁ hcap₂ segment] at hp
    exact hp
  · intro segment
    have hp := reduction.isoTransport_segmentPieceEquiv_particle iso h
      reduction.moleculeWellFormed segment
    rw [show iso.incidenceIso.cSkeletonEdgeEquiv segment = segment from
      identity_segment parameters hL m hcap₁ hcap₂ segment] at hp
    exact hp

/-- A supplied actual native reduction gives the original associated
operator's certificate predicate on its required original particle carrier. -/
theorem candidate_reducesByAssociatedTopologicalReductionCertificate {d : ℕ}
    {gamma : RawTrajectory d ((2 * m + 2) + 2)} {epsilon : ℝ}
    (tau : PositiveLayerWidth)
    (reduction : AssociatedTopologicalReduction (M).data epsilon gamma tau.1) :
    reducesByAssociatedTopologicalReductionCertificate d (M).data epsilon tau
      (candidateTrajectoryOnLineCount parameters hL m hcap₁ hcap₂ gamma) :=
  ⟨candidateAssociatedReductionOnLineCount parameters hL m hcap₁ hcap₂ reduction⟩

end

end Boltzmann.Molecule.ToyPathSequence
