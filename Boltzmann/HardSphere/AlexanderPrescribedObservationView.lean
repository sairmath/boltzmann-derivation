module

public import Boltzmann.HardSphere.AlexanderPrescribedObservationReduction
public import Boltzmann.HardSphere.TruncatedDynamics

/-!
# Exact physical labels on the constructed observation view

The literal prescribed prefix retains every source particle-line identity,
so its existing normalized labeling is already a genuine bijection. Actual
member-edge realization proves agreement with the canonical oriented
segment representative in the unchanged Definition 4.3 interface.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {γ : RawTrajectory d data.incidence.lineCount} {S : ℝ≥0}
  {word : List (AlexanderBackwardPair data.incidence.lineCount)} {completed : AtomSubmolecule data}

/-- The existing positive prefix view, with the SAME original physical
particle labeling, including vacant lines and isolated particles. -/
def observationPrefixView
    (actual : ActualBackwardCollisionWord ε γ S word)
    (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)
    (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0) :
    Definition43PositiveCMoleculePrefixView data.incidence.lineCount where
  data := observationMolecule actual parsed source ell positive tau
  wellFormed := observationMoleculeWellFormed actual parsed source ell positive tau
  isCMolecule := observationMolecule_isCMolecule actual parsed source ell positive tau
  particleLabelEquiv := labels

/-- The required Definition 4.3 label agreement follows from the genuine
physical member-edge map, not from the equality of line and particle counts. -/
theorem observationPrescribedReduction_particleLabelAgreement
    {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε Pro Z) {T : ℝ≥0}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory S word)
    (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)
    (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0)
    (exactLaw : ∀ t, CollisionAt ε certificate.trajectory t → (t < S ↔ t ≤ T))
    (after : T < S) (duration : 0 < tau) (band : InPrescribedLayerBand ell tau T) :
    Definition43PositiveParticleLabelAgreement
      (observationPrefixView actual parsed source ell positive tau)
      (observationPrescribedReduction certificate actual parsed source ell positive tau exactLaw
        after duration band) := by
  intro segment
  exact (closedSegmentPieceEquiv_realizes_of_mem certificate actual parsed source after exactLaw
    segment ((incidence data completed).firstEdge_mem_segment
      (observationMoleculeWellFormed actual parsed source ell positive tau).linePathWellFormed segment)).1.symm

end Boltzmann.Molecule.AlexanderPrescribedPrefix
