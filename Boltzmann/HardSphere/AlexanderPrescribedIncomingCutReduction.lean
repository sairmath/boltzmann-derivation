module

public import Boltzmann.HardSphere.AlexanderIncomingCutGate
public import Boltzmann.HardSphere.AlexanderPrescribedObservationReduction

/-!
# A same-band physical reduction of the actual incoming event prefix

At an observation strictly above the given positive band's lower endpoint,
construct an EARLIER collision-free cut in that SAME band. Its closed events
are exactly the original strict incoming events. The actual original word,
source parse, atom realization and genuine maximal-flight correspondence then
construct the existing prescribed reduction at this earlier cut.

The unchanged concrete prescribed governing Boolean agrees at the two
observations for every unordered pair. This is NOT a claimed reduction of
the whole original closed history at the later endpoint, nor an inhabitant
of its semantic-oracle interface. First-band/zero-layer and layer-boundary
cases are not silently reindexed or erased.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix
open scoped NNReal

/-- Construct a genuine same-band earlier closed reduction representing
EXACTLY the strict event prefix at the original incoming observation. All
actual particles, source atoms, oriented incidence, parent order and maximal
pieces are retained by the existing construction. The same duration and
positive band index are kept; no arbitrary reduction is assumed. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_incomingCutReduction
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (ell : ℕ) (positive : 1 ≤ ell)
    (tau T : ℝ≥0) (duration : 0 < tau) (band : InPrescribedLayerBand ell tau T) :
    ∃ (U : ℝ≥0) (word : List (AlexanderBackwardPair data.incidence.lineCount))
        (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
        (parsed : AlexanderPrescribedWordParse data labels word completed),
      ((ell - 1 : ℕ) : ℝ≥0) * tau < U ∧ U < T ∧ ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory U ∧
      (∀ t : ℝ≥0, Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t → (t < T ↔ t ≤ U)) ∧
      (observationMolecule actual parsed source ell positive tau).IsCMolecule ∧
      Nonempty (AtomSubmoleculeRealization data
        (observationMolecule actual parsed source ell positive tau) completed) ∧
      Nonempty (PrescribedTopologicalReduction
        (observationMolecule actual parsed source ell positive tau) ε certificate.trajectory tau U) ∧
      ∀ pair : DistinctParticlePair data.incidence.lineCount,
        alexanderPrescribedHistoryGoverningProperty data labels U (certificate.history U) pair =
          alexanderPrescribedHistoryGoverningProperty data labels T (certificate.history T) pair := by
  obtain ⟨U, after, earlier, free, exactLaw⟩ :=
    certificate.parsedPrescribed_exists_incomingClosedCut
      (band.positive_of_index_pos positive).2.1
  obtain ⟨word, completed, actual, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix T
  have cutBand : InPrescribedLayerBand ell tau U :=
    Or.inr ⟨positive, after, earlier.le.trans band.upper⟩
  exact ⟨U, word, completed, actual, parsed, after, earlier, free, exactLaw,
    observationMolecule_isCMolecule actual parsed source ell positive tau,
    ⟨observationRealization actual parsed source ell positive tau⟩,
    ⟨observationPrescribedReduction certificate actual parsed source ell positive tau exactLaw
      earlier duration cutBand⟩,
    fun pair => alexanderPrescribedHistoryGoverningProperty_eq_at_incomingClosedCut
      data labels certificate.admissible actual free exactLaw pair⟩

end Boltzmann.HardSphere
