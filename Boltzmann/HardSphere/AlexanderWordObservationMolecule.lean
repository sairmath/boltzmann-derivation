module

public import Boltzmann.HardSphere.AlexanderWordLineTraversal
public import Boltzmann.HardSphere.AlexanderWordChronologicalEvents
public import Boltzmann.HardSphere.AlexanderObservationLayers

/-!
# Actual event-layered molecules constructed from a collision word

The complete raw incidence, path, arity and parent certificates are already
constructed from the literal word. Here its actual event times give the
existing positive observation layers, with the ORIGINAL duration and layer
count. All physical particles start in layer one and finish at the root
sentinel. The link carrier is explicitly empty, not a claim of uniqueness
of arbitrary initial links. No ambient source molecule or parse is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical
open scoped NNReal

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule Set

variable {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {S : ℝ≥0}
  {word : List (AlexanderBackwardPair N)} (actual : ActualBackwardCollisionWord ε γ S word)

/-- Choose the already CONSTRUCTED actual atom/event equivalence once, so
all times, layers and physical pair witnesses use the same map. -/
def eventEquiv : (incidence word).Atom ≃ {t : ℝ≥0 // CollisionAt ε γ t ∧ t < S} :=
  actual.exists_parentOrderedIncidenceEvents.choose

/-- The physical clock of a literal word atom. -/
def eventTime (atom : (incidence word).Atom) : ℝ≥0 := (eventEquiv actual atom).1

/-- Every represented atom is an actual collision, not an abstract time tag. -/
theorem eventTime_collision (atom : (incidence word).Atom) :
    CollisionAt ε γ (eventTime actual atom) := (eventEquiv actual atom).2.1

/-- The atom carrier is strict at the incoming observation. -/
theorem eventTime_lt (atom : (incidence word).Atom) : eventTime actual atom < S :=
  (eventEquiv actual atom).2.2

/-- The chosen actual clock retains strict time order along source bonds. -/
theorem eventTime_parent_order {parent child : (incidence word).Atom}
    (step : (incidence word).Parent parent child) :
    eventTime actual child < eventTime actual parent :=
  actual.exists_parentOrderedIncidenceEvents.choose_spec.1 step

/-- Both ordered physical labels and their oriented normal are retained. -/
theorem eventTime_pair (atom : (incidence word).Atom) :
    ∃ normal : Boltzmann.Velocity d,
      CollisionAtPair ε γ (eventTime actual atom) (pairAt word atom.val).1.1
        (pairAt word atom.val).1.2 normal :=
  actual.exists_parentOrderedIncidenceEvents.choose_spec.2 atom

/-- The original physical label is the literal nominal line value. -/
def lineLabels (word : List (AlexanderBackwardPair N)) : NormalizedLineLabeling (incidence word) :=
  Identity.equivFin

/-- The raw empty link carrier has its unique empty endpoint function. -/
def initialLinks (word : List (AlexanderBackwardPair N)) : InitialLinkData (incidence word) where
  linkEnds link := Fin.elim0 link.val

variable (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0)

/-- Actual event times determine the existing positive observation layers.
Every original physical line persists through the full observation. -/
def observationLayers : LayerData (incidence word) where
  bounds := alexanderObservationBounds ell positive
  atomLayer atom := alexanderObservationLayer ell positive tau (eventTime actual atom)
  startLayer _ := (alexanderObservationBounds ell positive).bottom
  finishLayer _ := .rootSentinel

/-- Both source layer compatibility fields follow from the actual clock. -/
theorem observationLayersWellFormed : (observationLayers actual ell positive tau).WellFormed := by
  constructor
  · intro parent child step
    exact alexanderObservationLayerIndex_mono ell tau (eventTime_parent_order actual step).le
  · intro atom line _incident
    exact ⟨alexanderObservationLayerIndex_positive ell positive tau (eventTime actual atom), trivial⟩

/-- The actual word's layered source molecule, retaining ALL original
literal carriers and making the empty initial-link choice explicit. -/
abbrev observationMolecule : MoleculeData where
  incidence := incidence word
  layers := observationLayers actual ell positive tau
  links := initialLinks word

/-- Every existing molecule well-formedness field is CONSTRUCTED from the
actual word, with no ambient molecule, path, parse or acyclicity premise. -/
theorem observationMoleculeWellFormed : (observationMolecule actual ell positive tau).WellFormed where
  linePathWellFormed := linePathWellFormed word
  atomsHaveTwoTopPorts := atomsHaveTwoTopPorts word
  atomsHaveTwoBottomPorts := atomsHaveTwoBottomPorts word
  parentAcyclic := parentAcyclic word
  layerWellFormed := observationLayersWellFormed actual ell positive tau
  initialLinkWellFormed :=
    { linkEnds_injective := fun link _ _ => Fin.elim0 link.val
      ellLo_eq_one := fun link => Fin.elim0 link.val
      endpoints_start_at_one := fun link => Fin.elim0 link.val }

/-- Every atom of the constructed source is a collision atom. -/
theorem observationMolecule_isCMolecule : (observationMolecule actual ell positive tau).IsCMolecule :=
  isCMolecule word

/-- Every original prescribed band is retained literally by this completion. -/
theorem observationMolecule_terminal_band {T : ℝ≥0}
    (band : InPrescribedLayerBand ell tau T) :
    InPrescribedTerminalBand (observationMolecule actual ell positive tau) tau T := band

/-- The assigned physical layers satisfy the ORIGINAL prescribed windows,
including time zero and inclusive grid boundaries. The final window uses
the specified terminal, not a changed duration or a one-layer substitute. -/
theorem observationMolecule_layer_time {T : ℝ≥0} (duration : 0 < tau)
    (within : ∀ atom : (incidence word).Atom, eventTime actual atom ≤ T)
    (atom : (incidence word).Atom) :
    eventTime actual atom ∈ prescribedLayerTimeWindow (observationMolecule actual ell positive tau)
      tau T ((observationLayers actual ell positive tau).atomLayer atom) := by
  change eventTime actual atom ∈ (if alexanderObservationLayerIndex ell tau (eventTime actual atom) < ell then
    Icc (((alexanderObservationLayerIndex ell tau (eventTime actual atom) - 1 : ℕ) : ℝ≥0) * tau)
      ((alexanderObservationLayerIndex ell tau (eventTime actual atom) : ℝ≥0) * tau)
    else Icc (((ell - 1 : ℕ) : ℝ≥0) * tau) T)
  split_ifs with earlier
  · exact ⟨alexanderObservationLayerIndex_lower ell duration (eventTime actual atom),
      alexanderObservationLayerIndex_upper_of_lt ell duration (eventTime actual atom) earlier⟩
  · refine ⟨?_, within atom⟩
    have final : alexanderObservationLayerIndex ell tau (eventTime actual atom) = ell :=
      le_antisymm (alexanderObservationLayerIndex_le ell tau (eventTime actual atom)) (le_of_not_gt earlier)
    simpa only [final] using alexanderObservationLayerIndex_lower ell duration (eventTime actual atom)

end Boltzmann.HardSphere.AlexanderWordIncidence
