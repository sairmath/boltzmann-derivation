module

public import Boltzmann.HardSphere.AlexanderObservationLayers
public import Boltzmann.HardSphere.AlexanderPrescribedClosedPhysicalPrefix
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixRealization

/-!
# An actual event-layer completion of the literal prescribed prefix

The raw prefix, all particle identities, retained atom/edge/port maps and
unordered initial links are unchanged. Only the previously explicit
ambient-layer completion is replaced by an explicit OBSERVATION completion:
actual physical event times determine layers in `[1,ell]`, and every full
particle trajectory has lifespan from layer one through the root sentinel.
All layer, lifespan and initial-link laws are proved. The existing complete
Definition 8.1 atom-core realization is constructed for this same molecule.

This is one completion, not a claim that the ambient molecule's layer data
are preserved or that Definition 3.8 determines unique initial links. The
printed governing-rule comparison and the zero-layer first-band problem
remain separate. The physical reduction is assembled in the next module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere Set

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {γ : RawTrajectory d data.incidence.lineCount} {S : ℝ≥0}
  {word : List (AlexanderBackwardPair data.incidence.lineCount)} {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε γ S word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)
  (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0)

local notation "M" => incidence data completed
local notation "clock" => eventTime actual parsed source.parentAcyclic

/-- Actual event times determine the layer data of full particle lines.
This explicit observation completion does not preserve ambient lifespans. -/
def observationLayers : LayerData M where
  bounds := alexanderObservationBounds ell positive
  atomLayer atom := alexanderObservationLayer ell positive tau (clock atom)
  startLayer _ := (alexanderObservationBounds ell positive).bottom
  finishLayer _ := .rootSentinel

/-- Actual parent-time order proves layer monotonicity, and all particles
exist throughout the displayed observation. No layer certificate is assumed. -/
theorem observationLayersWellFormed : (observationLayers actual parsed source ell positive tau).WellFormed := by
  constructor
  · intro parent child step
    exact alexanderObservationLayerIndex_mono ell tau
      (eventTime_parent_order actual parsed source.parentAcyclic step).le
  · intro atom line _incident
    exact ⟨alexanderObservationLayerIndex_positive ell positive tau (clock atom), trivial⟩

/-- The SAME raw incidence and SAME unordered source links, completed with
the actually assigned observation layers and full-particle lifespans. -/
def observationMolecule : MoleculeData where
  incidence := M
  layers := observationLayers actual parsed source ell positive tau
  links := initialLinks parsed source.linePathWellFormed source.parentAcyclic

/-- Every original molecule well-formedness field holds for the actual
observation completion, including the unchanged initial-link endpoint map. -/
theorem observationMoleculeWellFormed :
    (observationMolecule actual parsed source ell positive tau).WellFormed where
  linePathWellFormed := linePathWellFormed parsed source.linePathWellFormed source.parentAcyclic
  atomsHaveTwoTopPorts := atomsHaveTwoTopPorts source.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := atomsHaveTwoBottomPorts source.atomsHaveTwoBottomPorts
  parentAcyclic := parentAcyclic source.parentAcyclic
  layerWellFormed := observationLayersWellFormed actual parsed source ell positive tau
  initialLinkWellFormed :=
    { linkEnds_injective := initialLinks_linkEnds_injective parsed source.linePathWellFormed
        source.parentAcyclic source.initialLinkWellFormed.linkEnds_injective
      ellLo_eq_one := fun _ => rfl
      endpoints_start_at_one := fun _ _ _ => rfl }

/-- Relayering cannot introduce any O-atom: the actual parse contains
exactly its already proved C-atoms on the unchanged identity carrier. -/
theorem observationMolecule_isCMolecule :
    (observationMolecule actual parsed source ell positive tau).IsCMolecule :=
  ambientLayerMolecule_isCMolecule parsed source.linePathWellFormed source.parentAcyclic

/-- The original unordered pair of particles at each initial link is
unchanged by the observation-layer completion, including diagonal links. -/
theorem observationMolecule_initialLinkLines (link : data.incidence.Link) :
    (observationMolecule actual parsed source ell positive tau).links.linkLines
        (observationMoleculeWellFormed actual parsed source ell positive tau).linePathWellFormed.lineEnds link =
      data.links.linkLines source.linePathWellFormed.lineEnds link :=
  initialLinks_linkLines parsed source.linePathWellFormed source.parentAcyclic link

/-- The EXISTING complete atom-submolecule realization, on this observation
completion and the SAME literal retained carriers; no new realization premise. -/
def observationRealization :
    AtomSubmoleculeRealization data (observationMolecule actual parsed source ell positive tau) completed where
  ambientWellFormed := source
  targetWellFormed := observationMoleculeWellFormed actual parsed source ell positive tau
  atomEquiv := atomNaming data completed
  edgeEquiv := incidentEdgeEquiv data completed
  portEquiv := portNaming data completed
  lineSource line := line.1
  atomKind_map := atomKind_naming
  edgeForm_map := edgeForm_retained
  portEdge_map := portEdge_naming
  portAtom_map := portAtom_naming
  portSide_map := portSide_naming
  lineOfEdge_map := lineOfEdge_retained
  serialAt_map_iff := serialAt_retained_iff

/-- Every actual event in the closed observation belongs to its assigned
window, including time zero and either endpoint of the final extended layer. -/
theorem observationMolecule_layer_time {T : ℝ≥0} (duration : 0 < tau)
    (within : ∀ atom : (M).Atom, clock atom ≤ T) (atom : (M).Atom) :
    clock atom ∈ prescribedLayerTimeWindow (observationMolecule actual parsed source ell positive tau)
      tau T ((observationLayers actual parsed source ell positive tau).atomLayer atom) := by
  change clock atom ∈ (if alexanderObservationLayerIndex ell tau (clock atom) < ell then
    Icc (((alexanderObservationLayerIndex ell tau (clock atom) - 1 : ℕ) : ℝ≥0) * tau)
      ((alexanderObservationLayerIndex ell tau (clock atom) : ℝ≥0) * tau)
    else Icc (((ell - 1 : ℕ) : ℝ≥0) * tau) T)
  split_ifs with earlier
  · exact ⟨alexanderObservationLayerIndex_lower ell duration (clock atom),
      alexanderObservationLayerIndex_upper_of_lt ell duration (clock atom) earlier⟩
  · refine ⟨?_, within atom⟩
    have final : alexanderObservationLayerIndex ell tau (clock atom) = ell :=
      le_antisymm (alexanderObservationLayerIndex_le ell tau (clock atom)) (le_of_not_gt earlier)
    simpa only [final] using alexanderObservationLayerIndex_lower ell duration (clock atom)

end Boltzmann.Molecule.AlexanderPrescribedPrefix
