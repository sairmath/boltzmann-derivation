module

public import Boltzmann.HardSphere.Section5ActualAECanonicalPresentation
public import Boltzmann.HardSphere.Section5ActualAEInteractionPresentation
public import Boltzmann.HardSphere.Section5ActualAEInteractionSwap
public import Boltzmann.HardSphere.Section5TopologicalPaperTimeChoice

/-!
# Timed actual joined-pair interactions on physical created presentations

The published canonical docking retains aligned and swapped orientations.
Actual interaction and contact transport preserve the SAME query time and
both complete edge pieces. The original raw truncation clause stays inside
the interaction event. This is stronger than transporting existence of an
unspecified contact and is the input needed for literal O-time ordering.
One canonical docking proof serves both body and stronger timed events.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

namespace Topological

/-- Actual interaction and contact transport together through physical component isomorphisms. -/
theorem exists_interaction_contact_iso
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
    {source target : Definition53DisjointMoleculePair N ell}
    (firstIso : MoleculeDataIso source.first.data target.first.data)
    (firstLabels : ∀ line, target.first.particleLabel (firstIso.incidenceIso.lineEquiv line) =
      source.first.particleLabel line)
    (secondIso : MoleculeDataIso source.second.data target.second.data)
    (secondLabels : ∀ line, target.second.particleLabel (secondIso.incidenceIso.lineEquiv line) =
      source.second.particleLabel line)
    (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge)
    (time : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau source initial,
      EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau target initial,
      EdgeInteraction context (firstIso.incidenceIso.edgeEquiv firstEdge) (secondIso.incidenceIso.edgeEquiv secondEdge) ∧
        EdgePrecollisionAt context (firstIso.incidenceIso.edgeEquiv firstEdge)
          (secondIso.incidenceIso.edgeEquiv secondEdge) time) := by
  have events := exists_edgeInteraction_iso_iff (hd := hd) (positive := positive)
    (Lambda := Lambda) (Gamma := Gamma) (tau := tau) (initial := initial)
    firstIso firstLabels secondIso secondLabels firstEdge secondEdge
  constructor
  · rintro ⟨context, interaction, contact⟩
    obtain ⟨mapped, interaction'⟩ := events.mp ⟨context, interaction⟩
    exact ⟨mapped, interaction', (edgePrecollisionAt_iso_iff firstIso firstLabels secondIso secondLabels
      context mapped firstEdge secondEdge time).mp contact⟩
  · rintro ⟨context, interaction, contact⟩
    obtain ⟨mapped, interaction'⟩ := events.mpr ⟨context, interaction⟩
    exact ⟨mapped, interaction', (edgePrecollisionAt_iso_iff firstIso firstLabels secondIso secondLabels
      mapped context firstEdge secondEdge time).mpr contact⟩

private theorem contact_swap
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
    {molecules : Definition53DisjointMoleculePair N ell}
    (source : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (target : EdgeContext hd positive Lambda Gamma tau (definition53SwapDisjointMoleculePair molecules) initial)
    (firstEdge : molecules.first.data.incidence.Edge) (secondEdge : molecules.second.data.incidence.Edge)
    (time : ℝ≥0) :
    EdgePrecollisionAt source firstEdge secondEdge time ↔ EdgePrecollisionAt target secondEdge firstEdge time := by
  let swapped : EdgeContext hd positive Lambda Gamma tau (definition53SwapDisjointMoleculePair molecules) initial :=
    ⟨source.secondReduction, source.firstReduction⟩
  have physical := (composedUnionTrajectory_swap hd positive Lambda Gamma molecules initial
    ).particlePairPrecollisionalAt_iff epsilon time (molecules.edgeParticlePair firstEdge secondEdge)
  rw [definition53SwapUnionIndexEquiv_edgeParticlePair] at physical
  have same : EdgePrecollisionAt source firstEdge secondEdge time ↔
      EdgePrecollisionAt swapped secondEdge firstEdge time := by
    constructor
    · rintro ⟨window, left, right, pre⟩
      exact ⟨window, right, left, physical.mp pre⟩
    · rintro ⟨window, left, right, pre⟩
      exact ⟨window, right, left, physical.mpr pre⟩
  exact same.trans (edgePrecollisionAt_context_iff swapped target secondEdge firstEdge time)

/-- Actual interaction and contact are preserved by exchanging the two slots, at the same time. -/
theorem exists_interaction_contact_swap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge) (secondEdge : molecules.second.data.incidence.Edge)
    (time : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
      EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau (definition53SwapDisjointMoleculePair molecules) initial,
      EdgeInteraction context secondEdge firstEdge ∧ EdgePrecollisionAt context secondEdge firstEdge time) := by
  have events := exists_edgeInteraction_swap hd positive Lambda Gamma molecules initial tau firstEdge secondEdge
  constructor
  · rintro ⟨context, interaction, contact⟩
    obtain ⟨mapped, interaction'⟩ := events.mp ⟨context, interaction⟩
    exact ⟨mapped, interaction', (contact_swap context mapped firstEdge secondEdge time).mp contact⟩
  · rintro ⟨context, interaction, contact⟩
    obtain ⟨mapped, interaction'⟩ := events.mpr ⟨context, interaction⟩
    exact ⟨mapped, interaction', (contact_swap mapped context firstEdge secondEdge time).mpr contact⟩

end Topological

private theorem exists_interaction_contact_iso
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
    {source target : Definition53DisjointMoleculePair N ell}
    (firstIso : MoleculeDataIso source.first.data target.first.data)
    (firstLabels : ∀ line, target.first.particleLabel (firstIso.incidenceIso.lineEquiv line) =
      source.first.particleLabel line)
    (secondIso : MoleculeDataIso source.second.data target.second.data)
    (secondLabels : ∀ line, target.second.particleLabel (secondIso.incidenceIso.lineEquiv line) =
      source.second.particleLabel line)
    (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge)
    (time : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau source initial,
      EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau target initial,
      EdgeInteraction context (firstIso.incidenceIso.edgeEquiv firstEdge) (secondIso.incidenceIso.edgeEquiv secondEdge) ∧
        EdgePrecollisionAt context (firstIso.incidenceIso.edgeEquiv firstEdge)
          (secondIso.incidenceIso.edgeEquiv secondEdge) time) := by
  have events := exists_edgeInteraction_iso_iff (hd := hd) (positive := positive)
    (Lambda := Lambda) (Gamma := Gamma) (tau := tau) (initial := initial)
    firstIso firstLabels secondIso secondLabels firstEdge secondEdge
  constructor
  · rintro ⟨context, interaction, contact⟩
    obtain ⟨mapped, interaction'⟩ := events.mp ⟨context, interaction⟩
    exact ⟨mapped, interaction', (edgePrecollisionAt_iso_iff firstIso firstLabels secondIso secondLabels
      context mapped firstEdge secondEdge time).mp contact⟩
  · rintro ⟨context, interaction, contact⟩
    obtain ⟨mapped, interaction'⟩ := events.mpr ⟨context, interaction⟩
    exact ⟨mapped, interaction', (edgePrecollisionAt_iso_iff firstIso firstLabels secondIso secondLabels
      mapped context firstEdge secondEdge time).mpr contact⟩

private theorem contact_swap
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
    {molecules : Definition53DisjointMoleculePair N ell}
    (source : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (target : EdgeContext hd positive Lambda Gamma tau (definition53SwapDisjointMoleculePair molecules) initial)
    (firstEdge : molecules.first.data.incidence.Edge) (secondEdge : molecules.second.data.incidence.Edge)
    (time : ℝ≥0) :
    EdgePrecollisionAt source firstEdge secondEdge time ↔ EdgePrecollisionAt target secondEdge firstEdge time := by
  exact Topological.contact_swap
    ⟨source.firstReduction.toTopological, source.secondReduction.toTopological⟩
    ⟨target.firstReduction.toTopological, target.secondReduction.toTopological⟩ firstEdge secondEdge time

private theorem exists_interaction_contact_swap
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge) (secondEdge : molecules.second.data.incidence.Edge)
    (time : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
      EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau (definition53SwapDisjointMoleculePair molecules) initial,
      EdgeInteraction context secondEdge firstEdge ∧ EdgePrecollisionAt context secondEdge firstEdge time) := by
  have events := exists_edgeInteraction_swap hd positive Lambda Gamma molecules initial tau firstEdge secondEdge
  constructor
  · rintro ⟨context, interaction, contact⟩
    obtain ⟨mapped, interaction'⟩ := events.mp ⟨context, interaction⟩
    exact ⟨mapped, interaction', (contact_swap context mapped firstEdge secondEdge time).mp contact⟩
  · rintro ⟨context, interaction, contact⟩
    obtain ⟨mapped, interaction'⟩ := events.mpr ⟨context, interaction⟩
    exact ⟨mapped, interaction', (contact_swap mapped context firstEdge secondEdge time).mpr contact⟩

/-- The existing oriented docking argument works for any two exact
boundaries whose induced ambient action is the identity. Its timed-event
transport and both unordered orientations are shared by all consumers. -/
theorem timedEvent_orientedDocking_iff
    {N ell : ℕ} {firstM secondM : Definition57OneLayerMolecule ell}
    (firstBoundary : Definition57ExactEquation510CarrierBoundary N ell firstM)
    (secondBoundary : Definition57ExactEquation510CarrierBoundary N ell secondM)
    (timed : (molecules : Definition53DisjointMoleculePair N ell) →
      molecules.first.data.incidence.Edge → molecules.second.data.incidence.Edge → ℝ≥0 → Prop)
    (transport : ∀ {source target : Definition53DisjointMoleculePair N ell}
      (firstIso : MoleculeDataIso source.first.data target.first.data)
      (_firstLabels : ∀ line, target.first.particleLabel (firstIso.incidenceIso.lineEquiv line) =
        source.first.particleLabel line)
      (secondIso : MoleculeDataIso source.second.data target.second.data)
      (_secondLabels : ∀ line, target.second.particleLabel (secondIso.incidenceIso.lineEquiv line) =
        source.second.particleLabel line)
      (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge) (time : ℝ≥0),
      timed source firstEdge secondEdge time ↔ timed target
        (firstIso.incidenceIso.edgeEquiv firstEdge) (secondIso.incidenceIso.edgeEquiv secondEdge) time)
    (swap : ∀ (molecules : Definition53DisjointMoleculePair N ell)
      (firstEdge : molecules.first.data.incidence.Edge) (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
      timed molecules firstEdge secondEdge time ↔
        timed (definition53SwapDisjointMoleculePair molecules) secondEdge firstEdge time)
    (relabeling : Definition57OrderPreservingNonrootRelabeling firstM.molecule secondM.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair firstM)
    (docking : Definition57ExactEquation510OrientedJoinedPairDockingAt firstBoundary secondBoundary relabeling pair)
    (ambientIdentity : definition57ExactEquation510InducedAmbientPermutation relabeling
      firstBoundary.ambient secondBoundary.ambient = Equiv.refl (Definition46ParticleLabel N))
    (time : ℝ≥0) :
    let mapped := definition57ExactJoinedClusterEdgePairEquiv (source := firstM) (target := secondM)
      relabeling.dataIso.incidenceIso pair
    timed (joinedPairMolecules firstM firstBoundary pair)
      (firstBoundary.joinedPair pair).firstEdge (firstBoundary.joinedPair pair).secondEdge time ↔
    timed (joinedPairMolecules secondM secondBoundary mapped)
      (secondBoundary.joinedPair mapped).firstEdge (secondBoundary.joinedPair mapped).secondEdge time := by
  dsimp only
  let mapped := definition57ExactJoinedClusterEdgePairEquiv (source := firstM) (target := secondM)
    relabeling.dataIso.incidenceIso pair
  let sourcePair := joinedPairMolecules firstM firstBoundary pair
  let targetPair := joinedPairMolecules secondM secondBoundary mapped
  cases docking with
  | aligned docking =>
    have firstLabels := docking.first_label_eq
    have secondLabels := docking.second_label_eq
    rw [ambientIdentity] at firstLabels secondLabels
    have comparison := transport
      (source := sourcePair) (target := targetPair) docking.firstIso firstLabels docking.secondIso secondLabels
      (firstBoundary.joinedPair pair).firstEdge (firstBoundary.joinedPair pair).secondEdge time
    apply comparison.trans
    exact iff_of_eq (congrArg₂ (fun left right => timed targetPair left right time)
      docking.firstEdge_eq.symm docking.secondEdge_eq.symm)
  | swapped docking =>
    have firstLabels := docking.sourceFirst_label_eq
    have secondLabels := docking.sourceSecond_label_eq
    rw [ambientIdentity] at firstLabels secondLabels
    have comparison := transport
      (source := sourcePair) (target := definition53SwapDisjointMoleculePair targetPair)
      docking.sourceFirstIso firstLabels docking.sourceSecondIso secondLabels
      (firstBoundary.joinedPair pair).firstEdge (firstBoundary.joinedPair pair).secondEdge time
    apply comparison.trans
    apply Iff.trans _ (swap targetPair
      (secondBoundary.joinedPair mapped).firstEdge (secondBoundary.joinedPair mapped).secondEdge time).symm
    exact iff_of_eq (congrArg₂ (fun left right => timed (definition53SwapDisjointMoleculePair targetPair) left right time)
      docking.sourceFirstEdge_eq.symm docking.sourceSecondEdge_eq.symm)

/-- Shared canonical docking, independent of the chosen genuine event family. -/
private theorem physicalCreatedTimedEvent_presentation_iff
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N}
    (timed : (molecules : Definition53DisjointMoleculePair N ell) →
      molecules.first.data.incidence.Edge → molecules.second.data.incidence.Edge → ℝ≥0 → Prop)
    (transport : ∀ {source target : Definition53DisjointMoleculePair N ell}
      (firstIso : MoleculeDataIso source.first.data target.first.data)
      (_firstLabels : ∀ line, target.first.particleLabel (firstIso.incidenceIso.lineEquiv line) =
        source.first.particleLabel line)
      (secondIso : MoleculeDataIso source.second.data target.second.data)
      (_secondLabels : ∀ line, target.second.particleLabel (secondIso.incidenceIso.lineEquiv line) =
        source.second.particleLabel line)
      (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge) (time : ℝ≥0),
      timed source firstEdge secondEdge time ↔ timed target
        (firstIso.incidenceIso.edgeEquiv firstEdge) (secondIso.incidenceIso.edgeEquiv secondEdge) time)
    (swap : ∀ (molecules : Definition53DisjointMoleculePair N ell)
      (firstEdge : molecules.first.data.incidence.Edge) (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
      timed molecules firstEdge secondEdge time ↔
        timed (definition53SwapDisjointMoleculePair molecules) secondEdge firstEdge time)
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (pair : Definition57ExactJoinedClusterEdgePair (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first))
    (time : ℝ≥0) :
    let firstM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule first
    let secondM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule second
    let firstBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
    let secondBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
    let mapped := definition57ExactJoinedClusterEdgePairEquiv (source := firstM) (target := secondM) iso.dataIso.incidenceIso pair
    timed (joinedPairMolecules firstM firstBoundary pair)
      (firstBoundary.joinedPair pair).firstEdge (firstBoundary.joinedPair pair).secondEdge time ↔
    timed (joinedPairMolecules secondM secondBoundary mapped)
      (secondBoundary.joinedPair mapped).firstEdge (secondBoundary.joinedPair mapped).secondEdge time := by
  exact timedEvent_orientedDocking_iff
    (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
    (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
    timed transport swap
    (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso)
    pair (physicalCreatedOrientedJoinedPairDocking iso pair)
    (physicalCreatedInducedPermutation_eq_refl iso) time


/-- Every original joined-pair interaction with a specified genuine contact
time is physically presentation independent, including both canonical
orientations. The same time, closed window and full edge pieces are retained. -/
theorem physicalCreatedJoinedPairTimedEvent_presentation_iff
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (pair : Definition57ExactJoinedClusterEdgePair (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first))
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0) :
    let firstM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule first
    let secondM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule second
    let firstBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
    let secondBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
    let mapped := definition57ExactJoinedClusterEdgePairEquiv (source := firstM) (target := secondM) iso.dataIso.incidenceIso pair
    (∃ context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules firstM firstBoundary pair) initial,
      EdgeInteraction context (firstBoundary.joinedPair pair).firstEdge (firstBoundary.joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context (firstBoundary.joinedPair pair).firstEdge
          (firstBoundary.joinedPair pair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules secondM secondBoundary mapped) initial,
      EdgeInteraction context (secondBoundary.joinedPair mapped).firstEdge (secondBoundary.joinedPair mapped).secondEdge ∧
        EdgePrecollisionAt context (secondBoundary.joinedPair mapped).firstEdge
          (secondBoundary.joinedPair mapped).secondEdge time) := by
  exact physicalCreatedTimedEvent_presentation_iff
    (fun molecules firstEdge secondEdge time =>
      ∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
        EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time)
    (fun firstIso firstLabels secondIso secondLabels firstEdge secondEdge time =>
      exists_interaction_contact_iso firstIso firstLabels secondIso secondLabels firstEdge secondEdge time)
    (fun molecules firstEdge secondEdge time =>
      exists_interaction_contact_swap hd positive Lambda Gamma tau initial molecules firstEdge secondEdge time)
    iso pair time

namespace Topological

/-- The body timed event uses the same canonical docking proof and original clocks. -/
theorem physicalCreatedJoinedPairTimedEvent_presentation_iff
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (pair : Definition57ExactJoinedClusterEdgePair (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first))
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0) :
    let firstM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule first
    let secondM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule second
    let firstBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
    let secondBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
    let mapped := definition57ExactJoinedClusterEdgePairEquiv (source := firstM) (target := secondM) iso.dataIso.incidenceIso pair
    (∃ context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules firstM firstBoundary pair) initial,
      EdgeInteraction context (firstBoundary.joinedPair pair).firstEdge (firstBoundary.joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context (firstBoundary.joinedPair pair).firstEdge
          (firstBoundary.joinedPair pair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules secondM secondBoundary mapped) initial,
      EdgeInteraction context (secondBoundary.joinedPair mapped).firstEdge (secondBoundary.joinedPair mapped).secondEdge ∧
        EdgePrecollisionAt context (secondBoundary.joinedPair mapped).firstEdge
          (secondBoundary.joinedPair mapped).secondEdge time) := by
  exact physicalCreatedTimedEvent_presentation_iff
    (fun molecules firstEdge secondEdge time =>
      ∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
        EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time)
    (fun firstIso firstLabels secondIso secondLabels firstEdge secondEdge time =>
      exists_interaction_contact_iso firstIso firstLabels secondIso secondLabels firstEdge secondEdge time)
    (fun molecules firstEdge secondEdge time =>
      exists_interaction_contact_swap hd positive Lambda Gamma tau initial molecules firstEdge secondEdge time)
    iso pair time

end Topological

end
end Boltzmann.HardSphere.Section5ActualAE
