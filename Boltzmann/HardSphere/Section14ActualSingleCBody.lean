module

public import Boltzmann.HardSphere.Section14ActualSingleCContact
public import Boltzmann.HardSphere.Section5TopologicalComponentHistory
public import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance
public import Boltzmann.Molecule.Definition73AssembledFreeTail
public import Boltzmann.Molecule.Definition73AssembledRegularCollisionTimes
public import Boltzmann.Molecule.LineTraversalBoundaryEnds

/-!
# The original sole-C state and its actual topological BODY

The original four ports write the literal C serial output at the strict
incoming contact. The simultaneous associated-clock shear preserves all
original edges, end statuses, layers and physical particle labels. Complete
regular data construct the original associated reduction; its closed history
is then transported to the actual truncated subset trajectory.

The event below is Definition 5.3's main topological condition. No ungated
Footnote 7 clause, operator identity or prescribed reduction is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleCBody

open Classical MeasureTheory Set Boltzmann.Molecule
open Section5ActualAE
open scoped NNReal Topology

noncomputable section

private theorem only_atom {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom other : M.data.incidence.Atom) :
    other = atom := by
  have card : Fintype.card M.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp card
  exact (unique other).trans (unique atom).symm

private theorem no_parent {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.Atom)
    (parent child : M.data.incidence.Atom) : ¬ M.data.incidence.Parent parent child := by
  intro related
  exact M.wellFormed.parentAcyclic.parent_ne related
    ((only_atom M one atom parent).trans (only_atom M one atom child).symm)

private theorem no_bond {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.Atom)
    (edge : M.data.incidence.Edge) : M.data.incidence.edgeForm edge ≠ .bond := by
  intro form
  let bond : M.data.incidence.BondEdge := ⟨edge, form⟩
  exact no_parent M one atom _ _
    ⟨edge, M.wellFormed.linePathWellFormed.bondOrientation.parentVia_endpoints bond⟩

private theorem port_bottom_end {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.Atom)
    (port : M.data.incidence.Port) (member : port ∈ M.data.incidence.bottomPortsAt atom) :
    M.data.incidence.IsBottomEnd (M.data.incidence.portEdge port) := by
  have notEmpty := M.data.incidence.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
    M.wellFormed.linePathWellFormed.emptyEndArity
    (M.data.incidence.edgeAtAtomOnBottom_portEdge member)
  rw [M.data.incidence.isBottomEnd_iff]
  refine ⟨?_, Or.inr ⟨port, (M.data.incidence.mem_portsOfEdge _ _).mpr rfl,
    ((M.data.incidence.mem_bottomPortsAt atom port).mp member).2⟩⟩
  cases form : M.data.incidence.edgeForm (M.data.incidence.portEdge port) with
  | bond => exact (no_bond M one atom _ form).elim
  | emptyEnd => exact (notEmpty form).elim
  | nonemptyEnd status => cases status <;> simp [form]

private theorem port_top_end {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.Atom)
    (port : M.data.incidence.Port) (member : port ∈ M.data.incidence.topPortsAt atom) :
    M.data.incidence.IsTopEnd (M.data.incidence.portEdge port) := by
  have incidence : M.data.incidence.EdgeAtAtomOnSide atom .top
      (M.data.incidence.portEdge port) :=
    (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨port, ((M.data.incidence.mem_topPortsAt atom port).mp member).1,
        ((M.data.incidence.mem_topPortsAt atom port).mp member).2, rfl⟩
  have notEmpty := M.data.incidence.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
    M.wellFormed.linePathWellFormed.emptyEndArity incidence
  rw [M.data.incidence.isTopEnd_iff]
  refine ⟨?_, Or.inr ⟨port, (M.data.incidence.mem_portsOfEdge _ _).mpr rfl,
    ((M.data.incidence.mem_topPortsAt atom port).mp member).2⟩⟩
  cases form : M.data.incidence.edgeForm (M.data.incidence.portEdge port) with
  | bond => exact (no_bond M one atom _ form).elim
  | emptyEnd => exact (notEmpty form).elim
  | nonemptyEnd status => cases status <;> simp [form]

private def sole_presentations {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.Atom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom) :
    M.data.incidence.Definition73AtomBranchPresentationFamily := by
  intro other
  have same := only_atom M one atom other
  subst other
  exact branches

private theorem sole_presentations_self {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (one : M.data.incidence.atomCount = 1)
    (atom : M.data.incidence.Atom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom) :
    sole_presentations M one atom branches atom = branches := rfl

/-- The literal physical pair on the two original incoming branches. -/
def actualSingleCIncomingPair {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (initial : Definition51FullConfiguration d N) : PhasePoint d × PhasePoint d :=
  (initial (M.particleLabel (M.data.incidence.lineOfEdge
      (M.data.incidence.portEdge branches.bottomFirst))),
    initial (M.particleLabel (M.data.incidence.lineOfEdge
      (M.data.incidence.portEdge branches.bottomSecond))))

/-- The original complete local state: only the actual outgoing ports and
sole atom time are written. Original fixed/free end flags are unchanged. -/
def actualSingleCLocalState {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (initial : Definition51FullConfiguration d N) (event : ℝ≥0) :
    Definition73AllEdgeRealAssociatedVariables d M.data.incidence :=
  branches.updateAllEdgePhaseTimeState
    (fun edge => initial (M.particleLabel (M.data.incidence.lineOfEdge edge)), fun _ => (event : ℝ))
    (definition73SerialOutput .C epsilon ((event : ℝ), actualSingleCIncomingPair M atom branches initial),
      (event : ℝ))

/-- The same state on the original absolute associated clock. -/
def actualSingleCAbsoluteState {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Definition51FullConfiguration d N) (event : ℝ≥0) :
    Definition73AllEdgeRealAssociatedVariables d M.data.incidence :=
  definition73AllEdgeClockOriginMeasurableEquiv
    (((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    (actualSingleCLocalState M atom branches epsilon initial event)

private theorem local_time {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (initial : Definition51FullConfiguration d N) (event : ℝ≥0)
    (other : M.data.incidence.Atom) :
    (actualSingleCLocalState M atom branches epsilon initial event).2 other = (event : ℝ) := by
  rw [only_atom M one atom.1 other]
  exact branches.updateAllEdgePhaseTimeState_time_self _ _

private theorem local_regular {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (initial : Definition51FullConfiguration d N) (event : ℝ≥0)
    (incoming : (event : ℝ) ∈ definition73IncomingTimes
      ((actualSingleCIncomingPair M atom branches initial).1.1 -
        (actualSingleCIncomingPair M atom branches initial).2.1)
      ((actualSingleCIncomingPair M atom branches initial).1.2 -
        (actualSingleCIncomingPair M atom branches initial).2.2))
    (radius : ‖(actualSingleCIncomingPair M atom branches initial).1.1 -
      (actualSingleCIncomingPair M atom branches initial).2.1 + (event : ℝ) •
        ((actualSingleCIncomingPair M atom branches initial).1.2 -
          (actualSingleCIncomingPair M atom branches initial).2.2)‖ = epsilon) :
    ∀ other, actualSingleCLocalState M atom branches epsilon initial event ∈
      (M.wellFormed.definition73AtomBranchPresentationFamily other).definition73RegularContactStateSet epsilon := by
  let seed : Definition73AllEdgeRealAssociatedVariables d M.data.incidence :=
    (fun edge => initial (M.particleLabel (M.data.incidence.lineOfEdge edge)), fun _ => (event : ℝ))
  let output := (definition73SerialOutput .C epsilon
    ((event : ℝ), actualSingleCIncomingPair M atom branches initial), (event : ℝ))
  have inputRead : branches.incomingPhasePair
      (actualSingleCLocalState M atom branches epsilon initial event).1 =
      actualSingleCIncomingPair M atom branches initial := by
    have read := RawIncidence.definition73IncomingPhasePair_updateState_of_not_parent
      (M := M.data.incidence)
      M.wellFormed.linePathWellFormed (sole_presentations M one atom.1 branches)
      (writer := atom.1) (reader := atom.1) (no_parent M one atom.1 _ _) seed output
    simpa only [sole_presentations_self, seed, output, actualSingleCLocalState,
      actualSingleCIncomingPair, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using read
  have regular : actualSingleCLocalState M atom branches epsilon initial event ∈
      branches.definition73RegularContactStateSet epsilon := by
    change _ ∧ _ ∧ _
    rw [inputRead, local_time M one atom branches epsilon initial event atom.1]
    refine ⟨incoming, radius, ?_⟩
    rw [atom.2]
    exact branches.updateAllEdgePhaseTimeState_outgoingPhasePair
      M.wellFormed.linePathWellFormed seed output
  intro other
  rw [only_atom M one atom.1 other]
  rw [← branches.definition73RegularContactStateSet_eq_of_presentation
    M.wellFormed.linePathWellFormed (M.wellFormed.definition73AtomBranchPresentationFamily atom.1) epsilon]
  exact regular

private theorem absolute_regular {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Definition51FullConfiguration d N) (event : ℝ≥0)
    (incoming : (event : ℝ) ∈ definition73IncomingTimes
      ((actualSingleCIncomingPair M atom branches initial).1.1 -
        (actualSingleCIncomingPair M atom branches initial).2.1)
      ((actualSingleCIncomingPair M atom branches initial).1.2 -
        (actualSingleCIncomingPair M atom branches initial).2.2))
    (radius : ‖(actualSingleCIncomingPair M atom branches initial).1.1 -
      (actualSingleCIncomingPair M atom branches initial).2.1 + (event : ℝ) •
        ((actualSingleCIncomingPair M atom branches initial).1.2 -
          (actualSingleCIncomingPair M atom branches initial).2.2)‖ = epsilon) :
    ∀ other, actualSingleCAbsoluteState M atom branches epsilon tau initial event ∈
      (M.wellFormed.definition73AtomBranchPresentationFamily other).definition73RegularContactStateSet epsilon := by
  intro other
  apply ((M.wellFormed.definition73AtomBranchPresentationFamily other).definition73RegularContactStateSet_clockOrigin_iff
    epsilon _ (actualSingleCLocalState M atom branches epsilon initial event)).mpr
  exact local_regular M one atom branches epsilon initial event incoming radius other

private theorem absolute_domain {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Definition51FullConfiguration d N) (event : ℝ≥0)
    (window : event ∈ Ioo 0 tau.1) :
    (actualSingleCAbsoluteState M atom branches epsilon tau initial event).2 ∈
      definition73RealAssociatedTimeDomain M.data.layers tau := by
  refine ⟨?_, fun parent child related => (no_parent M one atom.1 parent child related).elim⟩
  intro other
  have layer : (M.data.layers.atomLayer other).1 = ell := by
    have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer other).2
    have lower := M.lowestLayer_eq
    have upper := M.highestLayer_eq
    omega
  change (((M.data.layers.atomLayer other).1 : ℝ) - 1) * (tau.1 : ℝ) <
      (actualSingleCLocalState M atom branches epsilon initial event).2 other +
        ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) ∧
    (actualSingleCLocalState M atom branches epsilon initial event).2 other +
      ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) <
        ((M.data.layers.atomLayer other).1 : ℝ) * (tau.1 : ℝ)
  rw [local_time M one atom branches epsilon initial event other, layer, M.lowestLayer_eq]
  have later : (0 : ℝ) < event := by exact_mod_cast window.1
  have earlier : (event : ℝ) < tau.1 := by exact_mod_cast window.2
  constructor <;> nlinarith

/-- The actual inverse-clock assembly uses the same complete local tuple. -/
def actualSingleCAssembledTrajectory {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (initial : Definition51FullConfiguration d N) (event : ℝ≥0) :
    RawTrajectory d M.data.incidence.lineCount :=
  M.wellFormed.linePathWellFormed.definition73AssembledTrajectory Identity.equivFin
    (actualSingleCLocalState M atom branches epsilon initial event).1
    (actualSingleCLocalState M atom branches epsilon initial event).2

/-- Strict incoming contact constructs the original complete topological
witness, with the original four-port incidence and all end statuses. -/
def actualSingleCAssembledWitness {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Definition51FullConfiguration d N) (event : ℝ≥0)
    (window : event ∈ Ioo 0 tau.1)
    (incoming : (event : ℝ) ∈ definition73IncomingTimes
      ((actualSingleCIncomingPair M atom branches initial).1.1 -
        (actualSingleCIncomingPair M atom branches initial).2.1)
      ((actualSingleCIncomingPair M atom branches initial).1.2 -
        (actualSingleCIncomingPair M atom branches initial).2.2))
    (radius : ‖(actualSingleCIncomingPair M atom branches initial).1.1 -
      (actualSingleCIncomingPair M atom branches initial).2.1 + (event : ℝ) •
        ((actualSingleCIncomingPair M atom branches initial).1.2 -
          (actualSingleCIncomingPair M atom branches initial).2.2)‖ = epsilon) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau.1 M
      (actualSingleCAssembledTrajectory M atom branches epsilon initial event) := by
  let state := actualSingleCAbsoluteState M atom branches epsilon tau initial event
  let presentations := M.wellFormed.definition73AtomBranchPresentationFamily
  have lowest : 1 ≤ M.data.layers.bounds.ellLo := M.lowestLayer_eq.symm ▸ M.layer_positive
  have regular := absolute_regular M one atom branches epsilon tau initial event incoming radius
  have domain := absolute_domain M one atom branches epsilon tau initial event window
  have distinct : Function.Injective state.2 := fun first second _ =>
    (only_atom M one atom.1 first).trans (only_atom M one atom.1 second).symm
  let reduction := M.wellFormed.definition73AssembledGeneralAssociatedReduction hd lowest
    Identity.equivFin presentations tau positive state regular domain distinct
  have named := M.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
    hd lowest Identity.equivFin presentations tau positive state regular domain distinct
  have constructed :
      let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
        (((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
      TopologicalMoleculeWitness (epsilon := epsilon) tau.1 M
        (M.wellFormed.linePathWellFormed.definition73AssembledTrajectory
          Identity.equivFin shifted.1 shifted.2) := by
    refine ⟨reduction, ?_⟩
    intro edge
    rw [reduction.segmentPiece_particle_eq_lineParticle]
    change reduction.lineParticleEquiv (M.data.incidence.lineOfEdge edge) = _
    rw [named]
    rfl
  simpa only [state, actualSingleCAbsoluteState, MeasurableEquiv.symm_apply_apply,
    actualSingleCAssembledTrajectory] using constructed

private theorem local_bottom_phase {N ell d : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (one : M.data.incidence.atomCount = 1)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (initial : Definition51FullConfiguration d N) (event : ℝ≥0)
    (port : M.data.incidence.Port) (member : port ∈ M.data.incidence.bottomPortsAt atom.1) :
    (actualSingleCLocalState M atom branches epsilon initial event).1
        (M.data.incidence.portEdge port) =
      initial (M.particleLabel (M.data.incidence.lineOfEdge (M.data.incidence.portEdge port))) := by
  apply branches.updateAllEdgePhaseTimeState_phase_apply_of_not_mem
  intro written
  exact no_bond M one atom.1 _
    (M.wellFormed.linePathWellFormed.definition73EdgeForm_eq_bond_of_bottom_top
      (M.data.incidence.edgeAtAtomOnBottom_portEdge member)
      ((branches.mem_outgoingEdgeSupport_iff _).mp written))

private theorem two_line_cover {M : RawIncidence} (two : M.lineCount = 2)
    (first second : M.Line) (different : first ≠ second) (line : M.Line) :
    line = first ∨ line = second := by
  have boundsFirst := first.val.isLt
  have boundsSecond := second.val.isLt
  have boundsLine := line.val.isLt
  have differentVal : first.val.val ≠ second.val.val := by
    intro same
    exact different (congrArg Identity.mk (Fin.ext same))
  have either : line.val.val = first.val.val ∨ line.val.val = second.val.val := by omega
  exact either.elim (fun same => Or.inl (congrArg Identity.mk (Fin.ext same)))
    (fun same => Or.inr (congrArg Identity.mk (Fin.ext same)))

private theorem assembled_bottom_read {N ell d : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (one : M.data.incidence.atomCount = 1)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (initial : Definition51FullConfiguration d N) (event query : ℝ≥0)
    (before : query ≤ event) (line : M.data.incidence.Line) :
    actualSingleCAssembledTrajectory M atom branches epsilon initial event query
        (Identity.equivFin line) =
      Kinetic.freeTransport (query : ℝ)
        ((actualSingleCLocalState M atom branches epsilon initial event).1
          (M.wellFormed.lineEndWellFormed.bottomEndOf line).1) := by
  let state := actualSingleCLocalState M atom branches epsilon initial event
  rw [actualSingleCAssembledTrajectory,
    M.wellFormed.linePathWellFormed.definition73AssembledTrajectory_line]
  by_cases empty : M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 = .emptyEnd
  · exact M.wellFormed.linePathWellFormed.definition73LinePhasePath_of_empty
      line empty state.1 state.2 (query : ℝ)
  · simp only [RawIncidence.LinePathWellFormed.definition73LinePhasePath, dite_eq_right empty]
    apply RawIncidence.LineTraversal.definition73PhasePath_of_le
    rw [local_time M one atom branches epsilon initial event]
    exact_mod_cast before

/-- The genuine assembled path reads the original two branches, with its
incoming event value and the same ordered C serial output. -/
theorem actualSingleCAssembledTrajectory_line_read {N ell d : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (one : M.data.incidence.atomCount = 1)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (connected : ∀ first second : M.data.incidence.Line,
      M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf first).1 =
        M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf second).1)
    (epsilon : ℝ) (initial : Definition51FullConfiguration d N) (event query : ℝ≥0)
    (line : M.data.incidence.Line) :
    let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomFirst)
    actualSingleCAssembledTrajectory M atom branches epsilon initial event query
        (Identity.equivFin line) =
      if query ≤ event then Kinetic.freeTransport (query : ℝ) (initial (M.particleLabel line))
      else Kinetic.freeTransport (query : ℝ)
        (if line = first then
          (definition73SerialOutput .C epsilon ((event : ℝ), actualSingleCIncomingPair M atom branches initial)).1
        else (definition73SerialOutput .C epsilon ((event : ℝ), actualSingleCIncomingPair M atom branches initial)).2) := by
  dsimp only
  let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomFirst)
  let second := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomSecond)
  let ports : M.data.incidence.BottomPortPair atom.1 :=
    ⟨branches.bottomFirst, branches.bottomSecond, branches.bottomFirst_ne_second,
      branches.bottomPortsAt_eq_pair⟩
  have different : first ≠ second := ports.lineOfPortEdge_ne M.wellFormed.linePathWellFormed
  have two := Section14ActualSingleCContact.actualSingleC_connected_lineCount M one atom connected
  have bottomFirst := congrArg Subtype.val
    (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
      ⟨M.data.incidence.portEdge branches.bottomFirst,
        port_bottom_end M one atom.1 branches.bottomFirst branches.bottomFirst_mem⟩)
  have bottomSecond := congrArg Subtype.val
    (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
      ⟨M.data.incidence.portEdge branches.bottomSecond,
        port_bottom_end M one atom.1 branches.bottomSecond branches.bottomSecond_mem⟩)
  have topFirst := congrArg Subtype.val
    (M.wellFormed.lineEndWellFormed.topEndOf_lineOfEdge
      ⟨M.data.incidence.portEdge branches.topFirst,
        port_top_end M one atom.1 branches.topFirst branches.topFirst_mem⟩)
  have topSecond := congrArg Subtype.val
    (M.wellFormed.lineEndWellFormed.topEndOf_lineOfEdge
      ⟨M.data.incidence.portEdge branches.topSecond,
        port_top_end M one atom.1 branches.topSecond branches.topSecond_mem⟩)
  rw [← branches.first_serial.2.2] at topFirst
  rw [← branches.second_serial.2.2] at topSecond
  by_cases before : query ≤ event
  · rw [ite_eq_left before, assembled_bottom_read M one atom branches epsilon initial event query before line]
    rcases two_line_cover two first second different line with rfl | rfl
    · rw [bottomFirst, local_bottom_phase M one atom branches epsilon initial event
        branches.bottomFirst branches.bottomFirst_mem]
    · rw [bottomSecond, local_bottom_phase M one atom branches epsilon initial event
        branches.bottomSecond branches.bottomSecond_mem]
  · rw [ite_eq_right before]
    have after : ∀ other,
        (actualSingleCLocalState M atom branches epsilon initial event).2 other < (query : ℝ) := by
      intro other
      rw [local_time M one atom branches epsilon initial event other]
      exact_mod_cast (lt_of_not_ge before : event < query)
    rw [actualSingleCAssembledTrajectory,
      M.wellFormed.linePathWellFormed.definition73AssembledTrajectory_top_of_gt_all
        Identity.equivFin _ _ query after line]
    rcases two_line_cover two first second different line with rfl | rfl
    · rw [ite_eq_left rfl, topFirst]
      congr 1
      exact branches.updateOutgoingAllEdgePhase_apply_first M.wellFormed.linePathWellFormed _ _
    · rw [ite_eq_right different.symm, topSecond]
      congr 1
      exact branches.updateOutgoingAllEdgePhase_apply_second _ _

/-- The physical strict contact event on the same original pair. -/
def actualSingleCStrictIncomingEvent {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N) : Prop :=
  ∃ event : ℝ≥0, event ∈ Ioo 0 tau.1 ∧
    (event : ℝ) ∈ definition73IncomingTimes
      ((actualSingleCIncomingPair M atom branches initial).1.1 -
        (actualSingleCIncomingPair M atom branches initial).2.1)
      ((actualSingleCIncomingPair M atom branches initial).1.2 -
        (actualSingleCIncomingPair M atom branches initial).2.2) ∧
    ‖(actualSingleCIncomingPair M atom branches initial).1.1 -
      (actualSingleCIncomingPair M atom branches initial).2.1 + (event : ℝ) •
        ((actualSingleCIncomingPair M atom branches initial).1.2 -
          (actualSingleCIncomingPair M atom branches initial).2.2)‖ = epsilon

private theorem strict_incoming_of_actual_witness {N ell d : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (one : M.data.incidence.atomCount = 1)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N)
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau.1 M
      (moleculePartialTrajectory hd positive Lambda Gamma M initial))
    (domain : witness.reduction.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain M.data.layers tau) :
    actualSingleCStrictIncomingEvent M atom branches epsilon tau initial := by
  let reduction := witness.reduction
  let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomFirst)
  let second := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomSecond)
  have bottomFirst := congrArg Subtype.val
    (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
      ⟨M.data.incidence.portEdge branches.bottomFirst,
        port_bottom_end M one atom.1 branches.bottomFirst branches.bottomFirst_mem⟩)
  have bottomSecond := congrArg Subtype.val
    (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
      ⟨M.data.incidence.portEdge branches.bottomSecond,
        port_bottom_end M one atom.1 branches.bottomSecond branches.bottomSecond_mem⟩)
  have firstRead : reduction.localClockEdgePhase (M.data.incidence.portEdge branches.bottomFirst) =
      initial (M.particleLabel first) := by
    have read := reduction.localClockEdgePhase_bottomEndOf_eq_initial first
    rw [bottomFirst] at read
    change reduction.localClockEdgePhase _ =
      moleculePartialTrajectory hd positive Lambda Gamma M initial 0
        (reduction.lineParticleEquiv first) at read
    rw [witness.lineParticleEquiv_eq] at read
    exact read.trans (moleculePartialTrajectory_zero_line hd positive Lambda Gamma M initial first)
  have secondRead : reduction.localClockEdgePhase (M.data.incidence.portEdge branches.bottomSecond) =
      initial (M.particleLabel second) := by
    have read := reduction.localClockEdgePhase_bottomEndOf_eq_initial second
    rw [bottomSecond] at read
    change reduction.localClockEdgePhase _ =
      moleculePartialTrajectory hd positive Lambda Gamma M initial 0
        (reduction.lineParticleEquiv second) at read
    rw [witness.lineParticleEquiv_eq] at read
    exact read.trans (moleculePartialTrajectory_zero_line hd positive Lambda Gamma M initial second)
  obtain ⟨_normal, _collision, bridge⟩ := reduction.exists_collisionContactBridge_localClock branches atom.2
  have incoming := bridge.time_mem_definition73IncomingTimes
  have radius := bridge.separationNorm_eq_diameter
  rw [firstRead, secondRead] at incoming radius
  have layer : (M.data.layers.atomLayer atom.1).1 = ell := by
    have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom.1).2
    have lower := M.lowestLayer_eq
    have upper := M.highestLayer_eq
    omega
  have bounds := domain.1 atom.1
  change (((M.data.layers.atomLayer atom.1).1 : ℝ) - 1) * (tau.1 : ℝ) <
      (reduction.events.eventTime atom.1 : ℝ) + reduction.realClockOrigin ∧
    (reduction.events.eventTime atom.1 : ℝ) + reduction.realClockOrigin <
      ((M.data.layers.atomLayer atom.1).1 : ℝ) * (tau.1 : ℝ) at bounds
  simp only [AssociatedTopologicalReduction.realClockOrigin, layer, M.lowestLayer_eq] at bounds
  have later : (0 : ℝ) < reduction.events.eventTime atom.1 := by nlinarith [bounds.1]
  have earlier : (reduction.events.eventTime atom.1 : ℝ) < tau.1 := by nlinarith [bounds.2]
  refine ⟨reduction.events.eventTime atom.1, ⟨?_, ?_⟩, incoming, radius⟩
  · exact_mod_cast later
  · exact_mod_cast earlier

private def transport_topological_witness {N ell d : ℕ}
    {M : Definition53OneLayerCMolecule N ell} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma delta : RawTrajectory d M.data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma)
    (history : TrajectoryPrefixEquivalent (associatedTransportTime M.data tau) gamma delta)
    (sourceContinuous : ∀ particle,
      ContinuousAt (fun time => gamma time particle) (associatedTransportTime M.data tau))
    (targetContinuous : ∀ particle,
      ContinuousAt (fun time => delta time particle) (associatedTransportTime M.data tau))
    (noSource : ¬ CollisionAt epsilon gamma (associatedTransportTime M.data tau))
    (noTarget : ¬ CollisionAt epsilon delta (associatedTransportTime M.data tau))
    (noOverlap : IsEmpty M.data.incidence.OverlapAtom)
    (targetAdmissible : AdmissibleTrajectoryOn epsilon delta
      (associatedReductionTimeWindow M.data tau)) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau M delta := by
  refine ⟨witness.reduction.transportClosedHistoryOfNoOverlapAtoms history sourceContinuous
    targetContinuous noSource noTarget noOverlap targetAdmissible, ?_⟩
  intro edge
  rw [witness.reduction.transportClosedHistoryOfNoOverlapAtoms_particle]
  exact witness.particleLines edge

/-- On the original full physical input volume, the same sole-C strict
incoming contact is exactly the genuine main topological BODY event. The
forward implication consumes the actual subset collision/flow producer;
the reverse uses the actual reduction's bottom phases and strict clock
domain on that same whole-input conull set. -/
theorem ae_actualSingleC_topologicalEvent_iff_strictIncoming {N ell d : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (one : M.data.incidence.atomCount = 1)
    (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (connected : ∀ first second : M.data.incidence.Line,
      M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf first).1 =
        M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf second).1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (cap : 2 ≤ Lambda) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M initial ↔
        actualSingleCStrictIncomingEvent M atom branches epsilon tau initial := by
  filter_upwards [Section14ActualSingleCContact.ae_actualSingleC_partialTrajectory_read
      M one atom branches connected hd positive Lambda Gamma cap tau,
    Topological.ae_allTopologicalMolecules_strictTimeDomain (N := N) hd positive Lambda Gamma tau,
    ae_allSubset_certificates (N := N) hd positive Lambda Gamma,
    ae_allSubset_noCollisionAt (N := N) hd positive Lambda Gamma tau.1]
    with initial actualReads strict certificates noTerminal
  constructor
  · rintro ⟨witness⟩
    exact strict_incoming_of_actual_witness M one atom branches hd positive Lambda Gamma tau initial
      witness (strict ell M witness)
  · rintro ⟨event, window, incoming, radius⟩
    let gamma := actualSingleCAssembledTrajectory M atom branches epsilon initial event
    let delta := moleculePartialTrajectory hd positive Lambda Gamma M initial
    let witness := actualSingleCAssembledWitness M one atom branches hd positive tau initial
      event window incoming radius
    have localRegular := local_regular M one atom branches epsilon initial event incoming radius
    have localOrder : ∀ parent child, M.data.incidence.Parent parent child →
        (actualSingleCLocalState M atom branches epsilon initial event).2 child <
          (actualSingleCLocalState M atom branches epsilon initial event).2 parent :=
      fun parent child related => (no_parent M one atom.1 parent child related).elim
    have localDistinct : Function.Injective
        (actualSingleCLocalState M atom branches epsilon initial event).2 :=
      fun first second _ => (only_atom M one atom.1 first).trans (only_atom M one atom.1 second).symm
    have sourceAdmissible : AdmissibleTrajectory epsilon gamma :=
      M.wellFormed.linePathWellFormed.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
        Identity.equivFin M.wellFormed.definition73AtomBranchPresentationFamily positive
        (actualSingleCLocalState M atom branches epsilon initial event)
        localRegular localOrder localDistinct
    have collisionCatalogue :=
      M.wellFormed.linePathWellFormed.collisionTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
        Identity.equivFin M.wellFormed.definition73AtomBranchPresentationFamily positive
        (actualSingleCLocalState M atom branches epsilon initial event)
        localRegular localOrder localDistinct
    have noSource : ¬ CollisionAt epsilon gamma (associatedTransportTime M.data tau.1) := by
      intro collision
      have member : associatedTransportTime M.data tau.1 ∈ collisionTimes epsilon gamma := collision
      dsimp only [gamma, actualSingleCAssembledTrajectory] at member
      rw [collisionCatalogue] at member
      obtain ⟨other, same⟩ := member
      change (actualSingleCLocalState M atom branches epsilon initial event).2 other.1 =
        (associatedTransportTime M.data tau.1 : ℝ) at same
      rw [local_time M one atom branches epsilon initial event other.1,
        M.associatedTransportTime_eq] at same
      exact (ne_of_lt (show (event : ℝ) < tau.1 by exact_mod_cast window.2)) same
    have actualRead := actualReads event window incoming radius
    have history : TrajectoryPrefixEquivalent (associatedTransportTime M.data tau.1) gamma delta := by
      apply trajectoryPrefixEquivalent_iff.mpr
      intro query bounded
      rw [M.associatedTransportTime_eq] at bounded
      funext particle
      obtain ⟨line, rfl⟩ := (Identity.equivFin : M.data.incidence.Line ≃ _).surjective particle
      exact (actualSingleCAssembledTrajectory_line_read M one atom branches connected epsilon
        initial event query line).trans (actualRead.2 query bounded line).symm
    obtain ⟨certificate, selected, _regular⟩ := certificates M.particleSet
    have conjugation : TrajectoryConjugate delta certificate.trajectory M.lineToSubsetIndexEquiv := by
      rw [selected]
      intro time particle
      rfl
    have targetAdmissible : AdmissibleTrajectory epsilon delta :=
      conjugation.symm.admissibleTrajectory_map certificate.admissible
    have noTarget : ¬ CollisionAt epsilon delta (associatedTransportTime M.data tau.1) := by
      intro collision
      have actual := (conjugation.collisionAt_iff epsilon _).mp collision
      rw [selected, M.associatedTransportTime_eq] at actual
      exact noTerminal M.particleSet actual
    have noOverlap : IsEmpty M.data.incidence.OverlapAtom := by
      refine ⟨fun other => ?_⟩
      have impossible := (M.isCMolecule other.1).symm.trans other.2
      cases impossible
    exact ⟨transport_topological_witness (gamma := gamma) (delta := delta) witness history
      (continuousAt_pi.mp (sourceAdmissible.continuousAt_of_not_collisionAt noSource))
      (continuousAt_pi.mp (targetAdmissible.continuousAt_of_not_collisionAt noTarget))
      noSource noTarget noOverlap
      (conjugation.symm.admissibleTrajectoryOn_map
        (admissibleTrajectoryOn_of_admissibleTrajectory certificate.admissible
          certificate.freeFlightTrajectory (associatedReductionTimeWindow M.data tau.1)))⟩

end

end Boltzmann.HardSphere.Section14ActualSingleCBody
