module

public import Boltzmann.HardSphere.Section14ActualSingleOOrbit
public import Boltzmann.HardSphere.Section14ActualOneAtomGeometry
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.Section14PhysicalInputNormalization
public import Boltzmann.Molecule.ActualCollisionBranchPartialEquiv
public import Boltzmann.Estimates.Section14ActualFNativePaperStep

/-!
# The original single-C regular extension at its physical root

The genuine none-presentation isomorphism reads the entire native input
on the original line carrier. Its original all-bottom tuple has the exact
negative layer-origin shear. Complete regular extensions in the original
strict domain are precisely actual C contacts in the first-layer open
window. At the physical observation clock their original fixed root reads
the genuine two-line C update followed by free transport by tau.

Both implications construct or read complete original edge/time states.
The canonical presentation may place the root in either slot. No retained
fiber equality, physical-flow equality, density qualification or exceptional
fixed slice is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualSingleCRegularExtension

open Classical MeasureTheory Set Boltzmann.Molecule Boltzmann.HardSphere
open Section14ActualSingleOOrbit Section14ActualOneAtomGeometry
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration

noncomputable section

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)

private abbrev presentation := actualSingleOOrbitPresentation M two supported permutation
private abbrev nativeData := (presentation M two supported permutation).markedNone.molecule.1.data
private def dataIso : MoleculeDataIso M.1.data (nativeData M two supported permutation) :=
  (presentation M two supported permutation).noneIso.dataIso

/-- Every original line reads the same actual none-slot input through its
genuine data isomorphism, with no coordinate removed. -/
def actualSingleCNativeLineInput {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    Definition73LinePhaseConfiguration d M.1.data.incidence :=
  fun line => (dataIso M two supported permutation).configurationEquiv d initial line.val

variable (atom : M.1.data.incidence.CAtom)

private abbrev root := (actualFNativePaperGeometry parameters ell).rooted M supported ⟨atom.1⟩
private abbrev boundary := M.1.section14RootBoundary
  (root M supported atom).uniqueRoot (root M supported atom).connected ⟨atom.1⟩
private abbrev branches := (boundary M supported atom).section14CanonicalPresentations atom.1
private abbrev rootLine := M.1.section14RootLine (root M supported atom).uniqueRoot
private abbrev rootEdge :=
  (M.1.wellFormed.lineEndWellFormed.topEndOf (rootLine M supported atom)).1
private abbrev origin (tau : PositiveLayerWidth) : ℝ :=
  (((boundary M supported atom).data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)

/-- The original ordered incoming branches, read on the actual native
none input through precisely the original canonical presentation. -/
def actualSingleCNativeIncomingPair {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    PhasePoint d × PhasePoint d :=
  let B := boundary M supported atom
  let b := branches M supported atom
  let input := actualSingleCNativeLineInput M two supported permutation initial
  (input (B.data.incidence.lineOfEdge (B.data.incidence.portEdge b.bottomFirst)),
    input (B.data.incidence.lineOfEdge (B.data.incidence.portEdge b.bottomSecond)))

/-- The actual C contact lies in the literal open physical layer window. -/
def actualSingleCNativeStrictContact {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) : Prop :=
  let pair := actualSingleCNativeIncomingPair M two supported permutation atom initial
  ∃ time ∈ Ioo (0 : ℝ) (tau.1 : ℝ),
    time ∈ definition73IncomingTimes (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2) ∧
      ‖pair.1.1 - pair.2.1 + time • (pair.1.2 - pair.2.2)‖ = epsilon

/-- The genuine state-dependent two-line C update reads the original root
after exactly tau of physical free flight. -/
def actualSingleCNativeObservedRoot {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    PhasePoint d :=
  let B := boundary M supported atom
  let b := branches M supported atom
  Kinetic.freeTransport (tau.1 : ℝ)
    (definition73ActualTwoLineCollisionMap epsilon
      (B.data.incidence.lineOfEdge (B.data.incidence.portEdge b.bottomFirst))
      (B.data.incidence.lineOfEdge (B.data.incidence.portEdge b.bottomSecond))
      (actualSingleCNativeLineInput M two supported permutation initial)
      (rootLine M supported atom))

/-- The complete original all-bottom input, including every literal end,
with the exact negative original layer-origin shift. -/
def actualSingleCNativeBottom {d : ℕ} (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    Definition73BottomEndPhaseConfiguration d (boundary M supported atom).data.incidence :=
  definition73BottomClockOriginMeasurableEquiv (origin M supported atom tau)
    ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (boundary M supported atom).wellFormed.lineEndWellFormed
      (MoleculeDataIso.canonicalNormalizedLineLabeling (boundary M supported atom).data) d).symm
        ((dataIso M two supported permutation).configurationEquiv d initial))

/-- The literal original chronological domain and original physical root
test; the virtual top phase is observed at ell times tau. -/
def actualSingleCRegularRootStateSet {d : ℕ} (tau : PositiveLayerWidth)
    (s : Set (PhasePoint d)) :
    Set (Definition73AllEdgeRealAssociatedVariables d (boundary M supported atom).data.incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain (boundary M supported atom).data.layers tau ∧
    Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ)) (state.1 (rootEdge M supported atom)) ∈ s}

private theorem only_atom (one : M.1.data.incidence.atomCount = 1)
    (other : M.1.data.incidence.Atom) : other = atom.1 := by
  have cardinal : Fintype.card M.1.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  exact (unique other).trans (unique atom.1).symm

private theorem no_parent (one : M.1.data.incidence.atomCount = 1)
    (parent child : (boundary M supported atom).data.incidence.Atom) :
    ¬ (boundary M supported atom).data.incidence.Parent parent child := by
  intro related
  exact (boundary M supported atom).wellFormed.parentAcyclic.parent_ne related
    ((only_atom M atom one parent).trans (only_atom M atom one child).symm)

private theorem port_bottom (one : M.1.data.incidence.atomCount = 1)
    (port : (boundary M supported atom).data.incidence.Port)
    (member : port ∈ (boundary M supported atom).data.incidence.bottomPortsAt atom.1) :
    (boundary M supported atom).data.incidence.IsBottomEnd
      ((boundary M supported atom).data.incidence.portEdge port) := by
  let B := boundary M supported atom
  have notEmpty := B.data.incidence.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
    B.wellFormed.linePathWellFormed.emptyEndArity
    (B.data.incidence.edgeAtAtomOnBottom_portEdge member)
  have notBond : B.data.incidence.edgeForm (B.data.incidence.portEdge port) ≠ .bond := by
    intro form
    let bond : B.data.incidence.BondEdge := ⟨B.data.incidence.portEdge port, form⟩
    exact no_parent M supported atom one _ _
      ⟨_, B.wellFormed.linePathWellFormed.bondOrientation.parentVia_endpoints bond⟩
  change B.data.incidence.IsBottomEnd (B.data.incidence.portEdge port)
  rw [B.data.incidence.isBottomEnd_iff]
  refine ⟨?_, Or.inr ⟨port, (B.data.incidence.mem_portsOfEdge _ _).mpr rfl,
    ((B.data.incidence.mem_bottomPortsAt atom.1 port).mp member).2⟩⟩
  cases form : B.data.incidence.edgeForm (B.data.incidence.portEdge port) with
  | bond => exact (notBond form).elim
  | emptyEnd => exact (notEmpty form).elim
  | nonemptyEnd status => cases status <;> simp [form]

private theorem branch_lines_ne :
    (boundary M supported atom).data.incidence.lineOfEdge
        ((boundary M supported atom).data.incidence.portEdge (branches M supported atom).bottomFirst) ≠
      (boundary M supported atom).data.incidence.lineOfEdge
        ((boundary M supported atom).data.incidence.portEdge (branches M supported atom).bottomSecond) := by
  let b := branches M supported atom
  let pair : (boundary M supported atom).data.incidence.BottomPortPair atom.1 :=
    ⟨b.bottomFirst, b.bottomSecond, b.bottomFirst_ne_second, b.bottomPortsAt_eq_pair⟩
  exact pair.lineOfPortEdge_ne (boundary M supported atom).wellFormed.linePathWellFormed

private theorem inverse_clock_bottom_read {raw : RawIncidence} {d : ℕ}
    (ends : raw.LineEndWellFormed) (labels : NormalizedLineLabeling raw)
    (clock : ℝ) (initial : Configuration d raw.lineCount)
    (state : Definition73AllEdgeRealAssociatedVariables d raw)
    (bottom : definition73BottomEndPhaseRestriction state.1 =
      definition73BottomClockOriginMeasurableEquiv clock
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv ends labels d).symm initial))
    (edge : raw.BottomEnd) :
    ((definition73AllEdgeClockOriginMeasurableEquiv clock).symm state).1 edge.1 =
      initial (labels (raw.lineOfEdge edge.1)) := by
  let chart := definition73BottomEndToNormalizedConfigurationMeasurableEquiv ends labels d
  have boundaryRead := congrFun bottom edge
  change state.1 edge.1 = Kinetic.freeTransport (-clock) (chart.symm initial edge) at boundaryRead
  change Kinetic.freeTransport clock (state.1 edge.1) = _
  rw [boundaryRead, ← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
  have coordinate := definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply
    ends labels d (chart.symm initial) (raw.lineOfEdge edge.1)
  rw [chart.apply_symm_apply, ends.bottomEndOf_lineOfEdge] at coordinate
  exact coordinate.symm

private theorem local_incoming (one : M.1.data.incidence.atomCount = 1) {d : ℕ}
    (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (state : Definition73AllEdgeRealAssociatedVariables d (boundary M supported atom).data.incidence)
    (bottom : definition73BottomEndPhaseRestriction state.1 =
      actualSingleCNativeBottom M two supported permutation atom tau initial) :
    (branches M supported atom).incomingPhasePair
      ((definition73AllEdgeClockOriginMeasurableEquiv (origin M supported atom tau)).symm state).1 =
        actualSingleCNativeIncomingPair M two supported permutation atom initial := by
  let B := boundary M supported atom
  let oldInitial : Configuration d B.data.incidence.lineCount :=
    (dataIso M two supported permutation).configurationEquiv d initial
  let labels : NormalizedLineLabeling B.data.incidence :=
    MoleculeDataIso.canonicalNormalizedLineLabeling B.data
  have bottomRead : definition73BottomEndPhaseRestriction state.1 =
      definition73BottomClockOriginMeasurableEquiv (origin M supported atom tau)
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          B.wellFormed.lineEndWellFormed labels d).symm oldInitial) := bottom
  have first := inverse_clock_bottom_read B.wellFormed.lineEndWellFormed labels
    (origin M supported atom tau) oldInitial state bottomRead
    ⟨B.data.incidence.portEdge (branches M supported atom).bottomFirst,
      port_bottom M supported atom one _ (branches M supported atom).bottomFirst_mem⟩
  have second := inverse_clock_bottom_read B.wellFormed.lineEndWellFormed labels
    (origin M supported atom tau) oldInitial state bottomRead
    ⟨B.data.incidence.portEdge (branches M supported atom).bottomSecond,
      port_bottom M supported atom one _ (branches M supported atom).bottomSecond_mem⟩
  exact Prod.ext first second

private theorem root_collision_read {d : ℕ}
    (epsilon : ℝ)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (slot : Fin 2) (rootSlot : rootEdge M supported atom = (branches M supported atom).topEdgeAtSlot slot) :
    definition73ActualTwoLineCollisionMap epsilon
        ((boundary M supported atom).data.incidence.lineOfEdge
          ((boundary M supported atom).data.incidence.portEdge (branches M supported atom).bottomFirst))
        ((boundary M supported atom).data.incidence.lineOfEdge
          ((boundary M supported atom).data.incidence.portEdge (branches M supported atom).bottomSecond))
        (actualSingleCNativeLineInput M two supported permutation initial) (rootLine M supported atom) =
      definition73PhasePairAtSlot
        (definition73ActualCollisionMap epsilon (actualSingleCNativeIncomingPair M two supported permutation atom initial)) slot := by
  have owner : (boundary M supported atom).data.incidence.lineOfEdge (rootEdge M supported atom) =
      rootLine M supported atom := M.1.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _
  have distinct := branch_lines_ne M supported atom
  have slotOwner := congrArg (boundary M supported atom).data.incidence.lineOfEdge rootSlot
  fin_cases slot
  · have rootFirst : rootLine M supported atom =
        (boundary M supported atom).data.incidence.lineOfEdge
          ((boundary M supported atom).data.incidence.portEdge (branches M supported atom).bottomFirst) :=
      owner.symm.trans (slotOwner.trans (branches M supported atom).first_serial.2.2.symm)
    simp only [rootFirst, definition73ActualTwoLineCollisionMap, actualSingleCNativeIncomingPair,
      Function.update_of_ne distinct, Function.update_self]
    rfl
  · have rootSecond : rootLine M supported atom =
        (boundary M supported atom).data.incidence.lineOfEdge
          ((boundary M supported atom).data.incidence.portEdge (branches M supported atom).bottomSecond) :=
      owner.symm.trans (slotOwner.trans (branches M supported atom).second_serial.2.2.symm)
    simp only [rootSecond, definition73ActualTwoLineCollisionMap, actualSingleCNativeIncomingPair,
      Function.update_self]
    rfl

private theorem physical_root_read (one : M.1.data.incidence.atomCount = 1) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (state : Definition73AllEdgeRealAssociatedVariables d (boundary M supported atom).data.incidence)
    (bottom : definition73BottomEndPhaseRestriction state.1 =
      actualSingleCNativeBottom M two supported permutation atom tau initial)
    (regular : ∀ other, state ∈ ((boundary M supported atom).section14CanonicalPresentations other).definition73RegularContactStateSet epsilon) :
    Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ)) (state.1 (rootEdge M supported atom)) =
      actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial := by
  let B := boundary M supported atom
  let b := branches M supported atom
  let localState := (definition73AllEdgeClockOriginMeasurableEquiv (origin M supported atom tau)).symm state
  have localRegular : localState ∈ b.definition73RegularContactStateSet epsilon :=
    (b.definition73RegularContactStateSet_clockOrigin_iff epsilon (origin M supported atom tau) localState).mp
      (by simpa only [localState, MeasurableEquiv.apply_symm_apply] using regular atom.1)
  have incoming := local_incoming M two supported permutation atom one tau initial state bottom
  change localState.2 atom.1 ∈ definition73IncomingTimes
      ((b.incomingPhasePair localState.1).1.1 - (b.incomingPhasePair localState.1).2.1)
      ((b.incomingPhasePair localState.1).1.2 - (b.incomingPhasePair localState.1).2.2) ∧
    ‖(b.incomingPhasePair localState.1).1.1 - (b.incomingPhasePair localState.1).2.1 + localState.2 atom.1 •
      ((b.incomingPhasePair localState.1).1.2 - (b.incomingPhasePair localState.1).2.2)‖ = epsilon ∧
    b.outgoingPhasePair localState.1 = definition73SerialOutput (B.data.incidence.atomKind atom.1) epsilon
      (localState.2 atom.1, b.incomingPhasePair localState.1) at localRegular
  rw [show B.data.incidence.atomKind atom.1 = .C from atom.2] at localRegular
  rw [incoming] at localRegular
  have output : b.outgoingPhasePair localState.1 = definition73ActualCollisionMap epsilon
      (actualSingleCNativeIncomingPair M two supported permutation atom initial) :=
    localRegular.2.2.trans
      (definition73ActualCollisionMap_eq_serialOutput epsilon _ localRegular.1 localRegular.2.1).symm
  obtain ⟨slot, fixedShape, _unique⟩ := actualF_oneAtom_rootBoundary_fixed_slot M one
    (root M supported atom).uniqueRoot (root M supported atom).connected ⟨atom.1⟩ atom.1
  have fixed : rootEdge M supported atom ∈ B.data.incidence.fixedEndEdges :=
    (B.data.incidence.mem_fixedEndEdges _).mpr
      ((M.1.section14RootBoundary_fixed_iff (root M supported atom).uniqueRoot
        (root M supported atom).connected ⟨atom.1⟩ _).mpr rfl)
  have rootSlot := (fixedShape (rootEdge M supported atom)).mp fixed
  have rootPhase : localState.1 (rootEdge M supported atom) =
      definition73PhasePairAtSlot (b.outgoingPhasePair localState.1) slot := by
    rw [rootSlot]
    fin_cases slot <;> rfl
  have lower : B.data.layers.bounds.ellLo = ell := M.2.1.2.1.1
  have shear : Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ)) (state.1 (rootEdge M supported atom)) =
      Kinetic.freeTransport (tau.1 : ℝ) (localState.1 (rootEdge M supported atom)) := by
    change Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ)) _ =
      Kinetic.freeTransport (tau.1 : ℝ) (Kinetic.freeTransport (origin M supported atom tau) _)
    rw [← Kinetic.freeTransport_add]
    congr 1
    change (ell : ℝ) * (tau.1 : ℝ) = (tau.1 : ℝ) + (((B.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    rw [lower]
    ring
  rw [shear, rootPhase, output]
  exact congrArg (Kinetic.freeTransport (tau.1 : ℝ))
    (root_collision_read M two supported permutation atom epsilon initial slot rootSlot).symm

/-- The genuine original regular-extension event is exactly strict native
C contact in the actual physical window together with its actual observed
root test. All original bottom phases and both possible root slots remain. -/
theorem actualSingleC_regularExtension_iff
    (one : M.1.data.incidence.atomCount = 1) {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (s : Set (PhasePoint d)) :
    actualSingleCNativeBottom M two supported permutation atom tau initial ∈
        definition73RegularExtensionBottomSet (boundary M supported atom).section14CanonicalPresentations epsilon
          (actualSingleCRegularRootStateSet M supported atom tau s) ↔
      actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ∧
        actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s := by
  let B := boundary M supported atom
  let b := branches M supported atom
  have singleLayer : B.data.layers.bounds.ellLo = B.data.layers.bounds.ellHi :=
    M.2.1.2.1.1.trans M.2.1.2.1.2.symm
  constructor
  · rintro ⟨state, bottom, regular, domain, observed⟩
    let localState := (definition73AllEdgeClockOriginMeasurableEquiv (origin M supported atom tau)).symm state
    have localRegular : localState ∈ b.definition73RegularContactStateSet epsilon :=
      (b.definition73RegularContactStateSet_clockOrigin_iff epsilon (origin M supported atom tau) localState).mp
        (by simpa only [localState, MeasurableEquiv.apply_symm_apply] using regular atom.1)
    have incoming := local_incoming M two supported permutation atom one tau initial state bottom
    have window := ((section14_realTimeDomain_clockOrigin_iff B.data singleLayer tau state.2).mp domain).1 atom.1
    have localWindow : localState.2 atom.1 ∈ Ioo (0 : ℝ) (tau.1 : ℝ) := window
    have contact : actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial := by
      refine ⟨localState.2 atom.1, localWindow, ?_, ?_⟩
      · exact incoming ▸ localRegular.1
      · exact incoming ▸ localRegular.2.1
    exact ⟨contact, (physical_root_read M two supported permutation atom one epsilon tau initial
      state bottom regular) ▸ observed⟩
  · rintro ⟨⟨time, window, incoming, radius⟩, observed⟩
    let localBottom := (definition73BottomClockOriginMeasurableEquiv (origin M supported atom tau)).symm
      (actualSingleCNativeBottom M two supported permutation atom tau initial)
    let seed : Definition73AllEdgeRealAssociatedVariables d B.data.incidence := definition73BottomSeed localBottom
    let localState := b.updateAllEdgePhaseTimeState seed
      (definition73SerialOutput .C epsilon (time, actualSingleCNativeIncomingPair M two supported permutation atom initial), time)
    let state := definition73AllEdgeClockOriginMeasurableEquiv (origin M supported atom tau) localState
    have localBottomRead : definition73BottomEndPhaseRestriction localState.1 = localBottom := by
      funext edge
      exact (b.updateOutgoingAllEdgePhase_apply_bottomEnd B.wellFormed.linePathWellFormed seed.1
        _ edge.1 edge.2).trans (definition73BottomSeed_bottom localBottom edge)
    have bottom : definition73BottomEndPhaseRestriction state.1 =
        actualSingleCNativeBottom M two supported permutation atom tau initial := by
      rw [definition73BottomEndPhaseRestriction_clockOrigin, localBottomRead]
      exact (definition73BottomClockOriginMeasurableEquiv (origin M supported atom tau)).apply_symm_apply _
    have localIncoming : b.incomingPhasePair localState.1 =
        actualSingleCNativeIncomingPair M two supported permutation atom initial := by
      have read := local_incoming M two supported permutation atom one tau initial state bottom
      simpa only [state, MeasurableEquiv.symm_apply_apply] using read
    have localTime (other : B.data.incidence.Atom) : localState.2 other = time := by
      rw [only_atom M atom one other]
      exact b.updateAllEdgePhaseTimeState_time_self seed _
    have localRegular : localState ∈ b.definition73RegularContactStateSet epsilon := by
      change _ ∧ _ ∧ _
      rw [localIncoming, localTime atom.1]
      refine ⟨incoming, radius, ?_⟩
      rw [show B.data.incidence.atomKind atom.1 = .C from atom.2]
      exact b.updateAllEdgePhaseTimeState_outgoingPhasePair B.wellFormed.linePathWellFormed seed _
    have regular : ∀ other, state ∈ (B.section14CanonicalPresentations other).definition73RegularContactStateSet epsilon := by
      intro other
      rw [only_atom M atom one other]
      exact (b.definition73RegularContactStateSet_clockOrigin_iff epsilon (origin M supported atom tau) localState).mpr localRegular
    have domain : state.2 ∈ definition73RealAssociatedTimeDomain B.data.layers tau := by
      apply (section14_realTimeDomain_clockOrigin_iff B.data singleLayer tau state.2).mpr
      refine ⟨?_, ?_⟩
      · intro other
        change 0 < localState.2 other + origin M supported atom tau - origin M supported atom tau ∧
          localState.2 other + origin M supported atom tau - origin M supported atom tau < tau.1
        simpa only [Set.mem_Ioo, add_sub_cancel_right, localTime other] using window
      · intro parent child related
        exact (no_parent M supported atom one parent child related).elim
    refine ⟨state, bottom, regular, domain, ?_⟩
    rw [physical_root_read M two supported permutation atom one epsilon tau initial state bottom regular]
    exact observed

end
end Boltzmann.Main.Section14ActualSingleCRegularExtension
