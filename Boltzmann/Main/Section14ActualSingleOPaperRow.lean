module

public import Boltzmann.Estimates.Section14ActualFNativePaperStep
public import Boltzmann.HardSphere.Section14ActualOneAtomGeometry
public import Boltzmann.Molecule.ActualSingleORetainedIntegral
public import Boltzmann.Molecule.Definition73LocalSwapCovariance

/-!
# The original single-O native paper row at every physical root

The actual one-atom F geometry selects the fixed slot of the original
canonical presentation. The proved retained clock change rebases that same
raw schedule and presentation to layer one. Its two every-fixed signed
input formulas then read the original row as minus the strict incoming
contact integral, with its original epsilon factor and both input factors.

Slot one keeps its original ordered kernel. Only the resulting contact
predicate is read with the root first, using simultaneous negation of the
relative vectors at the same event time. No presentation family is changed.
This is the necessary single-O paper-row consumer for the native I3 bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualSingleOPaperRow

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep Section14ActualOneAtomGeometry
open RetainedFixedTopDisintegration ActualSingleORetainedIntegral

noncomputable section

/-- The literal first-layer open-window incoming radius contact, with the
original ordered phase pair and real event time. -/
def singleOPaperIncomingContact {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (phases : PhasePoint d × PhasePoint d) : Prop :=
  ∃ time ∈ Set.Ioo (0 : ℝ) (tau.1 : ℝ),
    time ∈ definition73IncomingTimes
      (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) ∧
    ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon

private theorem incomingContact_swap {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (phases : PhasePoint d × PhasePoint d) :
    singleOPaperIncomingContact epsilon tau (Prod.swap phases) ↔
      singleOPaperIncomingContact epsilon tau phases := by
  have positionSwap : phases.2.1 - phases.1.1 = -(phases.1.1 - phases.2.1) := by abel
  have velocitySwap : phases.2.2 - phases.1.2 = -(phases.1.2 - phases.2.2) := by abel
  unfold singleOPaperIncomingContact
  simp only [Prod.swap, positionSwap, velocitySwap, definition73IncomingTimes_neg_neg,
    smul_neg, ← neg_add, norm_neg]

private theorem source_kind
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    (other : M.1.data.incidence.Atom) : M.1.data.incidence.atomKind other = .O := by
  have cardinal : Fintype.card M.1.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have same : other = atom.1 := (unique other).trans (unique atom.1).symm
  rw [same]
  exact atom.2

private theorem source_sign
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom) :
    (-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card = -1 := by
  have all : M.1.data.incidence.overlapAtoms = M.1.data.incidence.atomFinset := by
    ext other
    simp only [RawIncidence.mem_overlapAtoms, RawIncidence.mem_atomFinset,
      source_kind M one atom other]
  rw [all, M.1.data.incidence.card_atomFinset, one]
  norm_num

private theorem firstLayer_contact
    {d : ℕ} (M : LabeledMolecule) (noLinks : M.data.incidence.linkCount = 0)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (one : M.data.incidence.atomCount = 1)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (phases : PhasePoint d × PhasePoint d) :
    singleOIncomingWindowContact (M.section14FirstLayer noLinks).data schedule one
        epsilon tau phases ↔ singleOPaperIncomingContact epsilon tau phases := by
  change (∃ time ∈ Set.Ioo ((((1 : ℕ) : ℝ) - 1) * (tau.1 : ℝ)) (((1 : ℕ) : ℝ) * (tau.1 : ℝ)),
    time ∈ definition73IncomingTimes
      (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) ∧
    ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon) ↔ _
  simp only [Nat.cast_one, sub_self, zero_mul, one_mul, singleOPaperIncomingContact]

/-- At every physical root, the original supported single-O F row is its
signed strict incoming first-layer integral. The original schedule,
canonical presentation, epsilon factor and complete signed input are
retained; its joint L1 is produced from measurability and L1 of g. -/
theorem actualFNativePaperRow_singleO
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase =
      associatedIntegralEpsilonFactor d M.1.data epsilon *
        -(∫ other : PhasePoint d,
          (if singleOPaperIncomingContact epsilon tau
              (Kinetic.freeTransport (-(tau.1 : ℝ)) phase, other) then (1 : ℝ) else 0) *
            g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) * g other ∂volume) := by
  classical
  let hasAtom : Nonempty M.1.data.incidence.Atom := ⟨atom.1⟩
  let root := (actualFNativePaperGeometry parameters ell).rooted M supported hasAtom
  let boundary := M.1.section14RootBoundary root.uniqueRoot root.connected hasAtom
  let noParent : ∀ parent : boundary.data.incidence.Atom,
      ¬ boundary.data.incidence.Parent parent root.current :=
    fun parent relation => root.noParent parent
      ((M.1.section14RootBoundary_parent_iff root.uniqueRoot root.connected hasAtom
        parent root.current).mp relation)
  let schedule := boundary.section14CanonicalLastSchedule root.current noParent
  let presentations := boundary.section14CanonicalPresentations
  let firstLayer := boundary.section14FirstLayer supported.2
  let initial := Kinetic.freeTransport (-(tau.1 : ℝ)) phase
  let index : Fin boundary.data.incidence.atomCount := ⟨0, by change 0 < M.1.data.incidence.atomCount; omega⟩
  have kindEq : boundary.data.incidence.atomKind (schedule.atomAt index) = .O :=
    source_kind M one atom (schedule.atomAt index)
  have top_shape (edge : boundary.data.incidence.Edge) :
      boundary.data.incidence.IsTopEnd edge ↔
        edge = (presentations (schedule.atomAt index)).topEdgeAtSlot 0 ∨
          edge = (presentations (schedule.atomAt index)).topEdgeAtSlot 1 :=
    actualF_oneAtom_rootBoundary_top_shape M one root.uniqueRoot root.connected hasAtom
      (schedule.atomAt index) edge
  obtain ⟨slot, fixedShape, _uniqueSlot⟩ :=
    actualF_oneAtom_rootBoundary_fixed_slot M one root.uniqueRoot root.connected hasAtom
      (schedule.atomAt index)
  have origin_zero : (((firstLayer.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) = 0 := by
    change (((1 : ℕ) : ℝ) - 1) * (tau.1 : ℝ) = 0
    norm_num
  have contact (phases : PhasePoint d × PhasePoint d) :
      singleOIncomingWindowContact firstLayer.data schedule one epsilon tau phases ↔
        singleOPaperIncomingContact epsilon tau phases :=
    firstLayer_contact boundary supported.2 schedule one epsilon tau phases
  have firstIntegral :
      (∫ state, firstLayer.data.section14InputQ tau g state
        ∂retainedFixedTopKernel schedule boundary.wellFormed.linePathWellFormed presentations
          epsilon (fun _ => initial)) =
        ∫ other : PhasePoint d,
          (if singleOPaperIncomingContact epsilon tau (initial, other) then (1 : ℝ) else 0) *
            g initial * g other ∂volume := by
    fin_cases slot
    · have read := integral_retainedInput_slotZero firstLayer.data schedule
        boundary.wellFormed.linePathWellFormed presentations one kindEq top_shape fixedShape
        epsilon (fun _ => initial) tau g gMeasurable gIntegrable
      simp only [origin_zero, Kinetic.freeTransport_zero, contact] at read
      (convert read using 1; rfl)
    · have read := integral_retainedInput_slotOne firstLayer.data schedule
        boundary.wellFormed.linePathWellFormed presentations one kindEq top_shape fixedShape
        epsilon (fun _ => initial) tau g gMeasurable gIntegrable
      have swap (other : PhasePoint d) :
          singleOPaperIncomingContact epsilon tau (other, initial) ↔
            singleOPaperIncomingContact epsilon tau (initial, other) :=
        incomingContact_swap epsilon tau (initial, other)
      simp only [origin_zero, Kinetic.freeTransport_zero, contact, swap] at read
      (convert read using 1; rfl)
  have lower : boundary.data.layers.bounds.ellLo = ell := M.2.1.2.1.1
  have singleLayer : boundary.data.layers.bounds.ellLo = boundary.data.layers.bounds.ellHi :=
    M.2.1.2.1.1.trans M.2.1.2.1.2.symm
  have rebase := boundary.section14FirstLayer_retainedRootIntegral supported.2 singleLayer
    schedule presentations epsilon tau g phase
  rw [lower] at rebase
  have factor := M.1.section14RootBoundary_epsilonFactor root.uniqueRoot root.connected
    hasAtom d epsilon
  unfold actualFNativePaperRow
  rw [dite_eq_left supported, dite_eq_left hasAtom]
  change (-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d boundary.data.incidence epsilon *
      (∫ state, boundary.data.section14InputQ tau g state
        ∂retainedFixedTopKernel schedule boundary.wellFormed.linePathWellFormed presentations
          epsilon (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase)) = _
  rw [source_sign M one atom, factor, ← rebase, firstIntegral]
  ring

end
end Boltzmann.Main.Section14ActualSingleOPaperRow
