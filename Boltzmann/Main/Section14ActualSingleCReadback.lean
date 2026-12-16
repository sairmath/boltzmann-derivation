module

public import Boltzmann.HardSphere.Section14ActualSingleCOrbit
public import Boltzmann.Main.Section14ActualSingleCPaperRow
public import Boltzmann.Molecule.AssociatedIntegralNaturality
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The same original actual single-C tensor and paper row

The original canonical root-boundary presentation is transported back to
the genuine original ordered ports. The same none isomorphism reindexes
ALL native input phases onto original lines. Its strict real contact
window is precisely the source of the genuine C branch, whose root reader
contains the same terminal physical free flight by tau.

The two signed root-set pairings therefore have the same whole source
product and the original epsilon factor. Their proved L1 laws identify
the rows on physical phase volume. No prescribed retained slice, inverse
flow, row-equality premise or extra density bound is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualSingleCReadback

open Classical MeasureTheory Set Boltzmann.Molecule Boltzmann.HardSphere
open Section5ActualAE.Topological Section14ActualSingleOOrbit
open Section14ActualSingleCOrbit Section14ActualSingleCSignedBranch
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Boltzmann.Main.Section14ActualSingleCRegularExtension
open Boltzmann.Main.Section14ActualSingleCPaperRow
open Boltzmann.Main.Section14ActualPaperRowIntegrability
open scoped BigOperators

noncomputable section

private def isoLineCoordinates {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (d : ℕ) :
    Configuration d target.incidence.lineCount ≃ᵐ
      Definition73LinePhaseConfiguration d source.incidence :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Fin target.incidence.lineCount => PhasePoint d)
    (iso.incidenceIso.lineEquiv.trans Identity.equivFin)).symm

private theorem isoLineCoordinates_preserving {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (d : ℕ) :
    MeasurePreserving (isoLineCoordinates iso d) := by
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Fin target.incidence.lineCount => PhasePoint d)
    (iso.incidenceIso.lineEquiv.trans Identity.equivFin)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin target.incidence.lineCount => PhasePoint d)
        (iso.incidenceIso.lineEquiv.trans Identity.equivFin))

private theorem isoLineCoordinates_input {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ}
    (initial : Configuration d target.incidence.lineCount) :
    isoLineCoordinates iso d initial =
      fun line : source.incidence.Line => iso.configurationEquiv d initial line.val := by
  funext line
  rw [iso.configurationEquiv_apply, iso.lineFinEquiv_apply]
  change initial (iso.incidenceIso.lineEquiv line).val =
    initial (iso.incidenceIso.lineEquiv (Identity.equivFin.symm (Identity.equivFin line))).val
  rw [Identity.equivFin.symm_apply_apply]

private theorem isoLineCoordinates_tensor {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ} (g : PhasePoint d → ℝ)
    (initial : Configuration d target.incidence.lineCount) :
    (∏ line : target.incidence.Line, g (initial line.val)) =
      ∏ line : source.incidence.Line, g (isoLineCoordinates iso d initial line) := by
  symm
  apply Fintype.prod_equiv iso.incidenceIso.lineEquiv
  intro line
  rfl

private def realContact {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (pair : PhasePoint d × PhasePoint d) : Prop :=
  ∃ time ∈ Ioo (0 : ℝ) (tau.1 : ℝ),
    time ∈ definition73IncomingTimes (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2) ∧
      ‖pair.1.1 - pair.2.1 + time • (pair.1.2 - pair.2.2)‖ = epsilon

private theorem window_source_realContact {raw : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (first second : raw.Line) (different : first ≠ second)
    (tau : PositiveLayerWidth) (phases : Definition73LinePhaseConfiguration d raw) :
    phases ∈ (actualSingleCWindowBranch positive first second different tau).source ↔
      realContact epsilon tau (phases first, phases second) := by
  rw [actualSingleCWindowBranch_source]
  change ((phases first, phases second) ∈ definition73StrictIncomingContactDomain epsilon ∧
    definition73ActualCollisionContactTime epsilon (phases first, phases second) ∈ Ioo 0 (tau.1 : ℝ)) ↔ _
  constructor
  · rintro ⟨contact, window⟩
    have selected := definition73ActualCollisionContactTime_spec epsilon contact
    exact ⟨_, window, selected.1, selected.2⟩
  · rintro ⟨time, window, incoming, radius⟩
    refine ⟨⟨time, incoming, radius⟩, ?_⟩
    rw [definition73ActualCollisionContactTime_eq_of_contact epsilon (phases first, phases second) incoming radius]
    exact window

private theorem window_source_measurable {raw : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (first second : raw.Line) (different : first ≠ second)
    (tau : PositiveLayerWidth) :
    MeasurableSet (actualSingleCWindowBranch (d := d) positive first second different tau).source := by
  rw [actualSingleCWindowBranch_source]
  exact (measurableSet_definition73ActualTwoLineCollisionDomain epsilon first second).inter
    (measurableSet_Ioo.preimage
      ((measurable_definition73ActualCollisionContactTime epsilon).comp
        ((measurable_pi_apply first).prodMk (measurable_pi_apply second))))

private theorem conditional_read (left right : Prop) (first second : ℝ)
    (events : left ↔ right) (weights : first = second)
    (leftDecision : Decidable left) (rightDecision : Decidable right) :
    @ite ℝ left leftDecision first 0 = @ite ℝ right rightDecision second 0 := by
  by_cases active : left
  · rw [ite_eq_left active, ite_eq_left (events.mp active)]
    exact weights
  · rw [ite_eq_right active, ite_eq_right (fun member => active (events.mpr member))]

private theorem double_indicator_read {X : Type*}
    (source test : Set X) (input : X → ℝ) (point : X) :
    (if point ∈ source ∧ point ∈ test then input point else 0) =
      source.indicator (test.indicator input) point := by
  by_cases active : point ∈ source
  · rw [Set.indicator_of_mem active]
    by_cases observed : point ∈ test
    · rw [ite_eq_left ⟨active, observed⟩, Set.indicator_of_mem observed]
    · rw [ite_eq_right (fun member => observed member.2), Set.indicator_of_notMem observed]
  · rw [ite_eq_right (fun member => active member.1), Set.indicator_of_notMem active]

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
  (atom : M.1.data.incidence.CAtom)

private abbrev presentation := actualSingleOOrbitPresentation M two supported permutation
private abbrev nativeData := (presentation M two supported permutation).markedNone.molecule.1.data
private def dataIso : MoleculeDataIso M.1.data (nativeData M two supported permutation) :=
  (presentation M two supported permutation).noneIso.dataIso
private abbrev root := (actualFNativePaperGeometry parameters ell).rooted M supported ⟨atom.1⟩
private abbrev boundary := M.1.section14RootBoundary
  (root M supported atom).uniqueRoot (root M supported atom).connected ⟨atom.1⟩
private abbrev rootLine := M.1.section14RootLine (root M supported atom).uniqueRoot

private def originalBranches : M.1.data.incidence.Definition73AtomBranchPresentation atom.1 :=
  (M.1.section14RootBoundaryPresentationEquiv
    (root M supported atom).uniqueRoot (root M supported atom).connected ⟨atom.1⟩ atom.1).symm
      ((boundary M supported atom).section14CanonicalPresentations atom.1)

private abbrev first := M.1.data.incidence.lineOfEdge
  (M.1.data.incidence.portEdge (originalBranches M supported atom).bottomFirst)
private abbrev second := M.1.data.incidence.lineOfEdge
  (M.1.data.incidence.portEdge (originalBranches M supported atom).bottomSecond)

private theorem different : first M supported atom ≠ second M supported atom := by
  let branches := originalBranches M supported atom
  let pair : M.1.data.incidence.BottomPortPair atom.1 :=
    ⟨branches.bottomFirst, branches.bottomSecond, branches.bottomFirst_ne_second, branches.bottomPortsAt_eq_pair⟩
  exact pair.lineOfPortEdge_ne M.1.wellFormed.linePathWellFormed

private abbrev coordinates (d : ℕ) := actualSingleCOrbitLineCoordinates M two supported permutation d
private abbrev branch {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :=
  actualSingleCOrbitWindowBranch (d := d) M atom (originalBranches M supported atom) positive tau

private theorem coordinates_preserving (d : ℕ) :
    MeasurePreserving (coordinates M two supported permutation d) :=
  isoLineCoordinates_preserving (dataIso M two supported permutation) d

private theorem coordinates_native_input {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    coordinates M two supported permutation d initial =
      actualSingleCNativeLineInput M two supported permutation initial := by
  change isoLineCoordinates (dataIso M two supported permutation) d initial =
    fun line : M.1.data.incidence.Line => (dataIso M two supported permutation).configurationEquiv d initial line.val
  exact isoLineCoordinates_input (dataIso M two supported permutation) initial

private theorem native_pair_read {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    actualSingleCNativeIncomingPair M two supported permutation atom initial =
      (coordinates M two supported permutation d initial (first M supported atom),
        coordinates M two supported permutation d initial (second M supported atom)) := by
  change (actualSingleCNativeLineInput M two supported permutation initial (first M supported atom),
    actualSingleCNativeLineInput M two supported permutation initial (second M supported atom)) = _
  exact congrArg (fun phases : Definition73LinePhaseConfiguration d M.1.data.incidence =>
    (phases (first M supported atom), phases (second M supported atom)))
      (coordinates_native_input M two supported permutation initial).symm

private theorem native_source_read {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ↔
      coordinates M two supported permutation d initial ∈ (branch M supported atom positive tau).source := by
  change realContact epsilon tau (actualSingleCNativeIncomingPair M two supported permutation atom initial) ↔ _
  have pair := native_pair_read M two supported permutation atom initial
  have contact := window_source_realContact positive (first M supported atom) (second M supported atom)
    (different M supported atom) tau (coordinates M two supported permutation d initial)
  exact (congrArg (realContact epsilon tau) pair).to_iff.trans contact.symm

private theorem native_root_read {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial =
      branch M supported atom positive tau (coordinates M two supported permutation d initial)
        (rootLine M supported atom) := by
  change Kinetic.freeTransport (tau.1 : ℝ)
    (definition73ActualTwoLineCollisionMap epsilon (first M supported atom) (second M supported atom)
      (actualSingleCNativeLineInput M two supported permutation initial) (rootLine M supported atom)) =
    Kinetic.freeTransport (tau.1 : ℝ)
      (definition73ActualTwoLineCollisionMap epsilon (first M supported atom) (second M supported atom)
        (coordinates M two supported permutation d initial) (rootLine M supported atom))
  exact congrArg (fun phases : Definition73LinePhaseConfiguration d M.1.data.incidence =>
    Kinetic.freeTransport (tau.1 : ℝ)
      (definition73ActualTwoLineCollisionMap epsilon (first M supported atom) (second M supported atom)
        phases (rootLine M supported atom)))
      (coordinates_native_input M two supported permutation initial).symm

private theorem tensor_read {d : ℕ} (g : PhasePoint d → ℝ)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    (∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val)) =
      ∏ line : M.1.data.incidence.Line, g (coordinates M two supported permutation d initial line) :=
  isoLineCoordinates_tensor (dataIso M two supported permutation) g initial

private theorem source_integral {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) :
    (∫ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount,
      (if actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ∧
        actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s then
        ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val) else 0)) =
      ∫ phases in (branch M supported atom positive tau).source,
        {phases | branch M supported atom positive tau phases (rootLine M supported atom) ∈ s}.indicator
          (fun phases => ∏ line : M.1.data.incidence.Line, g (phases line)) phases := by
  let chart := coordinates M two supported permutation d
  let original := branch (d := d) M supported atom positive tau
  let input := fun phases : Definition73LinePhaseConfiguration d M.1.data.incidence =>
    ∏ line : M.1.data.incidence.Line, g (phases line)
  let test : Set (Definition73LinePhaseConfiguration d M.1.data.incidence) :=
    {phases | original phases (rootLine M supported atom) ∈ s}
  let marked := fun phases : Definition73LinePhaseConfiguration d M.1.data.incidence =>
    if phases ∈ original.source ∧ phases ∈ test then input phases else 0
  have sourceMeasurable : MeasurableSet original.source :=
    window_source_measurable positive (first M supported atom) (second M supported atom) (different M supported atom) tau
  have reader (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
      (if actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ∧
        actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s then
        ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val) else 0) =
          marked (chart initial) := by
    have contact := native_source_read M two supported permutation atom positive tau initial
    have observed := native_root_read M two supported permutation atom positive tau initial
    have observation : actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s ↔
        chart initial ∈ test := (congrArg (fun phase => phase ∈ s) observed).to_iff
    exact conditional_read _ _ _ _ (and_congr contact observation)
      (tensor_read M two supported permutation g initial) _ _
  calc
    _ = ∫ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount,
        marked (chart initial) := integral_congr_ae (ae_of_all _ reader)
    _ = ∫ phases, marked phases :=
      (coordinates_preserving M two supported permutation d).integral_comp chart.measurableEmbedding marked
    _ = ∫ phases, original.source.indicator (test.indicator input) phases :=
      integral_congr_ae (ae_of_all _ fun phases => double_indicator_read original.source test input phases)
    _ = _ := integral_indicator sourceMeasurable

include atom in
/-- The literal original single-C permutation tensor row equals the same
actual paper row on physical phase volume, with its entire input retained. -/
theorem ae_actualF_singleC_tensorRow_eq_paperRow (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g =ᵐ[volume]
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g := by
  have hd0 : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  have orbit := actualSingleCOrbitTensorIntegral_signedPairing M two supported permutation atom
    (originalBranches M supported atom) hd0 positive tau g gMeasurable gIntegrable
  have paperL1 := actualFNativePaperRow_integrable (actualFNativePaperGeometry parameters ell) M
    hd0 positive tau g gMeasurable gIntegrable
  have factors := (dataIso M two supported permutation).associatedIntegralEpsilonFactor_eq d epsilon
  have rows : actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g =ᵐ[volume]
      actualSingleCOrbitTensorIntegral M two supported permutation atom (originalBranches M supported atom) positive tau g := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ paperL1 orbit.1
    intro s measurable _finite
    have paper := actualFNativePaperRow_singleC_setIntegral M two supported permutation atom one hd0
      positive tau g gMeasurable gIntegrable s measurable
    have source := source_integral M two supported permutation atom positive tau g s
    have tensor := orbit.2 s measurable
    refine paper.trans ((congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d M.1.data epsilon * value)
      source).trans ?_)
    have scalar := congrArg (fun factor : ℝ => factor *
      ∫ phases in (branch M supported atom positive tau).source,
        {phases | branch M supported atom positive tau phases (rootLine M supported atom) ∈ s}.indicator
          (fun phases => ∏ line : M.1.data.incidence.Line, g (phases line)) phases) factors
    exact scalar.symm.trans tensor.symm
  exact (ae_actualF_singleC_orbitTensorRow M two supported permutation atom
    (originalBranches M supported atom) one hd positive tau g).trans rows.symm

end
end Boltzmann.Main.Section14ActualSingleCReadback
