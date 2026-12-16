module

public import Boltzmann.HardSphere.Section14ActualSingleCWeight
public import Boltzmann.HardSphere.Section14ActualSingleCSignedBranch
public import Boltzmann.HardSphere.Section14ActualSingleOOrbit
public import Boltzmann.HardSphere.Section14ActualOneAtomGeometry
public import Boltzmann.Molecule.ActualCollisionOrientationInvariance

/-!
# The original single-C orbit row and its actual window branch

The original F component-root clause is transported through the same
none-presentation isomorphism. The actual reconstructed C branch pair
has the original genuine branch ordering or its swap; both give the same
physical collision on every original line. The native operator therefore
reads the local signed fibers of the actual incoming-window branch.

Only the discarded active source is sent through the collision branch.
Its two null images, and the original geometric flow's null-image law,
supply one output conull set before all whole density functions. The same
root/nonroot product chart and Fubini then read the actual permutation row,
with its original epsilon factor and tensor input unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleCOrbit

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological Definition317ActualGeometricDynamics
open Section14ActualSingleCSignedBranch
open scoped BigOperators NNReal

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

private abbrev presentation :=
  Section14ActualSingleOOrbit.actualSingleOOrbitPresentation M two supported permutation

private abbrev split := actualRealizedPairSplit two (presentation M two supported permutation).pair
private abbrev small := (presentation M two supported permutation).small
private abbrev marking := (presentation M two supported permutation).markedNone.previousLabels
private abbrev roots := actualRealizedPairSplit_hasPaperRoots two
  (presentation M two supported permutation).pair
private abbrev nativeM := definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit (split M two supported permutation)).retainedOwnerMolecule
    (small M two supported permutation)) (marking M two supported permutation) none
private abbrev nativeData := (presentation M two supported permutation).markedNone.molecule.1.data
private abbrev deleted := markedActualDeletion (split M two supported permutation)
  (small M two supported permutation) (marking M two supported permutation)
  (roots M two supported permutation) none
private abbrev bounds := markedActualComponentBounds (split M two supported permutation)
  (small M two supported permutation) (marking M two supported permutation)
  (roots M two supported permutation) none
private abbrev boundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (nativeM M two supported permutation) (deleted M two supported permutation)
  (bounds M two supported permutation) (nativeM M two supported permutation).molecule.labels.injective

private def dataIso : MoleculeDataIso M.1.data (nativeData M two supported permutation) :=
  (presentation M two supported permutation).noneIso.dataIso

private def sourceRoot : RootLine M.1.data.layers :=
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  ⟨M.1.section14RootLine uniqueRoot, M.1.section14RootLine_isRoot uniqueRoot⟩

private theorem source_connected (line : M.1.data.incidence.Line) :
    definition57ExactComponentOfLine M.1 (sourceRoot M).1 =
      definition57ExactComponentOfLine M.1 line := by
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  obtain ⟨other, otherRoot, read⟩ := M.2.1.2.2.2.1 (definition57ExactComponentOfLine M.1 line)
  have same := uniqueRoot.1.unique otherRoot (M.1.section14RootLine_isRoot uniqueRoot)
  simpa only [sourceRoot, same] using read

private def nativeRoot : (nativeData M two supported permutation).incidence.Line :=
  (dataIso M two supported permutation).incidenceIso.lineEquiv (sourceRoot M).1

private theorem native_connected (line : (nativeData M two supported permutation).incidence.Line) :
    definition57ExactComponentOfLine (nativeM M two supported permutation).molecule
        (nativeRoot M two supported permutation) =
      definition57ExactComponentOfLine (nativeM M two supported permutation).molecule line := by
  let iso := (dataIso M two supported permutation).incidenceIso
  change (nativeData M two supported permutation).incidence.moleculeComponentOfLine
      (iso.lineEndWellFormed M.1.wellFormed.lineEndWellFormed) (nativeRoot M two supported permutation) =
    (nativeData M two supported permutation).incidence.moleculeComponentOfLine
      (iso.lineEndWellFormed M.1.wellFormed.lineEndWellFormed) line
  have same := congrArg iso.moleculeComponentEquiv (source_connected M (iso.lineEquiv.symm line))
  simpa only [nativeRoot, definition57ExactComponentOfLine,
    iso.moleculeComponentEquiv_componentOfLine M.1.wellFormed.lineEndWellFormed,
    Equiv.apply_symm_apply] using same

private theorem native_one (one : M.1.data.incidence.atomCount = 1) :
    (nativeData M two supported permutation).incidence.atomCount = 1 := by
  have count := (Fintype.card_congr (dataIso M two supported permutation).incidenceIso.atomEquiv).symm
  have original : Fintype.card M.1.data.incidence.Atom = 1 := by simpa only [Identity.card] using one
  simpa only [Identity.card] using count.trans original

private def isoLineCoordinates {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (d : ℕ) :
    Configuration d target.incidence.lineCount ≃ᵐ Definition73LinePhaseConfiguration d source.incidence :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin target.incidence.lineCount => PhasePoint d)
    (iso.incidenceIso.lineEquiv.trans Identity.equivFin)).symm

private theorem isoLineCoordinates_apply {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ}
    (initial : Configuration d target.incidence.lineCount) (line : source.incidence.Line) :
    isoLineCoordinates iso d initial line = initial (Identity.equivFin (iso.incidenceIso.lineEquiv line)) := rfl

private theorem isoLineCoordinates_read {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ}
    (initial : Configuration d target.incidence.lineCount) (line : source.incidence.Line) :
    isoLineCoordinates iso d initial line = iso.configurationEquiv d initial line.val := by
  rw [iso.configurationEquiv_apply, iso.lineFinEquiv_apply]
  change initial (iso.incidenceIso.lineEquiv line).val =
    initial (iso.incidenceIso.lineEquiv (Identity.equivFin.symm (Identity.equivFin line))).val
  rw [Identity.equivFin.symm_apply_apply]

private theorem isoLineCoordinates_symm_apply {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ}
    (phases : Definition73LinePhaseConfiguration d source.incidence) (line : target.incidence.Line) :
    (isoLineCoordinates iso d).symm phases line.val = phases (iso.incidenceIso.lineEquiv.symm line) := by
  change (isoLineCoordinates iso d).symm phases (Identity.equivFin line) = _
  have read := isoLineCoordinates_apply iso
    ((isoLineCoordinates iso d).symm phases) (iso.incidenceIso.lineEquiv.symm line)
  simpa only [MeasurableEquiv.apply_symm_apply, Equiv.apply_symm_apply] using read.symm

private theorem iso_tensor_reindex {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ} (g : PhasePoint d → ℝ)
    (phases : Definition73LinePhaseConfiguration d source.incidence) :
    (∏ line : target.incidence.Line, g ((isoLineCoordinates iso d).symm phases line.val)) =
      ∏ line : source.incidence.Line, g (phases line) := by
  apply Fintype.prod_equiv iso.incidenceIso.lineEquiv.symm
  intro line
  rw [isoLineCoordinates_symm_apply]

private def uniqueRootPhaseCoordinates {data : MoleculeData}
    (root : RootLine data.layers) (unique : ∀ other : RootLine data.layers, other = root) (d : ℕ) :
    MoleculeRootConfiguration d data ≃ᵐ PhasePoint d where
  toEquiv :=
    { toFun := fun roots => roots root
      invFun := fun phase _ => phase
      left_inv := fun roots => by
        funext line
        rw [unique line]
      right_inv := fun _ => rfl }
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_id

private def isoPhaseNonrootCoordinates {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (root : RootLine target.layers)
    (unique : ∀ other : RootLine target.layers, other = root) (d : ℕ) :
    Definition73LinePhaseConfiguration d source.incidence ≃ᵐ PhasePoint d × MoleculeNonrootConfiguration d target :=
  ((isoLineCoordinates iso d).symm.trans
    (moleculeConfigurationSplitMeasurableEquiv d target (MoleculeDataIso.canonicalNormalizedLineLabeling target))).trans
      ((uniqueRootPhaseCoordinates root unique d).prodCongr
        (MeasurableEquiv.refl (MoleculeNonrootConfiguration d target)))

private theorem isoPhaseNonrootCoordinates_preserving {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (root : RootLine target.layers)
    (unique : ∀ other : RootLine target.layers, other = root) (d : ℕ)
    (coordinatesMP : MeasurePreserving (isoLineCoordinates iso d))
    (rootMP : MeasurePreserving (uniqueRootPhaseCoordinates root unique d)) :
    MeasurePreserving (isoPhaseNonrootCoordinates iso root unique d) volume (volume.prod volume) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d target)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d target)) := Measure.pi.sigmaFinite _
  exact (rootMP.prod (MeasurePreserving.id _)).comp
    ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d target
      (MoleculeDataIso.canonicalNormalizedLineLabeling target)).comp
        (coordinatesMP.symm (isoLineCoordinates iso d)))

private theorem isoPhaseNonrootCoordinates_symm_apply {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (root : RootLine target.layers)
    (unique : ∀ other : RootLine target.layers, other = root) {d : ℕ} (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d target) :
    (isoPhaseNonrootCoordinates iso root unique d).symm (phase, nonroot) =
      isoLineCoordinates iso d
        (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling target)
          ((fun _ => phase), nonroot)) := by
  change isoLineCoordinates iso d
      ((moleculeConfigurationSplitMeasurableEquiv d target
        (MoleculeDataIso.canonicalNormalizedLineLabeling target)).symm ((fun _ => phase), nonroot)) = _
  rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply]

private theorem isoPhaseNonrootCoordinates_root {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (root : RootLine target.layers)
    (unique : ∀ other : RootLine target.layers, other = root) {d : ℕ}
    (phases : Definition73LinePhaseConfiguration d source.incidence) :
    (isoPhaseNonrootCoordinates iso root unique d phases).1 = phases (iso.incidenceIso.lineEquiv.symm root.1) := by
  change (splitMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling target)
      ((isoLineCoordinates iso d).symm phases)).1 root = _
  rw [splitMoleculeConfiguration_root_apply]
  exact isoLineCoordinates_symm_apply iso phases root.1

/-- The full actual none input reindexed onto the original line carrier.
This is the original data isomorphism's target-to-source configuration map. -/
def actualSingleCOrbitLineCoordinates (d : ℕ) :
    Configuration d (nativeData M two supported permutation).incidence.lineCount ≃ᵐ
      Definition73LinePhaseConfiguration d M.1.data.incidence :=
  isoLineCoordinates (dataIso M two supported permutation) d

private theorem lineCoordinates_preserving (d : ℕ) :
    MeasurePreserving (actualSingleCOrbitLineCoordinates M two supported permutation d) := by
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Fin (nativeData M two supported permutation).incidence.lineCount => PhasePoint d)
    ((dataIso M two supported permutation).incidenceIso.lineEquiv.trans Identity.equivFin)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin (nativeData M two supported permutation).incidence.lineCount => PhasePoint d)
        ((dataIso M two supported permutation).incidenceIso.lineEquiv.trans Identity.equivFin))

private theorem lineCoordinates_read {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (line : M.1.data.incidence.Line) :
    actualSingleCOrbitLineCoordinates M two supported permutation d initial line =
      (dataIso M two supported permutation).configurationEquiv d initial line.val := by
  exact isoLineCoordinates_read (dataIso M two supported permutation) initial line

private theorem lineCoordinates_apply {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (line : M.1.data.incidence.Line) :
    actualSingleCOrbitLineCoordinates M two supported permutation d initial line =
      initial (Identity.equivFin ((dataIso M two supported permutation).incidenceIso.lineEquiv line)) :=
  isoLineCoordinates_apply (dataIso M two supported permutation) initial line

variable (atom : M.1.data.incidence.CAtom)
  (branches : M.1.data.incidence.Definition73AtomBranchPresentation atom.1)

private def nativeAtom : (nativeData M two supported permutation).incidence.CAtom :=
  ⟨(dataIso M two supported permutation).incidenceIso.atomEquiv atom.1,
    ((dataIso M two supported permutation).incidenceIso.atomKind_map atom.1).trans atom.2⟩
private abbrev sourceFirst := M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomFirst)
private abbrev sourceSecond := M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomSecond)

private theorem source_different : sourceFirst M atom branches ≠ sourceSecond M atom branches := by
  let pair : M.1.data.incidence.BottomPortPair atom.1 :=
    ⟨branches.bottomFirst, branches.bottomSecond, branches.bottomFirst_ne_second, branches.bottomPortsAt_eq_pair⟩
  exact pair.lineOfPortEdge_ne M.1.wellFormed.linePathWellFormed

/-- The same genuine incoming-window collision branch on ALL original
lines, with the original branch order and terminal physical free shear. -/
def actualSingleCOrbitWindowBranch {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    PartialEquiv (Definition73LinePhaseConfiguration d M.1.data.incidence)
      (Definition73LinePhaseConfiguration d M.1.data.incidence) :=
  actualSingleCWindowBranch positive (sourceFirst M atom branches) (sourceSecond M atom branches)
    (source_different M atom branches) tau

/-- The actual native C-contact event supplied by the full actual weight
producer, with its canonical reconstructed physical pair unchanged. -/
def actualSingleCOrbitIncomingContact {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) : Prop :=
  Section14ActualSingleCWeight.actualSingleCNativeIncomingContact
    (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
    (roots M two supported permutation) none (nativeAtom M two supported permutation atom) epsilon tau initial

private abbrev soleCluster :=
  let native := (nativeM M two supported permutation).molecule
  let pair := native.data.incidence.bottomPortPair native.wellFormed.atomsHaveTwoBottomPorts
    (nativeAtom M two supported permutation atom).1
  definition57ExactClusterOfLine native (native.data.incidence.lineOfEdge (native.data.incidence.portEdge pair.first))
private abbrev canonicalM := (boundary M two supported permutation).clusters.molecule
  (soleCluster M two supported permutation atom)
private abbrev realizes := (boundary M two supported permutation).clusters.realizes
  (soleCluster M two supported permutation atom)

private theorem atom_mem_cluster : nativeAtom M two supported permutation atom ∈
    definition57ExactClusterCAtoms (nativeM M two supported permutation).molecule
      (soleCluster M two supported permutation atom) := by
  let native := (nativeM M two supported permutation).molecule
  let a := nativeAtom M two supported permutation atom
  let pair := native.data.incidence.bottomPortPair native.wellFormed.atomsHaveTwoBottomPorts a.1
  apply (definition57_mem_exactClusterCAtoms_iff native _ a).mpr
  exact ⟨native.data.incidence.portEdge pair.first, .bottom,
    definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner native _ _ rfl,
    native.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩

private def canonicalAtom : (canonicalM M two supported permutation atom).data.incidence.CAtom :=
  (realizes M two supported permutation atom).cAtomEquiv.symm
    ⟨nativeAtom M two supported permutation atom, atom_mem_cluster M two supported permutation atom⟩
private abbrev canonicalBranches :=
  (canonicalM M two supported permutation atom).wellFormed.definition73AtomBranchPresentationFamily
    (canonicalAtom M two supported permutation atom).1
private abbrev canonicalFirst :=
  (canonicalM M two supported permutation atom).data.incidence.lineOfEdge
    ((canonicalM M two supported permutation atom).data.incidence.portEdge
      (canonicalBranches M two supported permutation atom).bottomFirst)
private abbrev canonicalSecond :=
  (canonicalM M two supported permutation atom).data.incidence.lineOfEdge
    ((canonicalM M two supported permutation atom).data.incidence.portEdge
      (canonicalBranches M two supported permutation atom).bottomSecond)
private abbrev nativeFirst : (nativeData M two supported permutation).incidence.Line :=
  ((realizes M two supported permutation atom).lineEquiv (canonicalFirst M two supported permutation atom)).1
private abbrev nativeSecond : (nativeData M two supported permutation).incidence.Line :=
  ((realizes M two supported permutation atom).lineEquiv (canonicalSecond M two supported permutation atom)).1
private abbrev transportedFirst := (dataIso M two supported permutation).incidenceIso.lineEquiv.symm
  (nativeFirst M two supported permutation atom)
private abbrev transportedSecond := (dataIso M two supported permutation).incidenceIso.lineEquiv.symm
  (nativeSecond M two supported permutation atom)

private theorem transported_different : transportedFirst M two supported permutation atom ≠
    transportedSecond M two supported permutation atom := by
  let C := canonicalM M two supported permutation atom
  let b := canonicalBranches M two supported permutation atom
  let pair : C.data.incidence.BottomPortPair (canonicalAtom M two supported permutation atom).1 :=
    ⟨b.bottomFirst, b.bottomSecond, b.bottomFirst_ne_second, b.bottomPortsAt_eq_pair⟩
  have distinct := pair.lineOfPortEdge_ne C.wellFormed.linePathWellFormed
  intro same
  apply distinct
  apply (realizes M two supported permutation atom).lineEquiv.injective
  apply Subtype.ext
  exact (dataIso M two supported permutation).incidenceIso.lineEquiv.symm.injective same

private theorem two_line_cover {raw : RawIncidence} (count : raw.lineCount = 2)
    (first second : raw.Line) (different : first ≠ second) (line : raw.Line) :
    line = first ∨ line = second := by
  have firstBound := first.val.isLt
  have secondBound := second.val.isLt
  have lineBound := line.val.isLt
  have differentVal : first.val.val ≠ second.val.val := by
    intro same
    exact different (congrArg Identity.mk (Fin.ext same))
  have either : line.val.val = first.val.val ∨ line.val.val = second.val.val := by omega
  exact either.elim (fun same => Or.inl (congrArg Identity.mk (Fin.ext same)))
    (fun same => Or.inr (congrArg Identity.mk (Fin.ext same)))

private theorem pair_lines_eq_or_swap (one : M.1.data.incidence.atomCount = 1) :
    (transportedFirst M two supported permutation atom = sourceFirst M atom branches ∧
      transportedSecond M two supported permutation atom = sourceSecond M atom branches) ∨
    (transportedFirst M two supported permutation atom = sourceSecond M atom branches ∧
      transportedSecond M two supported permutation atom = sourceFirst M atom branches) := by
  have count := Section14ActualOneAtomGeometry.actualF_oneAtom_lineCount M one
  have distinct := transported_different M two supported permutation atom
  rcases two_line_cover count _ _ (source_different M atom branches)
      (transportedFirst M two supported permutation atom) with first | first
  · rcases two_line_cover count _ _ (source_different M atom branches)
        (transportedSecond M two supported permutation atom) with second | second
    · exact (distinct (first.trans second.symm)).elim
    · exact Or.inl ⟨first, second⟩
  · rcases two_line_cover count _ _ (source_different M atom branches)
        (transportedSecond M two supported permutation atom) with second | second
    · exact Or.inr ⟨first, second⟩
    · exact (distinct (first.trans second.symm)).elim

private theorem native_pair_read {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    Section14ActualSingleCWeight.actualSingleCNativePair
      (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
      (roots M two supported permutation) none (nativeAtom M two supported permutation atom) initial =
      (actualSingleCOrbitLineCoordinates M two supported permutation d initial
          (transportedFirst M two supported permutation atom),
        actualSingleCOrbitLineCoordinates M two supported permutation d initial
          (transportedSecond M two supported permutation atom)) := by
  change (initial (nativeFirst M two supported permutation atom).val,
    initial (nativeSecond M two supported permutation atom).val) = _
  have read (line : (nativeData M two supported permutation).incidence.Line) :
      actualSingleCOrbitLineCoordinates M two supported permutation d initial
        ((dataIso M two supported permutation).incidenceIso.lineEquiv.symm line) = initial line.val := by
    rw [lineCoordinates_apply, Equiv.apply_symm_apply]
    rfl
  exact Prod.ext (read _).symm (read _).symm

private def contactWindow {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (pair : PhasePoint d × PhasePoint d) : Prop :=
  ∃ event : ℝ≥0, event ∈ Set.Ioo 0 tau.1 ∧
    (event : ℝ) ∈ definition73IncomingTimes (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2) ∧
      ‖pair.1.1 - pair.2.1 + (event : ℝ) • (pair.1.2 - pair.2.2)‖ = epsilon

private theorem contactWindow_swap {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (pair : PhasePoint d × PhasePoint d) : contactWindow epsilon tau (Prod.swap pair) ↔ contactWindow epsilon tau pair := by
  have positionSwap : pair.2.1 - pair.1.1 = -(pair.1.1 - pair.2.1) := by abel
  have velocitySwap : pair.2.2 - pair.1.2 = -(pair.1.2 - pair.2.2) := by abel
  unfold contactWindow
  simp only [Prod.fst_swap, Prod.snd_swap, positionSwap, velocitySwap,
    definition73IncomingTimes_neg_neg, smul_neg, ← neg_add, norm_neg]

private theorem window_source_contact {raw : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (first second : raw.Line) (different : first ≠ second)
    (tau : PositiveLayerWidth) (phases : Definition73LinePhaseConfiguration d raw) :
    phases ∈ (actualSingleCWindowBranch positive first second different tau).source ↔
      contactWindow epsilon tau (phases first, phases second) := by
  rw [actualSingleCWindowBranch_source]
  change ((phases first, phases second) ∈ definition73StrictIncomingContactDomain epsilon ∧
    definition73ActualCollisionContactTime epsilon (phases first, phases second) ∈ Set.Ioo 0 (tau.1 : ℝ)) ↔ _
  constructor
  · rintro ⟨member, window⟩
    let time := definition73ActualCollisionContactTime epsilon (phases first, phases second)
    let event : ℝ≥0 := ⟨time, window.1.le⟩
    have spec := definition73ActualCollisionContactTime_spec epsilon member
    refine ⟨event, ?_, spec.1, spec.2⟩
    exact ⟨by exact_mod_cast window.1, by exact_mod_cast window.2⟩
  · rintro ⟨event, window, incoming, radius⟩
    refine ⟨⟨(event : ℝ), incoming, radius⟩, ?_⟩
    rw [definition73ActualCollisionContactTime_eq_of_contact epsilon (phases first, phases second) incoming radius]
    exact ⟨by exact_mod_cast window.1, by exact_mod_cast window.2⟩

/-- The same actual native weight's contact is precisely membership in
the genuine original window source. The reconstructed pair may swap the
original branches; the produced swap keeps the same incoming time. -/
theorem actualSingleCOrbitWindow_source_iff_contact
    (one : M.1.data.incidence.atomCount = 1) {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    actualSingleCOrbitLineCoordinates M two supported permutation d initial ∈
        (actualSingleCOrbitWindowBranch M atom branches positive tau).source ↔
      actualSingleCOrbitIncomingContact M two supported permutation atom epsilon tau initial := by
  unfold actualSingleCOrbitWindowBranch
  rw [window_source_contact]
  change contactWindow epsilon tau
    (actualSingleCOrbitLineCoordinates M two supported permutation d initial (sourceFirst M atom branches),
      actualSingleCOrbitLineCoordinates M two supported permutation d initial (sourceSecond M atom branches)) ↔
    contactWindow epsilon tau
      (Section14ActualSingleCWeight.actualSingleCNativePair
        (split M two supported permutation) (small M two supported permutation)
        (marking M two supported permutation) (roots M two supported permutation) none
        (nativeAtom M two supported permutation atom) initial)
  rw [native_pair_read]
  rcases pair_lines_eq_or_swap M two supported permutation atom branches one with direct | swapped
  · rw [direct.1, direct.2]
  · rw [swapped.1, swapped.2]
    exact (contactWindow_swap epsilon tau _).symm

private theorem window_apply {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (phases : Definition73LinePhaseConfiguration d M.1.data.incidence)
    (line : M.1.data.incidence.Line) :
    actualSingleCOrbitWindowBranch M atom branches positive tau phases line =
      Kinetic.freeTransport (tau.1 : ℝ)
        (definition73ActualTwoLineCollisionMap epsilon (sourceFirst M atom branches)
          (sourceSecond M atom branches) phases line) := rfl

private abbrev nativeFlow {d : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    Configuration d (nativeData M two supported permutation).incidence.lineCount →
      Configuration d (nativeData M two supported permutation).incidence.lineCount := fun initial =>
  geometricTrajectory (deleted M two supported permutation) Identity.equivFin hd positive tau initial tau.1
private abbrev branchFlow {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    Configuration d (nativeData M two supported permutation).incidence.lineCount →
      Configuration d (nativeData M two supported permutation).incidence.lineCount :=
  fun initial : Configuration d (nativeData M two supported permutation).incidence.lineCount =>
    (actualSingleCOrbitLineCoordinates M two supported permutation d).symm
      (actualSingleCOrbitWindowBranch M atom branches positive tau
        (actualSingleCOrbitLineCoordinates M two supported permutation d initial))

private theorem ae_nativeFlow_branch (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount ∂volume,
      actualSingleCOrbitLineCoordinates M two supported permutation d initial ∈
          (actualSingleCOrbitWindowBranch M atom branches positive tau).source →
        nativeFlow M two supported permutation hd positive tau initial =
          branchFlow M two supported permutation atom branches positive tau initial := by
  have readers := Section14ActualSingleCWeight.ae_actualSingleC_nativeGeometricTrajectory
    (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
    (roots M two supported permutation) none (native_one M two supported permutation one)
    (nativeAtom M two supported permutation atom) (nativeRoot M two supported permutation)
    (native_connected M two supported permutation) hd positive tau
  filter_upwards [readers] with initial reader
  intro member
  have contact := (actualSingleCOrbitWindow_source_iff_contact M two supported permutation atom branches
    one positive tau initial).mp member
  obtain ⟨event, window, incoming, radius⟩ := contact
  let coordinates := actualSingleCOrbitLineCoordinates M two supported permutation d
  let phases := coordinates initial
  have pairRead := native_pair_read M two supported permutation atom initial
  have actualUpdate : definition73ActualCollisionMap epsilon
      (phases (transportedFirst M two supported permutation atom), phases (transportedSecond M two supported permutation atom)) =
      definition73SerialOutput .C epsilon ((event : ℝ),
        Section14ActualSingleCWeight.actualSingleCNativePair
          (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
          (roots M two supported permutation) none (nativeAtom M two supported permutation atom) initial) := by
    rw [← pairRead]
    exact definition73ActualCollisionMap_eq_serialOutput epsilon _ incoming radius
  have firstRead := reader event window incoming radius tau.1 le_rfl (canonicalFirst M two supported permutation atom)
  have secondRead := reader event window incoming radius tau.1 le_rfl (canonicalSecond M two supported permutation atom)
  have after : ¬ tau.1 ≤ event := not_le_of_gt window.2
  have canonDifferent : canonicalSecond M two supported permutation atom ≠ canonicalFirst M two supported permutation atom := by
    intro same
    apply transported_different M two supported permutation atom
    exact congrArg (fun line => (dataIso M two supported permutation).incidenceIso.lineEquiv.symm
      ((realizes M two supported permutation atom).lineEquiv line).1) same.symm
  change nativeFlow M two supported permutation hd positive tau initial
      (nativeFirst M two supported permutation atom).val =
    if tau.1 ≤ event then Kinetic.freeTransport (tau.1 : ℝ)
      (initial (nativeFirst M two supported permutation atom).val)
    else Kinetic.freeTransport (tau.1 : ℝ)
      (if canonicalFirst M two supported permutation atom = canonicalFirst M two supported permutation atom then
        (definition73SerialOutput .C epsilon ((event : ℝ),
          Section14ActualSingleCWeight.actualSingleCNativePair
            (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
            (roots M two supported permutation) none (nativeAtom M two supported permutation atom) initial)).1
      else (definition73SerialOutput .C epsilon ((event : ℝ),
          Section14ActualSingleCWeight.actualSingleCNativePair
            (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
            (roots M two supported permutation) none (nativeAtom M two supported permutation atom) initial)).2) at firstRead
  change nativeFlow M two supported permutation hd positive tau initial
      (nativeSecond M two supported permutation atom).val =
    if tau.1 ≤ event then Kinetic.freeTransport (tau.1 : ℝ)
      (initial (nativeSecond M two supported permutation atom).val)
    else Kinetic.freeTransport (tau.1 : ℝ)
      (if canonicalSecond M two supported permutation atom = canonicalFirst M two supported permutation atom then
        (definition73SerialOutput .C epsilon ((event : ℝ),
          Section14ActualSingleCWeight.actualSingleCNativePair
            (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
            (roots M two supported permutation) none (nativeAtom M two supported permutation atom) initial)).1
      else (definition73SerialOutput .C epsilon ((event : ℝ),
          Section14ActualSingleCWeight.actualSingleCNativePair
            (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
            (roots M two supported permutation) none (nativeAtom M two supported permutation atom) initial)).2) at secondRead
  rw [ite_eq_right after, ite_eq_left rfl] at firstRead
  rw [ite_eq_right after, ite_eq_right canonDifferent] at secondRead
  have originalCount := Section14ActualOneAtomGeometry.actualF_oneAtom_lineCount M one
  have readOriginal : coordinates (nativeFlow M two supported permutation hd positive tau initial) =
      fun line => Kinetic.freeTransport (tau.1 : ℝ)
        (definition73ActualTwoLineCollisionMap epsilon (transportedFirst M two supported permutation atom)
          (transportedSecond M two supported permutation atom) phases line) := by
    funext line
    rcases two_line_cover originalCount _ _ (transported_different M two supported permutation atom) line with first | second
    · rw [first]
      rw [lineCoordinates_apply, Equiv.apply_symm_apply]
      change nativeFlow M two supported permutation hd positive tau initial
        (nativeFirst M two supported permutation atom).val = _
      rw [firstRead]
      simp only [definition73ActualTwoLineCollisionMap, Function.update_self,
        Function.update_of_ne (transported_different M two supported permutation atom), actualUpdate]
    · rw [second]
      rw [lineCoordinates_apply, Equiv.apply_symm_apply]
      change nativeFlow M two supported permutation hd positive tau initial
        (nativeSecond M two supported permutation atom).val = _
      rw [secondRead]
      simp only [definition73ActualTwoLineCollisionMap, Function.update_self, actualUpdate]
  have sameMap : definition73ActualTwoLineCollisionMap epsilon
      (transportedFirst M two supported permutation atom) (transportedSecond M two supported permutation atom) phases =
      definition73ActualTwoLineCollisionMap epsilon (sourceFirst M atom branches) (sourceSecond M atom branches) phases := by
    rcases pair_lines_eq_or_swap M two supported permutation atom branches one with direct | swapped
    · rw [direct.1, direct.2]
    · rw [swapped.1, swapped.2]
      apply definition73ActualTwoLineCollisionMap_swap_of_mem epsilon _ _ (source_different M atom branches)
      exact member.1
  apply coordinates.injective
  rw [coordinates.apply_symm_apply, readOriginal, sameMap]
  funext line
  exact (window_apply M atom branches positive tau phases line).symm

private theorem fiber_reindex {X Y : Type*} (coordinates : X ≃ Y) (branch : Y → Y)
    (source : Set Y) (density : X → ℝ) (output : X) :
    localPhaseFiberSumReal (fun initial => coordinates.symm (branch (coordinates initial)))
        (coordinates ⁻¹' source) density output =
      localPhaseFiberSumReal branch source (fun initial => density (coordinates.symm initial))
        (coordinates output) := by
  have equivalent (initial : X) :
      (coordinates initial ∈ source ∧ coordinates.symm (branch (coordinates initial)) = output) ↔
      (coordinates initial ∈ source ∧ branch (coordinates initial) = coordinates output) := by
    constructor
    · rintro ⟨member, value⟩
      exact ⟨member, by simpa only [Equiv.apply_symm_apply] using congrArg coordinates value⟩
    · rintro ⟨member, value⟩
      exact ⟨member, by simpa only [Equiv.symm_apply_apply] using congrArg coordinates.symm value⟩
  let fibers := Equiv.subtypeEquiv coordinates
    (p := fun initial => coordinates initial ∈ source ∧ coordinates.symm (branch (coordinates initial)) = output)
    (q := fun initial => initial ∈ source ∧ branch initial = coordinates output) equivalent
  unfold localPhaseFiberSumReal
  calc
    (∑' initial : {initial // coordinates initial ∈ source ∧
        coordinates.symm (branch (coordinates initial)) = output}, density initial.1) =
        ∑' initial : {initial // coordinates initial ∈ source ∧
          coordinates.symm (branch (coordinates initial)) = output},
          density (coordinates.symm (coordinates initial.1)) := by
      apply tsum_congr
      intro initial
      exact (congrArg density (coordinates.symm_apply_apply initial.1)).symm
    _ = ∑' initial : {initial // initial ∈ source ∧ branch initial = coordinates output},
        density (coordinates.symm initial.1) :=
      fibers.tsum_eq (fun initial => density (coordinates.symm initial.val))

private theorem conjugated_image_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (coordinates : X ≃ᵐ Y) (mu : Measure X) (nu : Measure Y)
    (preserving : MeasurePreserving coordinates mu nu) (branch : Y → Y) (bad : Set X)
    (imageNull : nu (branch '' (coordinates '' bad)) = 0) :
    mu ((fun initial => coordinates.symm (branch (coordinates initial))) '' bad) = 0 := by
  have image : (fun initial => coordinates.symm (branch (coordinates initial))) '' bad =
      coordinates.symm '' (branch '' (coordinates '' bad)) := by
    rw [← Set.image_comp, ← Set.image_comp]
    rfl
  rw [image, coordinates.symm.image_eq_preimage_symm]
  exact preserving.quasiMeasurePreserving.preimage_null imageNull

private theorem ae_localFibers_eq_of_images_null {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (F G : X → X) (source : Set X)
    (FNull : mu (F '' {initial | initial ∈ source ∧ F initial ≠ G initial}) = 0)
    (GNull : mu (G '' {initial | initial ∈ source ∧ F initial ≠ G initial}) = 0) :
    ∀ᵐ output ∂mu, ∀ density : X → ℝ,
      localPhaseFiberSumReal F source density output = localPhaseFiberSumReal G source density output := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp FNull,
    measure_eq_zero_iff_ae_notMem.mp GNull] with output outsideF outsideG
  have equivalent (initial : X) :
      (initial ∈ source ∧ F initial = output) ↔ (initial ∈ source ∧ G initial = output) := by
    constructor
    · rintro ⟨member, value⟩
      have equality : F initial = G initial := by
        by_contra different
        exact outsideF ⟨initial, ⟨member, different⟩, value⟩
      exact ⟨member, equality.symm.trans value⟩
    · rintro ⟨member, value⟩
      have equality : F initial = G initial := by
        by_contra different
        exact outsideG ⟨initial, ⟨member, different⟩, value⟩
      exact ⟨member, equality.trans value⟩
  intro density
  exact (Equiv.subtypeEquivRight equivalent).tsum_eq (fun initial => density initial.1)

private theorem indicatorFiber_eq_local {X : Type*} (F : X → X) (source : Set X)
    (contact : X → Prop) (contactSource : ∀ initial, contact initial ↔ initial ∈ source)
    (density : X → ℝ) (output : X) :
    phaseFiberSumReal F (fun initial => definition57PropositionIndicator (contact initial) * density initial) output =
      localPhaseFiberSumReal F source density output := by
  let weight := fun initial => definition57PropositionIndicator (contact initial) * density initial
  have zero (initial : X) (outside : initial ∉ source) : weight initial = 0 := by
    have absent : ¬ contact initial := fun member => outside ((contactSource initial).mp member)
    dsimp only [weight]
    rw [(definition57PropositionIndicator_eq_zero_iff _).mpr absent, zero_mul]
  calc
    phaseFiberSumReal F weight output = localPhaseFiberSumReal F source weight output :=
      (localPhaseFiberSumReal_eq_full_of_supported F source weight zero output).symm
    _ = localPhaseFiberSumReal F source density output := by
      unfold localPhaseFiberSumReal
      apply tsum_congr
      intro initial
      dsimp only [weight]
      rw [(definition57PropositionIndicator_eq_one_iff _).mpr ((contactSource initial.1).mpr initial.2.1), one_mul]

private def nativeFlowBad {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    Set (Configuration d (nativeData M two supported permutation).incidence.lineCount) :=
  {initial | actualSingleCOrbitLineCoordinates M two supported permutation d initial ∈
      (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau).source ∧
    nativeFlow M two supported permutation hd positive tau initial ≠
      branchFlow (d := d) M two supported permutation atom branches positive tau initial}

private theorem nativeFlowBad_null (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    volume (nativeFlowBad M two supported permutation atom branches hd positive tau) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_nativeFlow_branch M two supported permutation atom branches one hd positive tau]
    with initial reader
  exact fun member => member.2 (reader member.1)

private theorem nativeFlowBad_image_native_null (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    volume (nativeFlow M two supported permutation hd positive tau ''
      nativeFlowBad M two supported permutation atom branches hd positive tau) = 0 :=
  volume_image_alexanderModifiedFlow_of_null hd positive
    (allOGeometricGoverning (deleted M two supported permutation) Identity.equivFin tau) tau.1
    (nativeFlowBad_null M two supported permutation atom branches one hd positive tau)

private theorem nativeFlowBad_coordinates_null (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    volume (actualSingleCOrbitLineCoordinates M two supported permutation d ''
      nativeFlowBad M two supported permutation atom branches hd positive tau) = 0 := by
  let coordinates := actualSingleCOrbitLineCoordinates M two supported permutation d
  rw [coordinates.image_eq_preimage_symm]
  exact ((lineCoordinates_preserving M two supported permutation d).symm coordinates).quasiMeasurePreserving.preimage_null
    (nativeFlowBad_null M two supported permutation atom branches one hd positive tau)

private theorem nativeFlowBad_coordinates_active {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    actualSingleCOrbitLineCoordinates M two supported permutation d ''
        nativeFlowBad M two supported permutation atom branches hd positive tau ⊆
      (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau).source := by
  rintro _ ⟨initial, member, rfl⟩
  exact member.1

private theorem nativeFlowBad_image_branch_null (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    volume (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau ''
      (actualSingleCOrbitLineCoordinates M two supported permutation d ''
        nativeFlowBad M two supported permutation atom branches hd positive tau)) = 0 :=
  volume_actualSingleCWindowBranch_image_null (by omega) positive _ _ (source_different M atom branches)
    tau _ (nativeFlowBad_coordinates_null M two supported permutation atom branches one hd positive tau)
    (nativeFlowBad_coordinates_active M two supported permutation atom branches hd positive tau)

private theorem nativeFlowBad_image_conjugated_null (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    volume (branchFlow (d := d) M two supported permutation atom branches positive tau ''
      nativeFlowBad M two supported permutation atom branches hd positive tau) = 0 :=
  conjugated_image_null (actualSingleCOrbitLineCoordinates M two supported permutation d) volume volume
    (lineCoordinates_preserving M two supported permutation d)
    (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau)
    (nativeFlowBad M two supported permutation atom branches hd positive tau)
    (nativeFlowBad_image_branch_null M two supported permutation atom branches one hd positive tau)

private theorem ae_nativeFlow_localFibers (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (nativeData M two supported permutation).incidence.lineCount ∂volume,
      ∀ density : Configuration d (nativeData M two supported permutation).incidence.lineCount → ℝ,
        localPhaseFiberSumReal (nativeFlow M two supported permutation hd positive tau)
          ((actualSingleCOrbitLineCoordinates M two supported permutation d) ⁻¹'
            (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau).source) density output =
        localPhaseFiberSumReal (branchFlow (d := d) M two supported permutation atom branches positive tau)
          ((actualSingleCOrbitLineCoordinates M two supported permutation d) ⁻¹'
            (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau).source) density output :=
  ae_localFibers_eq_of_images_null volume (nativeFlow M two supported permutation hd positive tau)
    (branchFlow (d := d) M two supported permutation atom branches positive tau)
    ((actualSingleCOrbitLineCoordinates M two supported permutation d) ⁻¹'
      (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau).source)
    (nativeFlowBad_image_native_null M two supported permutation atom branches one hd positive tau)
    (nativeFlowBad_image_conjugated_null M two supported permutation atom branches one hd positive tau)

/-- The original actual none operator has precisely the signed local
fibers of the genuine C-window branch. Only the active discarded source
needs collision null images; one output conull set precedes all densities. -/
theorem ae_actualF_singleC_orbitNativeOperator (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (nativeData M two supported permutation).incidence.lineCount ∂volume,
      ∀ density : Configuration d (nativeData M two supported permutation).incidence.lineCount → ℝ,
        markedActualNativeLocalOperator (split M two supported permutation) (small M two supported permutation)
          (marking M two supported permutation) (roots M two supported permutation) hd positive tau none density output =
        localPhaseFiberSumReal (actualSingleCOrbitWindowBranch M atom branches positive tau)
          (actualSingleCOrbitWindowBranch M atom branches positive tau).source
          (fun initial => density ((actualSingleCOrbitLineCoordinates M two supported permutation d).symm initial))
          (actualSingleCOrbitLineCoordinates M two supported permutation d output) := by
  let coordinates := actualSingleCOrbitLineCoordinates M two supported permutation d
  let branch := actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau
  let F : Configuration d (nativeData M two supported permutation).incidence.lineCount →
      Configuration d (nativeData M two supported permutation).incidence.lineCount :=
    nativeFlow M two supported permutation hd positive tau
  let G : Configuration d (nativeData M two supported permutation).incidence.lineCount →
      Configuration d (nativeData M two supported permutation).incidence.lineCount :=
    branchFlow (d := d) M two supported permutation atom branches positive tau
  let source := coordinates ⁻¹' branch.source
  have flows := ae_nativeFlow_localFibers M two supported permutation atom branches one hd positive tau
  have native := Section14ActualSingleCWeight.ae_actualSingleC_nativeOperator
    (split M two supported permutation) (small M two supported permutation) (marking M two supported permutation)
    (roots M two supported permutation) none (native_one M two supported permutation one)
    (nativeAtom M two supported permutation atom) (nativeRoot M two supported permutation)
    (native_connected M two supported permutation) hd positive tau
  filter_upwards [native, flows] with output nativeRead flowRead
  intro density
  calc
    markedActualNativeLocalOperator (split M two supported permutation) (small M two supported permutation)
        (marking M two supported permutation) (roots M two supported permutation) hd positive tau none density output =
        phaseFiberSumReal F (fun initial => definition57PropositionIndicator
          (actualSingleCOrbitIncomingContact M two supported permutation atom epsilon tau initial) * density initial)
          output := nativeRead density
    _ = localPhaseFiberSumReal F source density output := indicatorFiber_eq_local F source
      (actualSingleCOrbitIncomingContact M two supported permutation atom epsilon tau)
      (fun initial => (actualSingleCOrbitWindow_source_iff_contact M two supported permutation atom branches
        one positive tau initial).symm) density output
    _ = localPhaseFiberSumReal G source density output := flowRead density
    _ = localPhaseFiberSumReal branch branch.source (fun initial => density (coordinates.symm initial))
        (coordinates output) := fiber_reindex coordinates.toEquiv branch branch.source density output

private theorem native_root_phase_measurePreserving (d : ℕ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      fun _ : RootLine (nativeData M two supported permutation).layers => phase) := by
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  letI : Unique (RootLine M.1.data.layers) :=
    { default := sourceRoot M
      uniq := fun root => Subtype.ext (uniqueRoot.1.unique root.2 (sourceRoot M).2) }
  let equiv := (dataIso M two supported permutation).rootLineEquiv
  letI : Unique (RootLine (nativeData M two supported permutation).layers) :=
    { default := equiv default
      uniq := fun root => equiv.symm.injective (Subsingleton.elim _ _) }
  letI : Fintype (RootLine (nativeData M two supported permutation).layers) := Subtype.fintype _
  have preserving := (volume_preserving_funUnique
    (RootLine (nativeData M two supported permutation).layers) (PhasePoint d)).symm
      (MeasurableEquiv.funUnique (RootLine (nativeData M two supported permutation).layers) (PhasePoint d))
  have fintypeSame : (Unique.fintype : Fintype (RootLine (nativeData M two supported permutation).layers)) =
      Subtype.fintype _ := Subsingleton.elim _ _
  rw [fintypeSame] at preserving
  exact preserving

private def nativeOperatorLaw {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (output : Configuration d (nativeData M two supported permutation).incidence.lineCount) : Prop :=
  ∀ density : Configuration d (nativeData M two supported permutation).incidence.lineCount → ℝ,
    markedActualNativeLocalOperator (split M two supported permutation) (small M two supported permutation)
        (marking M two supported permutation) (roots M two supported permutation) hd positive tau none density output =
      localPhaseFiberSumReal (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau)
        (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau).source
        (fun initial => density ((actualSingleCOrbitLineCoordinates M two supported permutation d).symm initial))
        (actualSingleCOrbitLineCoordinates M two supported permutation d output)

private theorem ae_nativeOperator_jointCoordinates (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ coordinates : MoleculeRootConfiguration d (nativeData M two supported permutation) ×
        MoleculeNonrootConfiguration d (nativeData M two supported permutation) ∂volume.prod volume,
      nativeOperatorLaw M two supported permutation atom branches hd positive tau
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation)) coordinates) := by
  let data := nativeData M two supported permutation
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling data
  let chart := moleculeConfigurationSplitMeasurableEquiv d data labels
  have native : ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      nativeOperatorLaw M two supported permutation atom branches hd positive tau output :=
    ae_actualF_singleC_orbitNativeOperator M two supported permutation atom branches one hd positive tau
  have joint := ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d data labels).symm chart).quasiMeasurePreserving.ae native
  simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using joint

private theorem ae_nativeOperator_rootSections (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ roots : MoleculeRootConfiguration d (nativeData M two supported permutation) ∂volume,
      ∀ᵐ nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation) ∂volume,
        nativeOperatorLaw M two supported permutation atom branches hd positive tau
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
            (roots, nonroot)) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d (nativeData M two supported permutation))) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d (nativeData M two supported permutation))) :=
    Measure.pi.sigmaFinite _
  exact Measure.ae_ae_of_ae_prod (ae_nativeOperator_jointCoordinates M two supported permutation atom branches one hd positive tau)

private theorem ae_nativeOperator_phaseSections (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      ∀ᵐ nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation) ∂volume,
        nativeOperatorLaw M two supported permutation atom branches hd positive tau
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
            ((fun _ => phase), nonroot)) :=
  (native_root_phase_measurePreserving M two supported permutation d).quasiMeasurePreserving.ae
    (ae_nativeOperator_rootSections M two supported permutation atom branches one hd positive tau)

/-- The literal original orbit branch marginal, with its SAME none
epsilon factor, nonroot variables and whole original line product. -/
def actualSingleCOrbitTensorIntegral {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let data := (presentation M two supported permutation).markedNone.molecule.1.data
  let branch := actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau
  associatedIntegralEpsilonFactor d data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d data,
      localPhaseFiberSumReal branch branch.source
        (fun initial => ∏ line : M.1.data.incidence.Line, g (initial line))
        (actualSingleCOrbitLineCoordinates M two supported permutation d
          (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling data)
            ((fun _ => phase), nonroot)))

private def presentedNativeTensorRow
    {Q : Finset ℕ} {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda} (presented : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let split := actualRealizedPairSplit two presented.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presented.pair
  associatedIntegralEpsilonFactor d presented.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presented.markedNone.molecule.1.data,
      markedActualNativeLocalOperator split presented.small presented.markedNone.previousLabels
        roots hd positive tau none
        (fun initial => ∏ line : presented.markedNone.molecule.1.data.incidence.Line, g (initial line.val))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling presented.markedNone.molecule.1.data)
          ((fun _ => phase), nonroot))

private theorem tensorRow_presented {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase =
      presentedNativeTensorRow (presentation M two supported permutation) hd positive tau g phase := by
  unfold actualSingleOrbitTensorRow
  conv_lhs =>
    arg 1
    change presentation M two supported permutation
  generalize presentation M two supported permutation = presented
  rfl

private theorem tensorRow_formula {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase =
      associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation),
          markedActualNativeLocalOperator (split M two supported permutation)
            (small M two supported permutation) (marking M two supported permutation)
            (roots M two supported permutation) hd positive tau none
            (fun initial => ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val))
            (assembleMoleculeConfiguration
              (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
              ((fun _ => phase), nonroot)) := by
  rw [tensorRow_presented]
  rfl

private theorem iso_localFiber_tensor_reindex {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ} (g : PhasePoint d → ℝ)
    (branch : Definition73LinePhaseConfiguration d source.incidence →
      Definition73LinePhaseConfiguration d source.incidence)
    (active : Set (Definition73LinePhaseConfiguration d source.incidence))
    (output : Definition73LinePhaseConfiguration d source.incidence) :
    localPhaseFiberSumReal branch active
        (fun initial => ∏ line : target.incidence.Line, g ((isoLineCoordinates iso d).symm initial line.val)) output =
      localPhaseFiberSumReal branch active
        (fun initial => ∏ line : source.incidence.Line, g (initial line)) output := by
  unfold localPhaseFiberSumReal
  apply tsum_congr
  intro initial
  exact iso_tensor_reindex iso g initial.1

private def nativeTensorPoint {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation)) : ℝ :=
  markedActualNativeLocalOperator (split M two supported permutation)
    (small M two supported permutation) (marking M two supported permutation)
    (roots M two supported permutation) hd positive tau none
    (fun initial : Configuration d (nativeData M two supported permutation).incidence.lineCount =>
      ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val))
    (assembleMoleculeConfiguration
      (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
      ((fun _ => phase), nonroot))

private def branchTensorPoint {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation)) : ℝ :=
  localPhaseFiberSumReal (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau)
    (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau).source
    (fun initial => ∏ line : M.1.data.incidence.Line, g (initial line))
    (actualSingleCOrbitLineCoordinates M two supported permutation d
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
        ((fun _ => phase), nonroot)))

private theorem nativeTensorPoint_eq_branchTensorPoint {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation))
    (law : nativeOperatorLaw M two supported permutation atom branches hd positive tau
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
        ((fun _ => phase), nonroot))) :
    nativeTensorPoint M two supported permutation hd positive tau g phase nonroot =
      branchTensorPoint M two supported permutation atom branches positive tau g phase nonroot := by
  have value := law (fun initial =>
    ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val))
  exact value.trans (iso_localFiber_tensor_reindex (dataIso M two supported permutation) g
    (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau)
    (actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau).source
    (actualSingleCOrbitLineCoordinates M two supported permutation d
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
        ((fun _ => phase), nonroot))))

private theorem ae_nativeTensorPoint_eq_branchTensorPoint (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      ∀ᵐ nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation) ∂volume,
        nativeTensorPoint M two supported permutation hd positive tau g phase nonroot =
          branchTensorPoint M two supported permutation atom branches positive tau g phase nonroot := by
  filter_upwards [ae_nativeOperator_phaseSections M two supported permutation atom branches one hd positive tau]
    with phase sectionLaw
  filter_upwards [sectionLaw] with nonroot law
  exact nativeTensorPoint_eq_branchTensorPoint M two supported permutation atom branches hd positive tau g phase nonroot law

private theorem ae_marginal_of_ae_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) (nu : Measure Y) (factor : ℝ) (F G : X → Y → ℝ)
    (sections : ∀ᵐ x ∂mu, ∀ᵐ y ∂nu, F x y = G x y) :
    (fun x => factor * ∫ y, F x y ∂nu) =ᵐ[mu] (fun x => factor * ∫ y, G x y ∂nu) := by
  filter_upwards [sections] with x sectionLaw
  exact congrArg (fun value : ℝ => factor * value) (integral_congr_ae sectionLaw)

private theorem tensorRow_marginal {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase =
      associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation),
          nativeTensorPoint M two supported permutation hd positive tau g phase nonroot :=
  (tensorRow_formula M two supported permutation hd positive tau g phase).trans (by rfl)

private theorem branchTensorIntegral_marginal {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleCOrbitTensorIntegral M two supported permutation atom branches positive tau g phase =
      associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation),
          branchTensorPoint M two supported permutation atom branches positive tau g phase nonroot := by
  rfl

/-- The same actual permutation tensor row has its genuine signed C
branch marginal on phase volume. The native output law passes through
the original root/nonroot chart and Fubini before the physical root is
read; no ambient AE equality is evaluated on a prescribed root fiber. -/
theorem ae_actualF_singleC_orbitTensorRow (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g =ᵐ[volume]
      actualSingleCOrbitTensorIntegral M two supported permutation atom branches positive tau g := by
  have points := ae_nativeTensorPoint_eq_branchTensorPoint M two supported permutation atom branches one hd positive tau g
  have marginals := ae_marginal_of_ae_sections volume volume
    (associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon)
    (nativeTensorPoint M two supported permutation hd positive tau g)
    (branchTensorPoint M two supported permutation atom branches positive tau g) points
  filter_upwards [marginals] with phase marginalLaw
  exact (tensorRow_marginal M two supported permutation hd positive tau g phase).trans
    (marginalLaw.trans (branchTensorIntegral_marginal M two supported permutation atom branches positive tau g phase).symm)

private def nativeRootLine : RootLine (nativeData M two supported permutation).layers :=
  (dataIso M two supported permutation).rootLineEquiv (sourceRoot M)

private theorem nativeRootLine_unique (root : RootLine (nativeData M two supported permutation).layers) :
    root = nativeRootLine M two supported permutation := by
  let iso := (dataIso M two supported permutation).rootLineEquiv
  apply iso.symm.injective
  change iso.symm root = iso.symm (iso (sourceRoot M))
  rw [iso.symm_apply_apply]
  apply Subtype.ext
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  exact uniqueRoot.1.unique (iso.symm root).2 (sourceRoot M).2

private def rootPhaseCoordinates (d : ℕ) :
    MoleculeRootConfiguration d (nativeData M two supported permutation) ≃ᵐ PhasePoint d :=
  uniqueRootPhaseCoordinates (nativeRootLine M two supported permutation)
    (nativeRootLine_unique M two supported permutation) d

private theorem rootPhaseCoordinates_preserving (d : ℕ) :
    MeasurePreserving (rootPhaseCoordinates M two supported permutation d) := by
  exact (native_root_phase_measurePreserving M two supported permutation d).symm
    (rootPhaseCoordinates M two supported permutation d).symm

private def phaseNonrootCoordinates (d : ℕ) :
    Definition73LinePhaseConfiguration d M.1.data.incidence ≃ᵐ
      PhasePoint d × MoleculeNonrootConfiguration d (nativeData M two supported permutation) :=
  isoPhaseNonrootCoordinates (dataIso M two supported permutation)
    (nativeRootLine M two supported permutation) (nativeRootLine_unique M two supported permutation) d

private theorem phaseNonrootCoordinates_preserving (d : ℕ) :
    MeasurePreserving (phaseNonrootCoordinates M two supported permutation d)
      volume (volume.prod volume) := by
  exact isoPhaseNonrootCoordinates_preserving (dataIso M two supported permutation)
    (nativeRootLine M two supported permutation) (nativeRootLine_unique M two supported permutation) d
    (lineCoordinates_preserving M two supported permutation d)
    (rootPhaseCoordinates_preserving M two supported permutation d)

private theorem phaseNonrootCoordinates_symm_apply {d : ℕ} (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation)) :
    (phaseNonrootCoordinates M two supported permutation d).symm (phase, nonroot) =
      actualSingleCOrbitLineCoordinates M two supported permutation d
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
          ((fun _ => phase), nonroot)) := by
  exact isoPhaseNonrootCoordinates_symm_apply (dataIso M two supported permutation)
    (nativeRootLine M two supported permutation) (nativeRootLine_unique M two supported permutation) phase nonroot

private theorem phaseNonrootCoordinates_root {d : ℕ}
    (phases : Definition73LinePhaseConfiguration d M.1.data.incidence) :
    (phaseNonrootCoordinates M two supported permutation d phases).1 = phases (sourceRoot M).1 := by
  unfold phaseNonrootCoordinates
  rw [isoPhaseNonrootCoordinates_root]
  change phases ((dataIso M two supported permutation).incidenceIso.lineEquiv.symm
    ((dataIso M two supported permutation).incidenceIso.lineEquiv (sourceRoot M).1)) = _
  rw [Equiv.symm_apply_apply]

private theorem tensorIntegral_read {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleCOrbitTensorIntegral M two supported permutation atom branches positive tau g phase =
      associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation),
          localPhaseFiberSumReal (actualSingleCOrbitWindowBranch M atom branches positive tau)
            (actualSingleCOrbitWindowBranch M atom branches positive tau).source
            (fun initial => ∏ line : M.1.data.incidence.Line, g (initial line))
            ((phaseNonrootCoordinates M two supported permutation d).symm (phase, nonroot)) := by
  simp only [phaseNonrootCoordinates_symm_apply]
  rfl

private theorem phase_set_marginal {X Y Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    (chart : Z ≃ᵐ X × Y) (preserving : MeasurePreserving chart volume (volume.prod volume))
    (F : Z → ℝ) (inputL1 : Integrable F volume) (s : Set X) (measurable : MeasurableSet s) :
    (∫ x in s, ∫ y, F (chart.symm (x, y))) =
      ∫ z, if (chart z).1 ∈ s then F z else 0 := by
  let marked := (fun z => (chart z).1) ⁻¹' s
  have markedMeasurable : MeasurableSet marked :=
    measurable.preimage (measurable_fst.comp chart.measurable)
  have joint : Integrable (fun point : X × Y => marked.indicator F (chart.symm point)) (volume.prod volume) :=
    (preserving.symm chart).integrable_comp_of_integrable (inputL1.indicator markedMeasurable)
  have pointwise (point : X × Y) : marked.indicator F (chart.symm point) =
      s.indicator (fun x => F (chart.symm (x, point.2))) point.1 := by
    simp only [Set.indicator, marked, Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
  have law := (integral_integral (f := fun x y => marked.indicator F (chart.symm (x, y))) joint).trans
    ((preserving.symm chart).integral_comp chart.symm.measurableEmbedding (marked.indicator F))
  simp only [pointwise, integral_integral_indicator _ measurable] at law
  exact law

/-- The genuine signed orbit marginal is L1 on its original root phase
volume. Its pairing with every measurable root set is the SAME none
epsilon factor times the original window branch's whole source product;
the branch reads the original root line after the true collision scatter. -/
theorem actualSingleCOrbitTensorIntegral_signedPairing {d : ℕ} (hd : 0 < d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable (actualSingleCOrbitTensorIntegral M two supported permutation atom branches positive tau g) volume ∧
      ∀ s : Set (PhasePoint d), MeasurableSet s →
        (∫ phase in s, actualSingleCOrbitTensorIntegral M two supported permutation atom branches positive tau g phase) =
          associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
            ∫ initial in (actualSingleCOrbitWindowBranch M atom branches positive tau).source,
              {initial | actualSingleCOrbitWindowBranch M atom branches positive tau initial (sourceRoot M).1 ∈ s}.indicator
                (fun phases => ∏ line : M.1.data.incidence.Line, g (phases line)) initial := by
  let branch := actualSingleCOrbitWindowBranch (d := d) M atom branches positive tau
  let input := fun phases : Definition73LinePhaseConfiguration d M.1.data.incidence =>
    ∏ line : M.1.data.incidence.Line, g (phases line)
  let density := localPhaseFiberSumReal branch branch.source input
  let chart := phaseNonrootCoordinates M two supported permutation d
  let factor := associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d (nativeData M two supported permutation))) :=
    Measure.pi.sigmaFinite _
  have pairing := actualSingleCWindowBranch_signedPairing hd positive (sourceFirst M atom branches)
    (sourceSecond M atom branches) (source_different M atom branches) tau g gMeasurable gIntegrable
  have densityL1 : Integrable density volume := pairing.1
  have jointL1 : Integrable (fun point => density (chart.symm point)) (volume.prod volume) :=
    ((phaseNonrootCoordinates_preserving M two supported permutation d).symm chart).integrable_comp_of_integrable densityL1
  have marginalL1 : Integrable (fun phase => ∫ nonroot, density (chart.symm (phase, nonroot))) volume :=
    jointL1.integral_prod_left
  have tensorRead (phase : PhasePoint d) :
      actualSingleCOrbitTensorIntegral M two supported permutation atom branches positive tau g phase =
        factor * ∫ nonroot, density (chart.symm (phase, nonroot)) :=
    tensorIntegral_read M two supported permutation atom branches positive tau g phase
  constructor
  · exact (marginalL1.const_mul factor).congr (ae_of_all _ fun phase => (tensorRead phase).symm)
  intro s sMeasurable
  let test := (fun phases : Definition73LinePhaseConfiguration d M.1.data.incidence => phases (sourceRoot M).1) ⁻¹' s
  have testMeasurable : MeasurableSet test := sMeasurable.preimage (measurable_pi_apply _)
  have marked (phases : Definition73LinePhaseConfiguration d M.1.data.incidence) :
      (if (chart phases).1 ∈ s then density phases else 0) = test.indicator density phases := by
    rw [phaseNonrootCoordinates_root]
    rfl
  calc
    (∫ phase in s, actualSingleCOrbitTensorIntegral M two supported permutation atom branches positive tau g phase) =
        ∫ phase in s, factor * ∫ nonroot, density (chart.symm (phase, nonroot)) :=
      integral_congr_ae (ae_of_all _ tensorRead)
    _ = factor * ∫ phase in s, ∫ nonroot, density (chart.symm (phase, nonroot)) := integral_const_mul _ _
    _ = factor * ∫ phases, if (chart phases).1 ∈ s then density phases else 0 :=
      congrArg (fun value : ℝ => factor * value)
        (phase_set_marginal chart (phaseNonrootCoordinates_preserving M two supported permutation d)
          density densityL1 s sMeasurable)
    _ = factor * ∫ phases, test.indicator density phases := by simp_rw [marked]
    _ = factor * ∫ phases in test, density phases := by rw [integral_indicator testMeasurable]
    _ = factor * ∫ initial in branch.source, (branch ⁻¹' test).indicator input initial :=
      congrArg (fun value : ℝ => factor * value) (pairing.2 test testMeasurable)
    _ = _ := rfl

end
end Boltzmann.HardSphere.Section14ActualSingleCOrbit
