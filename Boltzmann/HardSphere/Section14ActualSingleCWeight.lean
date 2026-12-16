module

public import Boltzmann.HardSphere.Section14ActualSingleCBody
public import Boltzmann.HardSphere.Section5MarkedActualNativeLocal
public import Boltzmann.HardSphere.Section5MarkedActualGeometricProduct
public import Boltzmann.Molecule.ODeletionAtomLineTransport
public import Boltzmann.HardSphere.AlexanderModifiedNullImages

/-!
# The actual single-C native weight and its active scattering trajectory

The sole original C atom is read through the actual canonical deleted
cluster, with its actual line and particle-label reconstruction. Original
component connectivity excludes spectators and makes the actual terminal
AL-prime carrier empty. Whole physical BODY and geometric-history laws are
transported through the original product coordinates; Fubini supplies a
good complementary input before locality reads the native zero complement.

On that same native input conull set, the positive signed weight is the
strict incoming contact indicator and the genuine geometric trajectory
has the original C serial output on every reconstructed line. The signed
operator retains its same geometric fibers and the whole density. This is
the single-C predecessor of the actual I3 retained-row readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleCWeight

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) H)
private abbrev localM (part : Part split small H) :=
  definition514ActualComponentOneLayerMolecule (retained split small) H part
private abbrev boundary (part : Part split small H) :=
  definition57ExactCanonicalCarrierBoundary_of_labels (localM split small H part)
    (markedActualDeletion split small H roots part) (markedActualComponentBounds split small H roots part)
    (localM split small H part).molecule.labels.injective
private abbrev index (part : Part split small H) :=
  definition57ExactPaperOAtomIndexing_of_forest (localM split small H part)
    ((definition514ActualComponentRestriction (retained split small) H part).deletedClusterGraph_isForest_of_source
      (retained split small).2.1.2.2.2.2.2)
private abbrev chart (part : Part split small H) (d : ℕ) :=
  canonicalProductCoordinates (localM split small H part)
    (markedActualComponentBounds split small H roots part) d

private abbrev soleCluster (part : Part split small H)
    (atom : (localM split small H part).molecule.data.incidence.CAtom) :=
  let M := (localM split small H part).molecule
  let pair := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1
  definition57ExactClusterOfLine M (M.data.incidence.lineOfEdge (M.data.incidence.portEdge pair.first))

private abbrev canonicalM (part : Part split small H)
    (atom : (localM split small H part).molecule.data.incidence.CAtom) :=
  (boundary split small H roots part).clusters.molecule (soleCluster split small H part atom)
private abbrev realizes (part : Part split small H)
    (atom : (localM split small H part).molecule.data.incidence.CAtom) :=
  (boundary split small H roots part).clusters.realizes (soleCluster split small H part atom)

private theorem atom_mem_soleCluster (part : Part split small H)
    (atom : (localM split small H part).molecule.data.incidence.CAtom) :
    atom ∈ definition57ExactClusterCAtoms (localM split small H part).molecule
      (soleCluster split small H part atom) := by
  let M := (localM split small H part).molecule
  let pair := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1
  apply (definition57_mem_exactClusterCAtoms_iff M _ atom).mpr
  refine ⟨M.data.incidence.portEdge pair.first, .bottom, ?_, ?_⟩
  · exact definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M _ _ rfl
  · exact M.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem

private def canonicalAtom (part : Part split small H)
    (atom : (localM split small H part).molecule.data.incidence.CAtom) :
    (canonicalM split small H roots part atom).data.incidence.CAtom :=
  (realizes split small H roots part atom).cAtomEquiv.symm
    ⟨atom, atom_mem_soleCluster split small H part atom⟩

private abbrev branches (part : Part split small H)
    (atom : (localM split small H part).molecule.data.incidence.CAtom) :=
  (canonicalM split small H roots part atom).wellFormed.definition73AtomBranchPresentationFamily
    (canonicalAtom split small H roots part atom).1

/-- The genuine canonical C branch pair, read in the original actual
native input tuple via the reconstruction's actual line equivalence. -/
def actualSingleCNativePair (part : Part split small H)
    (atom : (localM split small H part).molecule.data.incidence.CAtom) {d : ℕ}
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount) :
    PhasePoint d × PhasePoint d :=
  let C := canonicalM split small H roots part atom
  let r := realizes split small H roots part atom
  let b := branches split small H roots part atom
  (initial (Identity.equivFin (r.lineEquiv (C.data.incidence.lineOfEdge
      (C.data.incidence.portEdge b.bottomFirst))).1),
    initial (Identity.equivFin (r.lineEquiv (C.data.incidence.lineOfEdge
      (C.data.incidence.portEdge b.bottomSecond))).1))

/-- Strict incoming radius contact in the original open layer window,
with the actual reconstructed pair's genuine branch ordering. -/
def actualSingleCNativeIncomingContact (part : Part split small H)
    (atom : (localM split small H part).molecule.data.incidence.CAtom)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount) : Prop :=
  let pair := actualSingleCNativePair split small H roots part atom initial
  ∃ event : ℝ≥0, event ∈ Set.Ioo 0 tau.1 ∧
    (event : ℝ) ∈ definition73IncomingTimes (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2) ∧
    ‖pair.1.1 - pair.2.1 + (event : ℝ) • (pair.1.2 - pair.2.2)‖ = epsilon

private theorem only_atom (part : Part split small H)
    (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
    (first second : (localM split small H part).molecule.data.incidence.Atom) : second = first := by
  have cardinal : Fintype.card (localM split small H part).molecule.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  exact (unique second).trans (unique first).symm

private theorem sameComponent_of_atomOnLine {raw : RawIncidence}
    (path : raw.LinePathWellFormed) {atom : raw.Atom} {first second : raw.Line}
    (firstOn : raw.AtomOnLine atom first) (secondOn : raw.AtomOnLine atom second) :
    raw.moleculeComponentOfLine path.lineEnds first =
      raw.moleculeComponentOfLine path.lineEnds second := by
  rcases firstOn with ⟨firstPort, firstAtom, firstLine⟩
  rcases secondOn with ⟨secondPort, secondAtom, secondLine⟩
  have firstIncidence : raw.EdgeAtAtomOnSide atom (raw.portSide firstPort)
      (raw.portEdge firstPort) :=
    (raw.edgeAtAtomOnSide_iff _ _ _).mpr ⟨firstPort, firstAtom, rfl, rfl⟩
  have secondIncidence : raw.EdgeAtAtomOnSide atom (raw.portSide secondPort)
      (raw.portEdge secondPort) :=
    (raw.edgeAtAtomOnSide_iff _ _ _).mpr ⟨secondPort, secondAtom, rfl, rfl⟩
  have same := (raw.moleculeComponentOfEdge_eq_iff _ _).mpr
    (Relation.EqvGen.rel _ _ ⟨atom, _, _, firstIncidence, secondIncidence⟩)
  rw [raw.moleculeComponentOfEdge_eq_componentOfLine_of_owner path first _ firstLine,
    raw.moleculeComponentOfEdge_eq_componentOfLine_of_owner path second _ secondLine] at same
  exact same

variable (part : Part split small H)
  (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
  (atom : (localM split small H part).molecule.data.incidence.CAtom)
  (rootLine : (localM split small H part).molecule.data.incidence.Line)
  (connected : ∀ line : (localM split small H part).molecule.data.incidence.Line,
    definition57ExactComponentOfLine (localM split small H part).molecule rootLine =
      definition57ExactComponentOfLine (localM split small H part).molecule line)

include one atom rootLine connected

omit rootLine connected in
private theorem source_isC : (localM split small H part).molecule.data.incidence.IsCMolecule := by
  intro other
  rw [only_atom split small H part one atom.1 other]
  exact atom.2

private theorem source_atomOnLine (line : (localM split small H part).molecule.data.incidence.Line) :
    (localM split small H part).molecule.data.incidence.AtomOnLine atom.1 line := by
  let M := (localM split small H part).molecule
  let ports := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1
  let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge ports.first)
  have firstOn : M.data.incidence.AtomOnLine atom.1 first :=
    ⟨ports.first, ((M.data.incidence.mem_bottomPortsAt atom.1 ports.first).mp ports.first_mem).1, rfl⟩
  have same : definition57ExactComponentOfLine M first = definition57ExactComponentOfLine M line :=
    (connected first).symm.trans (connected line)
  rcases (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
    (localM split small H part).isSingleLayerAt first line).mp same with equal | linked
  · exact equal ▸ firstOn
  · obtain ⟨_, other, _, _, _, onLine, _⟩ := linked
    simpa only [only_atom split small H part one atom.1 other] using onLine

private theorem clusterOfLine_eq_soleCluster
    (line : (localM split small H part).molecule.data.incidence.Line) :
    definition57ExactClusterOfLine (localM split small H part).molecule line =
      soleCluster split small H part atom := by
  let M := (localM split small H part).molecule
  let ports := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1
  let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge ports.first)
  apply (source_isC split small H part one atom).deletedClusterEquivMoleculeComponent.injective
  change definition57ExactComponentOfCluster M (definition57ExactClusterOfLine M line) =
    definition57ExactComponentOfCluster M (definition57ExactClusterOfLine M first)
  rw [definition57ExactComponentOfCluster_clusterOfLine,
    definition57ExactComponentOfCluster_clusterOfLine]
  exact (connected line).symm.trans (connected first)

private theorem cluster_eq_soleCluster (cluster : Definition57ExactCluster (localM split small H part).molecule) :
    cluster = soleCluster split small H part atom := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
    (localM split small H part).molecule _ edge rfl).trans
      (clusterOfLine_eq_soleCluster split small H part one atom rootLine connected _)

omit rootLine connected in
private theorem canonical_one :
    (canonicalM split small H roots part atom).data.incidence.atomCount = 1 := by
  let C := canonicalM split small H roots part atom
  let r := realizes split small H roots part atom
  let a := canonicalAtom split small H roots part atom
  have unique (other : C.data.incidence.Atom) : other = a.1 := by
    have same : (⟨other, C.isCMolecule other⟩ : C.data.incidence.CAtom) = a := by
      apply r.cAtomEquiv.injective
      apply Subtype.ext
      apply Subtype.ext
      exact only_atom split small H part one (r.cAtomEquiv a).1.1 (r.cAtomEquiv ⟨other, C.isCMolecule other⟩).1.1
    exact congrArg Subtype.val same
  have cardinal := Fintype.card_eq_one_iff.mpr ⟨a.1, unique⟩
  simpa only [Identity.card] using cardinal

private theorem canonical_connected :
    ∀ first second : (canonicalM split small H roots part atom).data.incidence.Line,
      (canonicalM split small H roots part atom).data.incidence.moleculeComponentOfEdge
        ((canonicalM split small H roots part atom).wellFormed.lineEndWellFormed.bottomEndOf first).1 =
      (canonicalM split small H roots part atom).data.incidence.moleculeComponentOfEdge
        ((canonicalM split small H roots part atom).wellFormed.lineEndWellFormed.bottomEndOf second).1 := by
  let C := canonicalM split small H roots part atom
  let r := realizes split small H roots part atom
  let a := canonicalAtom split small H roots part atom
  have on (line : C.data.incidence.Line) : C.data.incidence.AtomOnLine a.1 line := by
    apply (r.atomOnLine_iff a line).mpr
    have sourceRead : (r.cAtomEquiv a).1 = atom := by
      exact congrArg Subtype.val (r.cAtomEquiv.apply_symm_apply
        ⟨atom, atom_mem_soleCluster split small H part atom⟩)
    rw [sourceRead]
    exact source_atomOnLine split small H part one atom rootLine connected _
  intro first second
  exact sameComponent_of_atomOnLine C.wellFormed.linePathWellFormed (on first) (on second)

omit rootLine connected in
private theorem singleC_sign : overlapAtomSign (localM split small H part).molecule.data = 1 := by
  let raw := (localM split small H part).molecule.data.incidence
  have empty : raw.overlapAtoms = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro other member
    have kind := (raw.mem_overlapAtoms other).mp member
    rw [source_isC split small H part one atom other] at kind
    cases kind
  change (-1 : ℝ) ^ raw.overlapAtoms.card = 1
  rw [empty, Finset.card_empty, pow_zero]

omit rootLine connected in
private theorem singleC_ordered {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N) :
    paperOrderedContactEvent (localM split small H part) (boundary split small H roots part)
      hd positive parameters.Lambda parameters.Gamma tau.1 (index split small H part) initial := by
  let M := localM split small H part
  letI : IsEmpty (Definition57LayerOAtom M) := ⟨fun other => by
    have kind := source_isC split small H part one atom other.1.1
    rw [other.1.2] at kind
    cases kind⟩
  refine ⟨{
    interaction := fun other => isEmptyElim other
    overlapTime := fun other => isEmptyElim other
    actualPrecollision := fun other => isEmptyElim other }, ?_⟩
  intro first
  exact isEmptyElim first

include roots in
private theorem singleC_allowed {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N) :
    markedActualAllowedMultiplier (canonicalSourceSplit split) small H hd positive tau.1 initial part = 1 := by
  let deleted := markedActualDeletion split small H roots part
  let base := markedActualCBase (canonicalSourceSplit split) small H part
  let iso := (markedActualTerminalPhysicalIso split small H roots part).dataIso.incidenceIso
  let lineMap := deleted.deletion.lineEquiv.trans iso.lineEquiv
  let a := iso.atomEquiv (deleted.deletion.cAtomEquiv atom).1
  have on (line : base.data.incidence.Line) : base.data.incidence.AtomOnLine a line := by
    obtain ⟨before, rfl⟩ := lineMap.surjective line
    exact iso.atomOnLine ((deleted.deletion.cAtomOnLine_map_iff atom before).mpr
      (source_atomOnLine split small H part one atom rootLine connected before))
  have same (first second : base.data.incidence.Edge) :
      base.data.incidence.moleculeComponentOfEdge first =
        base.data.incidence.moleculeComponentOfEdge second := by
    rw [base.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      base.wellFormed.linePathWellFormed _ first rfl,
      base.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        base.wellFormed.linePathWellFormed _ second rfl]
    exact sameComponent_of_atomOnLine base.wellFormed.linePathWellFormed (on _) (on _)
  letI : IsEmpty (Definition510LabeledPossibleOverlap base) :=
    ⟨fun overlap => overlap.2 (same overlap.1.1.1 overlap.1.1.2)⟩
  have empty : markedActualAllowedPrime (canonicalSourceSplit split) small H part = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun overlap _ => isEmptyElim overlap)
  unfold markedActualAllowedMultiplier
  rw [empty]
  exact Finset.prod_empty

private theorem singleC_support {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator (localM split small H part) (boundary split small H roots part)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial =
      definition57PropositionIndicator (Section5ActualAE.actualTopologicalMoleculeEvent hd positive parameters.Lambda
        parameters.Gamma tau.1 (canonicalM split small H roots part atom) initial) := by
  unfold clusterSupportIndicator
  rw [Finset.prod_eq_single (soleCluster split small H part atom)]
  · rfl
  · intro other _ different
    exact (different (cluster_eq_soleCluster split small H part one atom rootLine connected other)).elim
  · intro missing
    exact (missing (Finset.mem_univ _)).elim

omit one atom rootLine connected in
private theorem chart_same_on_labelSet {d : ℕ}
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount)
    (first second : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N (localM split small H part).molecule)) :
    ∀ label : Definition46ParticleLabel N,
      label.1 ∈ (localM split small H part).molecule.labels.labelSet →
      (chart split small H roots part d).symm (initial, first) label =
        (chart split small H roots part d).symm (initial, second) label := by
  let M := localM split small H part
  let bounds := markedActualComponentBounds split small H roots part
  let coordinates := chart split small H roots part d
  intro label member
  obtain ⟨line, lineEq⟩ := (M.molecule.labels.mem_labelSet label.1).mp member
  have physical : (⟨M.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label :=
    Subtype.ext lineEq
  have inputRead (rest : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
      canonicalPhysicalInput M bounds (coordinates.symm (initial, rest)) = initial :=
    (canonicalProductCoordinates_fst M bounds (coordinates.symm (initial, rest))).symm.trans
      (congrArg Prod.fst (coordinates.apply_symm_apply (initial, rest)))
  rw [← physical,
    ← canonicalPhysicalInput_line M bounds (coordinates.symm (initial, first)) line,
    ← canonicalPhysicalInput_line M bounds (coordinates.symm (initial, second)) line,
    inputRead first, inputRead second]

omit one rootLine connected in
private theorem chart_canonical_label {d : ℕ}
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount)
    (frozen : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N (localM split small H part).molecule))
    (line : (canonicalM split small H roots part atom).data.incidence.Line) :
    (chart split small H roots part d).symm (initial, frozen)
        ((canonicalM split small H roots part atom).particleLabel line) =
      initial (Identity.equivFin ((realizes split small H roots part atom).lineEquiv line).1) := by
  let M := localM split small H part
  let bounds := markedActualComponentBounds split small H roots part
  let coordinates := chart split small H roots part d
  let sourceLine := ((realizes split small H roots part atom).lineEquiv line).1
  have labelRead : (canonicalM split small H roots part atom).particleLabel line =
      (⟨M.molecule.labels sourceLine, bounds sourceLine⟩ : Definition46ParticleLabel N) :=
    Subtype.ext ((realizes split small H roots part atom).label_eq line)
  have inputRead : canonicalPhysicalInput M bounds (coordinates.symm (initial, frozen)) = initial :=
    (canonicalProductCoordinates_fst M bounds (coordinates.symm (initial, frozen))).symm.trans
      (congrArg Prod.fst (coordinates.apply_symm_apply (initial, frozen)))
  rw [labelRead, ← canonicalPhysicalInput_line M bounds (coordinates.symm (initial, frozen)) sourceLine,
    inputRead]

omit one rootLine connected in
private theorem chart_pair_read {d : ℕ}
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount)
    (frozen : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N (localM split small H part).molecule)) :
    Section14ActualSingleCBody.actualSingleCIncomingPair (canonicalM split small H roots part atom)
      (canonicalAtom split small H roots part atom) (branches split small H roots part atom)
      ((chart split small H roots part d).symm (initial, frozen)) =
      actualSingleCNativePair split small H roots part atom initial := by
  unfold Section14ActualSingleCBody.actualSingleCIncomingPair actualSingleCNativePair
  dsimp only
  rw [chart_canonical_label split small H roots part atom initial frozen,
    chart_canonical_label split small H roots part atom initial frozen]

omit one rootLine connected in
private theorem chart_contact_read {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth)
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount)
    (frozen : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N (localM split small H part).molecule)) :
    Section14ActualSingleCBody.actualSingleCStrictIncomingEvent (canonicalM split small H roots part atom)
      (canonicalAtom split small H roots part atom) (branches split small H roots part atom) epsilon tau
      ((chart split small H roots part d).symm (initial, frozen)) ↔
      actualSingleCNativeIncomingContact split small H roots part atom epsilon tau initial := by
  unfold Section14ActualSingleCBody.actualSingleCStrictIncomingEvent actualSingleCNativeIncomingContact
  rw [chart_pair_read split small H roots part atom initial frozen]

omit one atom rootLine connected in
private theorem local_caps :
    ((markedActualDeletion split small H roots part).target.incidence.lineCollisionGraph
      (markedActualDeletion split small H roots part).wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
        parameters.Lambda parameters.Gamma := by
  apply canonicalDeleted_componentCaps_of_exactBounds (localM split small H part)
    (markedActualDeletion split small H roots part) parameters
  have regular := definition57ExactFAtRoot_canonicalComponentRestriction (retained split small)
    (definition514ActualComponentSet (retained split small) H part)
  cases part with
  | none => exact regular.1.2.2.2.2.1
  | some root => exact regular.1.2.2.2.2.1

private theorem ae_ambientWeight {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    markedActualComponentLocalWeight split small H roots hd positive tau part =ᵐ[volume]
      fun initial => definition57PropositionIndicator
        (Section14ActualSingleCBody.actualSingleCStrictIncomingEvent
          (canonicalM split small H roots part atom) (canonicalAtom split small H roots part atom)
          (branches split small H roots part atom) epsilon tau initial) := by
  have body := Section14ActualSingleCBody.ae_actualSingleC_topologicalEvent_iff_strictIncoming
    (canonicalM split small H roots part atom)
    (canonical_one split small H roots part one atom)
    (canonicalAtom split small H roots part atom) (branches split small H roots part atom)
    (canonical_connected split small H roots part one atom rootLine connected)
    hd positive parameters.Lambda parameters.Gamma split.two_le_Lambda tau
  filter_upwards [body] with initial event
  unfold markedActualComponentLocalWeight
  rw [singleC_sign split small H part one atom,
    singleC_support split small H roots part one atom rootLine connected hd positive tau initial,
    singleC_allowed split small H roots part one atom rootLine connected hd positive tau initial,
    (definition57PropositionIndicator_eq_one_iff _).mpr
      (singleC_ordered split small H roots part one atom hd positive tau initial),
    propext event]
  simp only [one_mul, mul_one]

/-- The original complete actual signed native weight is the positive
strict C-contact indicator. The full physical law is first read at a
genuine Fubini-good complement; local weight invariance then reads zero. -/
theorem ae_actualSingleC_nativeWeight {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    markedActualNativeLocalWeight split small H roots hd positive tau part =ᵐ[volume]
      fun initial => definition57PropositionIndicator
        (actualSingleCNativeIncomingContact split small H roots part atom epsilon tau initial) := by
  let M := localM split small H part
  let bounds := markedActualComponentBounds split small H roots part
  let coordinates := chart split small H roots part d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  letI : Fintype (Definition51ComplementLabel
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) := canonicalComplementLabelFintype _
  haveI : SigmaFinite (volume : Measure Complement) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  have pulled := ((canonicalProductCoordinates_measurePreserving M bounds d).symm coordinates).quasiMeasurePreserving.ae
    (ae_ambientWeight split small H roots part one atom rootLine connected hd positive tau)
  have sections := Measure.ae_ae_of_ae_prod pulled
  filter_upwards [sections] with initial sectionLaw
  obtain ⟨frozen, good⟩ := sectionLaw.exists
  have same := markedActualComponentLocalWeight_input_congr split small H roots hd positive tau part
    (chart_same_on_labelSet split small H roots part initial frozen (0 : Complement))
  change markedActualComponentLocalWeight split small H roots hd positive tau part
    (coordinates.symm (initial, 0)) = _
  rw [← same, good, propext
    (chart_contact_read split small H roots part atom tau initial frozen)]

/-- On the original C-contact support, the SAME actual geometric
trajectory has the real C serial output on each actual reconstructed
line. The law holds for every contact witness and every layer query on
one native input conull set; no fixed complementary slice is used. -/
theorem ae_actualSingleC_nativeGeometricTrajectory {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount ∂volume,
      ∀ event : ℝ≥0, event ∈ Set.Ioo 0 tau.1 →
        (event : ℝ) ∈ definition73IncomingTimes
          ((actualSingleCNativePair split small H roots part atom initial).1.1 -
            (actualSingleCNativePair split small H roots part atom initial).2.1)
          ((actualSingleCNativePair split small H roots part atom initial).1.2 -
            (actualSingleCNativePair split small H roots part atom initial).2.2) →
        ‖(actualSingleCNativePair split small H roots part atom initial).1.1 -
          (actualSingleCNativePair split small H roots part atom initial).2.1 + (event : ℝ) •
          ((actualSingleCNativePair split small H roots part atom initial).1.2 -
            (actualSingleCNativePair split small H roots part atom initial).2.2)‖ = epsilon →
        ∀ query : ℝ≥0, query ≤ tau.1 →
          ∀ line : (canonicalM split small H roots part atom).data.incidence.Line,
            geometricTrajectory (markedActualDeletion split small H roots part) Identity.equivFin
              hd positive tau initial query
              (Identity.equivFin ((realizes split small H roots part atom).lineEquiv line).1) =
            if query ≤ event then Kinetic.freeTransport (query : ℝ)
              (initial (Identity.equivFin ((realizes split small H roots part atom).lineEquiv line).1))
            else Kinetic.freeTransport (query : ℝ)
              (if line = (canonicalM split small H roots part atom).data.incidence.lineOfEdge
                ((canonicalM split small H roots part atom).data.incidence.portEdge
                  (branches split small H roots part atom).bottomFirst) then
                (definition73SerialOutput .C epsilon
                  ((event : ℝ), actualSingleCNativePair split small H roots part atom initial)).1
              else (definition73SerialOutput .C epsilon
                  ((event : ℝ), actualSingleCNativePair split small H roots part atom initial)).2) := by
  let M := localM split small H part
  let bounds := markedActualComponentBounds split small H roots part
  let carriers := boundary split small H roots part
  let C := canonicalM split small H roots part atom
  let a := canonicalAtom split small H roots part atom
  let b := branches split small H roots part atom
  let coordinates := chart split small H roots part d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  letI : Fintype (Definition51ComplementLabel
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) := canonicalComplementLabelFintype _
  haveI : SigmaFinite (volume : Measure Complement) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  have body := Section14ActualSingleCBody.ae_actualSingleC_topologicalEvent_iff_strictIncoming C
    (canonical_one split small H roots part one atom) a b
    (canonical_connected split small H roots part one atom rootLine connected)
    hd positive parameters.Lambda parameters.Gamma split.two_le_Lambda tau
  have contacts := Section14ActualSingleCContact.ae_actualSingleC_partialTrajectory_read C
    (canonical_one split small H roots part one atom) a b
    (canonical_connected split small H roots part one atom rootLine connected)
    hd positive parameters.Lambda parameters.Gamma split.two_le_Lambda tau
  have history := ae_canonicalClusterSupport_geometric_history M
    (markedActualDeletion split small H roots part) bounds hd positive parameters.Lambda parameters.Gamma tau
    (canonicalPhysicalInput M bounds) (canonicalPhysicalInput_line M bounds)
    (canonicalPhysicalInput_quasiMeasurePreserving M bounds d)
    (local_caps split small H roots part)
  have ambient : ∀ᵐ physical : Definition51FullConfiguration d N ∂volume,
      (Section5ActualAE.actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1 C physical ↔
        Section14ActualSingleCBody.actualSingleCStrictIncomingEvent C a b epsilon tau physical) ∧
      (∀ event : ℝ≥0, event ∈ Set.Ioo 0 tau.1 →
        (event : ℝ) ∈ definition73IncomingTimes
          ((Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).1.1 -
            (Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).2.1)
          ((Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).1.2 -
            (Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).2.2) →
        ‖(Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).1.1 -
          (Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).2.1 + (event : ℝ) •
          ((Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).1.2 -
            (Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).2.2)‖ = epsilon →
        ∀ query : ℝ≥0, query ≤ tau.1 → ∀ line : C.data.incidence.Line,
          Section5ActualAE.moleculePartialTrajectory hd positive parameters.Lambda parameters.Gamma C physical query
              (Identity.equivFin line) =
            if query ≤ event then Kinetic.freeTransport (query : ℝ) (physical (C.particleLabel line))
            else Kinetic.freeTransport (query : ℝ)
              (if line = C.data.incidence.lineOfEdge (C.data.incidence.portEdge b.bottomFirst) then
                (definition73SerialOutput .C epsilon ((event : ℝ),
                  Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical)).1
              else (definition73SerialOutput .C epsilon ((event : ℝ),
                  Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical)).2)) ∧
      (clusterSupportIndicator M carriers hd positive parameters.Lambda parameters.Gamma tau.1 physical ≠ 0 →
        ∀ query ≤ tau.1,
          geometricTrajectory (markedActualDeletion split small H roots part) Identity.equivFin hd positive tau
            (canonicalPhysicalInput M bounds physical) query =
          Section5ActualAE.physicalClusterProductTrajectory M carriers hd positive parameters.Lambda
            parameters.Gamma physical query) := by
    filter_upwards [body, contacts, history] with physical bodyRead contactRead historyRead
    exact ⟨bodyRead, fun event window incoming radius => (contactRead event window incoming radius).2,
      historyRead⟩
  have pulled := ((canonicalProductCoordinates_measurePreserving M bounds d).symm coordinates).quasiMeasurePreserving.ae ambient
  have sections := Measure.ae_ae_of_ae_prod pulled
  filter_upwards [sections] with initial sectionLaw
  obtain ⟨frozen, good⟩ := sectionLaw.exists
  let physical := coordinates.symm (initial, frozen)
  have pairRead := chart_pair_read split small H roots part atom initial frozen
  have inputRead : canonicalPhysicalInput M bounds physical = initial :=
    (canonicalProductCoordinates_fst M bounds physical).symm.trans
      (congrArg Prod.fst (coordinates.apply_symm_apply (initial, frozen)))
  intro event window incoming radius query within line
  have physicalIncoming : (event : ℝ) ∈ definition73IncomingTimes
      ((Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).1.1 -
        (Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).2.1)
      ((Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).1.2 -
        (Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).2.2) := by
    rw [pairRead]
    exact incoming
  have physicalRadius : ‖(Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).1.1 -
      (Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).2.1 + (event : ℝ) •
      ((Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).1.2 -
        (Section14ActualSingleCBody.actualSingleCIncomingPair C a b physical).2.2)‖ = epsilon := by
    rw [pairRead]
    exact radius
  have actualBody := good.1.mpr ⟨event, window, physicalIncoming, physicalRadius⟩
  have support : clusterSupportIndicator M carriers hd positive parameters.Lambda parameters.Gamma tau.1 physical ≠ 0 := by
    rw [singleC_support split small H roots part one atom rootLine connected hd positive tau physical,
      (definition57PropositionIndicator_eq_one_iff _).mpr actualBody]
    norm_num
  have flow := congrFun (good.2.2 support query within)
    (Identity.equivFin ((realizes split small H roots part atom).lineEquiv line).1)
  rw [inputRead] at flow
  rw [flow, Section5ActualAE.physicalClusterProductTrajectory_cluster M carriers
    hd positive parameters.Lambda parameters.Gamma physical query (soleCluster split small H part atom) line,
    good.2.1 event window physicalIncoming physicalRadius query within line,
    pairRead, chart_canonical_label split small H roots part atom initial frozen line]

/-- The actual signed operator keeps its SAME geometric flow and the
entire input density. A forward null-image law puts all fiber weight
readers on one output conull set before every density is quantified. -/
theorem ae_actualSingleC_nativeOperator {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (localM split small H part).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (localM split small H part).molecule.data.incidence.lineCount → ℝ,
        markedActualNativeLocalOperator split small H roots hd positive tau part density output =
          phaseFiberSumReal
            (fun initial => geometricTrajectory (markedActualDeletion split small H roots part)
              Identity.equivFin hd positive tau initial tau.1)
            (fun initial => definition57PropositionIndicator
              (actualSingleCNativeIncomingContact split small H roots part atom epsilon tau initial) * density initial)
            output := by
  let flow := fun initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount =>
    geometricTrajectory (markedActualDeletion split small H roots part) Identity.equivFin hd positive tau initial tau.1
  let bad := {initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount |
    markedActualNativeLocalWeight split small H roots hd positive tau part initial ≠
      definition57PropositionIndicator
        (actualSingleCNativeIncomingContact split small H roots part atom epsilon tau initial)}
  have badNull : volume bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_actualSingleC_nativeWeight split small H roots part one atom rootLine connected hd positive tau]
      with initial weight
    exact fun different => different weight
  have imageNull : volume (flow '' bad) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (markedActualDeletion split small H roots part) Identity.equivFin tau) tau.1 badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output avoids
  intro density
  unfold markedActualNativeLocalOperator
  change (∑' initial : {initial // flow initial = output},
    markedActualNativeLocalWeight split small H roots hd positive tau part initial.1 * density initial.1) =
    (∑' initial : {initial // flow initial = output},
      definition57PropositionIndicator
        (actualSingleCNativeIncomingContact split small H roots part atom epsilon tau initial.1) * density initial.1)
  apply tsum_congr
  intro initial
  have weight : markedActualNativeLocalWeight split small H roots hd positive tau part initial.1 =
      definition57PropositionIndicator
        (actualSingleCNativeIncomingContact split small H roots part atom epsilon tau initial.1) := by
    by_contra different
    exact avoids ⟨initial.1, different, initial.2⟩
  rw [weight]

end
end Boltzmann.HardSphere.Section14ActualSingleCWeight
