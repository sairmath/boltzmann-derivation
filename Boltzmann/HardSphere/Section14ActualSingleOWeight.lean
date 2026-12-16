module

public import Boltzmann.HardSphere.Section14ActualAllOWeight
public import Boltzmann.HardSphere.Section14ActualSingleOIncoming
public import Boltzmann.HardSphere.Section14ActualSingleOAllowed
public import Boltzmann.HardSphere.Section5PaperWeightInputLocality

/-!
# The original signed single-O weight in its native input coordinates

The actual joined pair reads its two original physical labels in the
canonical physical chart. Whole-input endpoint and grazing avoidance is
transferred through that genuine product chart. Fubini supplies a good
complementary input; original ordered-event locality and the actual
reconstruction label readers compare it with the native input at zero.
No ambient almost-everywhere statement is restricted to that zero slice.

The previously transferred all-O BODY law, the sole original O-atom sign,
and the actual empty AL-prime product then give minus the strict incoming
contact indicator. The same original native operator retains the entire
density at its inverse free input, for every density on one output conull
set. The later retained contact-kernel marginal is a separate step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleOWeight

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological
open scoped NNReal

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

private def actualPairLabels (part : Part split small H)
    (atom : Definition57LayerOAtom (localM split small H part)) :
    Definition46ParticleLabel N × Definition46ParticleLabel N :=
  let M := localM split small H part
  let carriers := boundary split small H roots part
  let pair := (index split small H part).joinedPair atom
  let molecules := Section5ActualAE.joinedPairMolecules M carriers pair
  (molecules.first.particleLabel
      (molecules.first.data.incidence.lineOfEdge (carriers.joinedPair pair).firstEdge),
    molecules.second.particleLabel
      (molecules.second.data.incidence.lineOfEdge (carriers.joinedPair pair).secondEdge))

/-- The two literal phases at the original actual joined-pair labels.
This is the native physical chart reader, with its original coordinate
ordering and actual complementary carrier unchanged. -/
def actualSingleONativePair (part : Part split small H)
    (atom : Definition57LayerOAtom (localM split small H part)) {d : ℕ}
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount) :
    PhasePoint d × PhasePoint d :=
  let ambient := (chart split small H roots part d).symm (initial, 0)
  let labels := actualPairLabels split small H roots part atom
  (ambient labels.1, ambient labels.2)

private def strictIncomingContact {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (phases : PhasePoint d × PhasePoint d) : Prop :=
  ∃ time ∈ Set.Ioo (0 : ℝ) (tau.1 : ℝ),
    time ∈ definition73IncomingTimes
      (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) ∧
    ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon

/-- The same original strict incoming radius event in the open physical
layer window, read at the actual native pair phases. -/
def actualSingleONativeIncomingContact (part : Part split small H)
    (atom : Definition57LayerOAtom (localM split small H part))
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount) : Prop :=
  strictIncomingContact epsilon tau (actualSingleONativePair split small H roots part atom initial)

private theorem only_atom (part : Part split small H)
    (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
    (first second : (localM split small H part).molecule.data.incidence.Atom) : second = first := by
  have cardinal : Fintype.card (localM split small H part).molecule.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  exact (unique second).trans (unique first).symm

private theorem singleO_noC (part : Part split small H)
    (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
    (atom : Definition57LayerOAtom (localM split small H part)) :
    ∀ other : (localM split small H part).molecule.data.incidence.Atom,
      (localM split small H part).molecule.data.incidence.atomKind other ≠ .C := by
  intro other
  rw [only_atom split small H part one atom.1.1 other, atom.1.2]
  simp

private theorem singleO_sign (part : Part split small H)
    (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
    (atom : Definition57LayerOAtom (localM split small H part)) :
    overlapAtomSign (localM split small H part).molecule.data = -1 := by
  let raw := (localM split small H part).molecule.data.incidence
  have all : raw.overlapAtoms = raw.atomFinset := by
    ext other
    have kind : raw.atomKind other = .O := by
      rw [only_atom split small H part one atom.1.1 other]
      exact atom.1.2
    simp only [raw.mem_overlapAtoms, raw.mem_atomFinset, kind]
  have count : raw.overlapAtomNumber = 1 := by
    rw [RawIncidence.overlapAtomNumber, all, raw.card_atomFinset]
    exact one
  rw [overlapAtomSign, count]
  norm_num

private theorem chart_same_on_labelSet (part : Part split small H) {d : ℕ}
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

private theorem actualPairLabels_mem_labelSet (part : Part split small H)
    (atom : Definition57LayerOAtom (localM split small H part)) :
    (actualPairLabels split small H roots part atom).1.1 ∈
        (localM split small H part).molecule.labels.labelSet ∧
      (actualPairLabels split small H roots part atom).2.1 ∈
        (localM split small H part).molecule.labels.labelSet := by
  let M := localM split small H part
  let carriers := boundary split small H roots part
  let pair := (index split small H part).joinedPair atom
  let molecules := Section5ActualAE.joinedPairMolecules M carriers pair
  let firstLine := molecules.first.data.incidence.lineOfEdge (carriers.joinedPair pair).firstEdge
  let secondLine := molecules.second.data.incidence.lineOfEdge (carriers.joinedPair pair).secondEdge
  constructor
  · apply (M.molecule.labels.mem_labelSet _).mpr
    let realizes := carriers.clusters.realizes (carriers.joinedPair pair).first.1
    exact ⟨(realizes.lineEquiv firstLine).1, (realizes.label_eq firstLine).symm⟩
  · apply (M.molecule.labels.mem_labelSet _).mpr
    let realizes := carriers.clusters.realizes (carriers.joinedPair pair).second.1
    exact ⟨(realizes.lineEquiv secondLine).1, (realizes.label_eq secondLine).symm⟩

/-- Whole physical input AE is read through a genuine good complementary
section. Original event locality and actual pair-label membership then
give the strict contact reader in the native coordinates at zero. -/
theorem ae_actualSingleO_nativeOrderedContact
    (part : Part split small H)
    (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
    (atom : Definition57LayerOAtom (localM split small H part))
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (localM split small H part).molecule.data.incidence.lineCount ∂volume,
      paperOrderedContactEvent (localM split small H part) (boundary split small H roots part)
        hd positive parameters.Lambda parameters.Gamma tau.1 (index split small H part)
        ((chart split small H roots part d).symm (initial, 0)) ↔
      actualSingleONativeIncomingContact split small H roots part atom epsilon tau initial := by
  let M := localM split small H part
  let bounds := markedActualComponentBounds split small H roots part
  let carriers := boundary split small H roots part
  let indexing := index split small H part
  let labels := actualPairLabels split small H roots part atom
  letI : Subsingleton M.molecule.data.incidence.Atom :=
    ⟨fun first second => (only_atom split small H part one first second).symm⟩
  letI : Fintype (Definition51ComplementLabel
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :=
    canonicalComplementLabelFintype _
  let coordinates := canonicalProductCoordinates M bounds d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  have physical :=
    Section14ActualSingleOIncoming.ae_actualSingleO_paperOrderedContactEvent_iff_strictIncoming
      M carriers indexing atom hd positive parameters.Lambda parameters.Gamma split.two_le_Lambda tau
  have pulled := ((canonicalProductCoordinates_measurePreserving M bounds d).symm coordinates).quasiMeasurePreserving.ae
    physical
  have sectionLaw : ∀ᵐ initial : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ᵐ frozen : Complement ∂volume,
        paperOrderedContactEvent M carriers hd positive parameters.Lambda parameters.Gamma tau.1 indexing
          (coordinates.symm (initial, frozen)) ↔
        strictIncomingContact epsilon tau
          (coordinates.symm (initial, frozen) labels.1,
            coordinates.symm (initial, frozen) labels.2) := Measure.ae_ae_of_ae_prod pulled
  filter_upwards [sectionLaw] with initial sections
  change ∀ᵐ frozen : Complement ∂volume,
    paperOrderedContactEvent M carriers hd positive parameters.Lambda parameters.Gamma tau.1 indexing
      (coordinates.symm (initial, frozen)) ↔
    strictIncomingContact epsilon tau
      (coordinates.symm (initial, frozen) labels.1,
        coordinates.symm (initial, frozen) labels.2) at sections
  obtain ⟨frozen, good⟩ := sections.exists
  have same := chart_same_on_labelSet split small H roots part initial frozen (0 : Complement)
  have orderedSame := paperOrderedContactEvent_input_congr M carriers
    hd positive parameters.Lambda parameters.Gamma tau.1 same indexing
  have members := actualPairLabels_mem_labelSet split small H roots part atom
  have incomingSame : strictIncomingContact epsilon tau
      (coordinates.symm (initial, frozen) labels.1,
        coordinates.symm (initial, frozen) labels.2) ↔
      actualSingleONativeIncomingContact split small H roots part atom epsilon tau initial := by
    change strictIncomingContact epsilon tau
      (coordinates.symm (initial, frozen) labels.1,
        coordinates.symm (initial, frozen) labels.2) ↔
      strictIncomingContact epsilon tau
        (coordinates.symm (initial, 0) labels.1,
          coordinates.symm (initial, 0) labels.2)
    rw [same labels.1 members.1, same labels.2 members.2]
  exact orderedSame.symm.trans (good.trans incomingSame)

variable (part : Part split small H)
  (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
  (atom : Definition57LayerOAtom (localM split small H part))
  (rootLine : (localM split small H part).molecule.data.incidence.Line)
  (connected : ∀ line : (localM split small H part).molecule.data.incidence.Line,
    definition57ExactComponentOfLine (localM split small H part).molecule rootLine =
      definition57ExactComponentOfLine (localM split small H part).molecule line)

include one atom rootLine connected

/-- The same complete actual signed native slot weight is minus its
original strict incoming contact indicator. BODY, O sign and AL-prime
are discharged by their actual producers on the same native input. -/
theorem ae_actualSingleO_nativeWeight
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    markedActualNativeLocalWeight split small H roots hd positive tau part =ᵐ[volume]
      fun initial => -definition57PropositionIndicator
        (actualSingleONativeIncomingContact split small H roots part atom epsilon tau initial) := by
  have noC := singleO_noC split small H part one atom
  have sign := singleO_sign split small H part one atom
  filter_upwards [Section14ActualAllOWeight.ae_actualAllO_nativeWeight
    split small H roots part noC hd positive tau,
    ae_actualSingleO_nativeOrderedContact split small H roots part one atom hd positive tau]
    with initial body ordered
  rw [body]
  unfold Section14ActualAllOWeight.actualAllOOrderedAllowedWeight
  dsimp only
  have allowed := Section14ActualSingleOAllowed.actualSingleO_allowedMultiplier
    split small H roots part one atom rootLine connected hd positive tau.1
    ((chart split small H roots part d).symm (initial, 0))
  rw [sign, allowed, propext ordered]
  simp only [mul_one, neg_one_mul]

/-- The same actual signed native operator keeps the whole original
density at its inverse free input. The output conull set precedes the
quantifier over all real density functions. -/
theorem ae_actualSingleO_nativeOperator
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (localM split small H part).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (localM split small H part).molecule.data.incidence.lineCount → ℝ,
        markedActualNativeLocalOperator split small H roots hd positive tau part density output =
          -definition57PropositionIndicator
            (actualSingleONativeIncomingContact split small H roots part atom epsilon tau
              (configurationFreeTransport (-(tau.1 : ℝ)) output)) *
          density (configurationFreeTransport (-(tau.1 : ℝ)) output) := by
  have noC := singleO_noC split small H part one atom
  have raw := Section14ActualAllOOperator.ae_actualAllO_nativeOperator
    split small H roots part noC hd positive tau
  have weights := (measurePreserving_configurationFreeTransport (-(tau.1 : ℝ))).quasiMeasurePreserving.ae
    (ae_actualSingleO_nativeWeight split small H roots part one atom rootLine connected hd positive tau)
  filter_upwards [raw, weights] with output same weight
  intro density
  rw [same, weight]

end
end Boltzmann.HardSphere.Section14ActualSingleOWeight
