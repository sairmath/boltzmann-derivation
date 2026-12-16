module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBComposition
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSite
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNodeCut
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNonserialFiber

/-!
# The one-step laws of all `{33B}` cuts, and the unconditional composition

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71–73), Proposition 8.18 (p. 74) and Proposition 9.3(2) with all its cases
(pp. 78–82), with the lower gaps (9.23).

* `thirtyThreeBStepLaw_serial`: every serial `{33B}` cut of a full parent
  satisfies its normalized one-step law, for every measurable nonnegative
  test, in every dimension at least two and for every positive epsilon: the
  incidence facts `twoSiteFacts`, the explicit kernel and its every-bottom law
  (`Geometry.stepLaw`).
* `thirtyThreeBStepLaw_nonserial`: every Case 3 `{33B}` cut satisfies its
  one-step law with the (9.23) indicator of the leaf read on the parent, below
  `nonserialThreshold d`: the incidence facts of the two-ends cut
  (`twoEndsFacts`), the Case 3 kernel with its fixed-tuple readback and its
  restricted every-bottom law (`NonserialGeometry.fiber_law`), and the
  readback of the leaf from a recovered pair carrying the copied boundary
  (`leafReader_recover`).
* `compositionB`: hence the extended co-spine composition holds for EVERY
  extended co-spine of a full molecule, with no producer obligation left.

## Nonclaims

No estimate and no signed statement. The (9.23) restriction factor on the
left side is discharged separately, from (9.23) on the leaf cell.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open GeneralCutRawStateRecovery
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The literal two-ends data of a Case 3 leaf -/

/-- The literal two-ends data of a Case 3 leaf: fixed top `F.top0`, fixed
bottom `G.bottom1`, bond `F.bottom1 = G.top0`. -/
def NonserialGeometry.twoEnds {L : MoleculeData} {lwf : L.WellFormed}
    (g : NonserialGeometry L lwf) : TwoEndsData L where
  F := g.F
  G := g.G
  different := g.different
  exhaustive := g.exhaustive
  kindF := g.hCF
  kindG := g.hCG
  bond := g.bond
  bondForm := g.bondForm
  uniqueBond := g.uniqueBond
  bondAtF := by
    rw [← g.firstBond]
    exact (g.presentations g.F).bottomEdgeAtSlot_incidence 1
  bondAtG := by
    rw [← g.secondBond]
    exact (g.presentations g.G).topEdgeAtSlot_incidence 0
  noEmpty := g.noEmpty
  topEdge := g.topEdge
  topPort := (g.presentations g.F).topPortAtSlot 0
  topPort_mem := (g.presentations g.F).topPortAtSlot_mem 0
  topPort_edge := rfl
  bottomEdge := g.bottomEdge
  bottomPort := (g.presentations g.G).bottomPortAtSlot 1
  bottomPort_mem := (g.presentations g.G).bottomPortAtSlot_mem 1
  bottomPort_edge := rfl
  fixed_shape := g.fixed_shape

/-! ## The serial law -/

/-- **The one-step law of every serial `{33B}` cut.** -/
theorem thirtyThreeBStepLaw_serial {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    (g : Geometry (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)) :
    ThirtyThreeBStepLaw (TwoSidedLeaf.serial g) := by
  intro full d hd epsilon he _ Q hQ
  have plain := Geometry.stepLaw (twoSiteFacts data wf selection full g).toCut hd he hQ
  simp only [TwoSidedLeaf.separationFactor, mul_one]
  exact plain

/-! ## The Case 3 law -/

/-- **The one-step law of every Case 3 `{33B}` cut**, with the (9.23)
indicator of the leaf read on the parent, below the dimension's threshold. -/
theorem thirtyThreeBStepLaw_nonserial {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    (g : NonserialGeometry (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)) :
    ThirtyThreeBStepLaw (TwoSidedLeaf.nonserial g) := by
  intro full d hd epsilon he small Q hQ
  let ends := g.twoEnds
  let facts := twoEndsFacts data wf selection full ends
  let cut : TwoSidedCutE data wf selection full g.topEdge g.bottomEdge g.topEdge_fixed
      g.bottomEdge_fixed :=
    TwoSidedCutE.ofFacts full g.topEdge_fixed g.bottomEdge_fixed facts.freeBottom
      facts.freeBottom_new facts.free_inherited facts.leaf_inherited facts.copiedTop
      facts.causal facts.reverse
  let separated := g.Separated d epsilon
  have separatedMeasurable : MeasurableSet separated := g.measurableSet_separated d epsilon
  let factor : Definition73AllEdgeRealAssociatedVariables d
      (Out data wf selection false).incidence → ℝ≥0∞ := separated.indicator 1
  have factorMeasurable : Measurable factor := measurable_one.indicator separatedMeasurable
  let tested : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun state => Q state * factor (leafReader data wf selection d state)
  have testedMeasurable : Measurable tested :=
    hQ.mul (factorMeasurable.comp (measurable_leafReader data wf selection d))
  -- the readback of a leaf carrying the copied boundary
  have readback : ∀ (free : Definition73AllEdgeRealAssociatedVariables d
        (Out data wf selection true).incidence)
      (leaf : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence),
      leaf.1 g.topEdge = copiedBoundary data wf selection full d free
        ⟨g.topEdge, g.topEdge_fixed⟩ →
      leaf.1 g.bottomEdge.1 = copiedBoundary data wf selection full d free
        ⟨g.bottomEdge.1, g.bottomEdge_fixed⟩ →
      leafReader data wf selection d (recoverOriginalCutPair data wf selection d (free, leaf)) =
        leaf := by
    intro free leaf topRead bottomRead
    apply leafReader_recover data wf selection full (free, leaf)
    rintro ⟨edge, fixedEdge⟩
    rcases g.fixed_cases edge fixedEdge with top | bottom
    · have same : (⟨edge, fixedEdge⟩ : Definition73FixedEdge
          (Out data wf selection false).incidence) = ⟨g.topEdge, g.topEdge_fixed⟩ :=
        Subtype.ext top
      rw [same]
      exact topRead
    · have same : (⟨edge, fixedEdge⟩ : Definition73FixedEdge
          (Out data wf selection false).incidence) = ⟨g.bottomEdge.1, g.bottomEdge_fixed⟩ :=
        Subtype.ext bottom
      rw [same]
      exact bottomRead
  -- the fixed-tuple readback of the Case 3 kernel, in ordered-pair form
  have congrPair : ∀ (pair : PhasePoint d × PhasePoint d)
      (P P' : Definition73AllEdgeRealAssociatedVariables d
        (Out data wf selection false).incidence → ℝ≥0∞),
      Measurable P → Measurable P' →
      (∀ leaf : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence,
        leaf.1 g.topEdge = pair.1 → leaf.1 g.bottomEdge.1 = pair.2 → P leaf = P' leaf) →
      ∫⁻ leaf, P leaf ∂g.kernel d epsilon pair = ∫⁻ leaf, P' leaf ∂g.kernel d epsilon pair := by
    intro pair P P' _ _ same
    apply g.kernel_congr epsilon pair
    intro state reads
    have charted := congrArg (g.chart d) reads
    rw [MeasurableEquiv.apply_symm_apply, g.chart_restrict] at charted
    exact same state (congrArg Prod.fst charted) (congrArg Prod.snd charted)
  have law := cut.stepLaw (fun edge fixedEdge => g.fixed_cases edge fixedEdge) (g.kernel d epsilon)
    separated he congrPair
    (fun beta P hP supported => g.fiber_law hd he small beta hP supported)
    testedMeasurable
    (by
      intro free leaf regular topRead bottomRead outside
      have topCopied : leaf.1 g.topEdge = copiedBoundary data wf selection full d free
          ⟨g.topEdge, g.topEdge_fixed⟩ := by
        rw [topRead]
        exact (facts.copiedTop epsilon free regular).symm
      change Q _ * factor (leafReader data wf selection d _) = 0
      rw [readback free leaf topCopied bottomRead]
      simp only [factor, Set.indicator_of_notMem outside, mul_zero])
  -- the restricted kernel on the right
  have restricted : ∀ free : Definition73AllEdgeRealAssociatedVariables d
      (Out data wf selection true).incidence,
      ∫⁻ output, tested output
          ∂twoSidedStepKernel full g.topEdge_fixed g.bottomEdge_fixed (g.kernel d epsilon) free =
        ∫⁻ output, Q output
          ∂(TwoSidedLeaf.nonserial g).stepKernel full d epsilon free := by
    intro free
    change _ = ∫⁻ output, Q output ∂twoSidedStepKernel full g.topEdge_fixed g.bottomEdge_fixed
      ((g.kernel d epsilon).restrict separatedMeasurable) free
    rw [lintegral_twoSidedStepKernel full g.topEdge_fixed g.bottomEdge_fixed _ testedMeasurable,
      lintegral_twoSidedStepKernel full g.topEdge_fixed g.bottomEdge_fixed _ hQ,
      Kernel.restrict_apply, ← lintegral_indicator separatedMeasurable]
    have recoveredMeasurable : Measurable (fun leaf : Definition73AllEdgeRealAssociatedVariables d
        (Out data wf selection false).incidence =>
        recoverOriginalCutPair data wf selection d (free, leaf)) :=
      (measurable_recoverOriginalCutPair data wf selection (d := d)).comp
        (measurable_const.prodMk measurable_id)
    apply congrPair _ _ _ (testedMeasurable.comp recoveredMeasurable)
      ((hQ.comp recoveredMeasurable).indicator separatedMeasurable)
    intro leaf topRead bottomRead
    change Q (recoverOriginalCutPair data wf selection d (free, leaf)) *
        factor (leafReader data wf selection d
          (recoverOriginalCutPair data wf selection d (free, leaf))) = _
    rw [readback free leaf topRead bottomRead]
    by_cases inside : leaf ∈ separated
    · simp only [factor, Set.indicator_of_mem inside, Pi.one_apply, mul_one, Function.comp_apply]
    · simp only [factor, Set.indicator_of_notMem inside, mul_zero]
  simp only [TwoSidedLeaf.separationFactor]
  change ENNReal.ofReal _ * (∫⁻ state, tested state ∂actualSource data wf d epsilon) = _
  rw [law]
  congr 1
  exact lintegral_congr fun free => by rw [restricted free]

/-! ## The single threshold -/

/-- One threshold, fixed from the dimension alone, serves every co-spine. -/
theorem smallB_of_le_threshold {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) {d : ℕ} {epsilon : ℝ}
    (small : epsilon ≤ nonserialThreshold d) : SmallB spine d epsilon := by
  induction spine with
  | leaf _ _ => trivial
  | kept selection step free next ih => exact ih
  | thirtyThreeB selection leaf free next ih =>
      refine ⟨?_, ih⟩
      cases leaf with
      | serial g => trivial
      | nonserial g => exact small
  | normalSelect deletion shape free next ih => exact ih
  | collisionSelect path site kind shape free next ih => exact ih

/-! ## The unconditional composition -/

/-- **Every `{33B}` cut satisfies its one-step law.** -/
theorem thirtyThreeBStepLaw_all {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    (leaf : TwoSidedLeaf (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)) :
    ThirtyThreeBStepLaw leaf := by
  cases leaf with
  | serial g => exact thirtyThreeBStepLaw_serial g
  | nonserial g => exact thirtyThreeBStepLaw_nonserial g

/-- **Extended co-spine composition, unconditionally (Propositions 8.14, 8.18
and 9.3(2)).** For every extended co-spine of a full molecule, geometric
choices exist before the dimension, epsilon and the test such that, in every
dimension at least two, for every positive epsilon below the Case 3
thresholds (none without Case 3 leaves), every schedule and presentation
family, and EVERY measurable nonnegative `Q`, the normalized original
regular source of `Q` times the (9.23) restriction factor (one without Case 3
leaves) is the extended co-spine integral of `Q`. -/
theorem compositionB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (full : data.IsFull) :
    ∃ (choices : ChoicesB spine) (orientations : OrientationsB spine),
      IncomingWitnessB spine choices orientations ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon → SmallB spine d epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state * restrictionB spine d epsilon state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ theta, coSpineIntegralB spine choices full d epsilon theta Q
          ∂selectedAngleMeasureB spine d :=
  compositionB_of_lawful spine (lawfulB_of_laws thirtyThreeBStepLaw_all spine) full

/-- **Without Case 3 leaves**: the plain identity, for every positive epsilon. -/
theorem compositionB_of_serialOnly {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (serialOnly : SerialOnly spine)
    (full : data.IsFull) :
    ∃ (choices : ChoicesB spine) (orientations : OrientationsB spine),
      IncomingWitnessB spine choices orientations ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ theta, coSpineIntegralB spine choices full d epsilon theta Q
          ∂selectedAngleMeasureB spine d := by
  obtain ⟨choices, orientations, incoming, law⟩ := compositionB spine full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he schedule presentations Q hQ
  have one := restrictionB_of_serialOnly spine serialOnly d epsilon
  have plain := law d hd epsilon he (smallB_of_serialOnly spine serialOnly d epsilon) schedule
    presentations Q hQ
  simp only [one, mul_one] at plain
  exact plain

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
