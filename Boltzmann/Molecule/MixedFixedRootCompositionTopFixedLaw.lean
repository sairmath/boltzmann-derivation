module

public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedFiber

/-!
# The fixed-top composition law (Stage B)

Locked arXiv:2408.07818v3, Proposition 8.14, Definition 8.16/(8.7) and
Proposition 8.18 (printed pp. 72--74), for sources whose fixed ends are all
top ends, and the Section 14 root convention (printed p. 169).

* `retainedFixedTopKernel_eq_of_choices`: at positive epsilon the retained
  fixed-top kernel does not depend on the schedule or the presentation family
  (both backward laws are the Dirac mass at the same regular state, or zero).
* `topStep_law`: one childless cut step, at EVERY fixed tuple. The native
  complementary volume of the source splits into those of the two outputs;
  the only interchange is the s-finite Tonelli swap of the fixed output's
  complementary volume with the free output's backward law; then `topFiber`.
* `mixedFixedRootCompositionTopFixed`: the target statement, by induction on
  the spine.
* `section14TopFixed`: for the Section 14 root boundary the maximal spine is
  complete and its composition kernel `K_B` equals the retained fixed-top
  kernel for every schedule and presentation family, hence the whole joint
  measures with native fixed-top volume agree (`section14TopFixedKernel_joint`),
  and both equal the original regular joint law read at its fixed top
  (`section14TopFixedKernel_joint_source`).

Not claimed: any signed, `L¹`, positive/negative, forest/class or
orbit statement, any estimate, or any fixed-bottom/two-sided law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootCompositionTopFixed

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery ActualNativeFreeSpine ActualProfileCutTree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open RegularJointBackwardAssembly BackwardRawTopReadback Section14BackwardFixedPoint
open MixedFixedRootComposition
open scoped ENNReal

noncomputable section

private instance phaseVolume_sigmaFinite (d : ℕ) :
    SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance complementTopVolume_sigmaFinite {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) :
    SigmaFinite (volume : Measure (ComplementTopPhase d hpath)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Measurable parameter integration against a comapped s-finite kernel. -/
private theorem measurable_parameter_lintegral
    {A B Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (kernel : Kernel B Y) [IsSFiniteKernel kernel]
    (input : A → B) (hinput : Measurable input)
    {test : A × Y → ℝ≥0∞} (htest : Measurable test) :
    Measurable (fun a => ∫⁻ y, test (a, y) ∂kernel (input a)) := by
  let shifted := kernel.comap input hinput
  letI : IsSFiniteKernel shifted := by
    dsimp only [shifted]
    infer_instance
  exact htest.lintegral_kernel_prod_right' (κ := shifted)

/-! ## Schedule and presentation independence -/

/-- At positive epsilon the backward raw law does not depend on the schedule
or on the presentation family. -/
theorem backwardRegularStateKernel_eq_of_choices {M : RawIncidence} {d : ℕ}
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (firstFamily secondFamily : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) :
    backwardRegularStateKernel (d := d) first hpath firstFamily epsilon =
      backwardRegularStateKernel second hpath secondFamily epsilon := by
  apply Kernel.ext
  intro top
  by_cases realized : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      originalTopReader hpath state = top ∧
        ∀ atom, state ∈ (firstFamily atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, htop, regular⟩ := realized
    rw [← htop, backwardRegularStateKernel_at_contact_state first hpath firstFamily he state regular,
      backwardRegularStateKernel_at_contact_state second hpath secondFamily he state
        ((allRegular_iff_of_presentations hpath firstFamily secondFamily epsilon state).mp regular)]
  · have absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
        originalTopReader hpath state = top ∧
          ∀ atom, state ∈ (secondFamily atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, htop, regular⟩
      exact realized ⟨state, htop,
        (allRegular_iff_of_presentations hpath firstFamily secondFamily epsilon state).mpr regular⟩
    rw [backwardRegularStateKernel_eq_zero_of_no_contact first hpath firstFamily he top realized,
      backwardRegularStateKernel_eq_zero_of_no_contact second hpath secondFamily he top absent]

/-- At positive epsilon the retained fixed-top kernel does not depend on the
schedule or on the presentation family. -/
theorem retainedFixedTopKernel_eq_of_choices {M : RawIncidence} {d : ℕ}
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (firstFamily secondFamily : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) :
    retainedFixedTopKernel (d := d) first hpath firstFamily epsilon =
      retainedFixedTopKernel second hpath secondFamily epsilon := by
  unfold retainedFixedTopKernel
  rw [backwardRegularStateKernel_eq_of_choices first second hpath firstFamily secondFamily he]

/-- Stage A's one-sided top kernel is the retained fixed-top kernel of the
canonical choices at the top restriction of the supplied tuple. -/
theorem fixedSideKernel_top_eq (target : MoleculeData) (twf : target.WellFormed)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    fixedSideKernel target twf presentations .top d epsilon fixed =
      retainedFixedTopKernel (canonicalSchedule twf) twf.linePathWellFormed presentations epsilon
        (fun edge => fixed ⟨edge.1.1, edge.2⟩) := rfl

/-! ## One childless cut step -/

section Step

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)
local notation "awf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
local notation "lwf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)

/-- **One childless cut step at EVERY fixed tuple.** The composition of the
free output's native top law at its inherited fixed input and the fixed
single-atom leaf's native top law at the copied boundary of the SAME free
state, with recovery, is the source's native top law. -/
theorem topStep_law (childless : Childless data site) (fixedAreTop : FixedEndsAreTop data)
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    topStepKernel data wf S d
        (fixedSideKernel (generalCutOutputData data wf S true) awf (canonicalFamily awf)
          .top d epsilon)
        (fixedSideKernel (generalCutOutputData data wf S false) lwf (canonicalFamily lwf)
          .top d epsilon) fixed =
      fixedSideKernel data wf (canonicalFamily wf) .top d epsilon fixed := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule awf) freePath
    (canonicalFamily awf) epsilon
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule lwf) fixedPath
    (canonicalFamily lwf) epsilon
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule wf) hp
    (canonicalFamily wf) epsilon
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d) (canonicalSchedule lwf) fixedPath
    (canonicalFamily lwf) epsilon
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [lintegral_topStepKernel data wf S d _ _ fixed hQ, fixedSideKernel_top_eq,
    fixedSideKernel_top_eq]
  -- the copied boundary reader of the leaf
  let leafTop : Definition73AllEdgeRealAssociatedVariables d (OutT) → FixedTopPhase d (OutF) :=
    fun free edge => copiedBoundaryAt data wf S d fixed free ⟨edge.1.1, edge.2⟩
  have hLeafTop : Measurable leafTop :=
    Measurable.of_eval fun edge =>
      (measurable_pi_apply _).comp (measurable_copiedBoundaryAt data wf S fixed)
  have hRecover : Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF) =>
        Q (recoverOriginalCutPair data wf S d pair)) :=
    hQ.comp (measurable_recoverOriginalCutPair data wf S d)
  have hInner : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      Measurable (fun leaf => Q (recoverOriginalCutPair data wf S d (free, leaf))) :=
    fun free => hRecover.comp (measurable_const.prodMk measurable_id)
  have hOuter : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
        ∂retainedFixedTopKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf) epsilon
          (leafTop free)) :=
    measurable_parameter_lintegral _ leafTop hLeafTop hRecover
  have hSwap : ∀ otherA : ComplementTopPhase d freePath,
      AEMeasurable (Function.uncurry fun (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
          (otherL : ComplementTopPhase d fixedPath) =>
            ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
              ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf)
                epsilon ((topSplit fixedPath).symm (leafTop free, otherL)))
        ((backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          ((topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), otherA))).prod
          (volume : Measure (ComplementTopPhase d fixedPath))) := by
    intro otherA
    have hinput : Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
        ComplementTopPhase d fixedPath => (topSplit fixedPath).symm (leafTop pair.1, pair.2)) :=
      (topSplit fixedPath).symm.measurable.comp
        ((hLeafTop.comp measurable_fst).prodMk measurable_snd)
    exact (measurable_parameter_lintegral _ _ hinput
      (hRecover.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).aemeasurable
  have hSource : Measurable (fun otherX : ComplementTopPhase d hp =>
      ∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) hp (canonicalFamily wf)
        epsilon ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩), otherX))) :=
    hQ.lintegral_kernel.comp
      ((topSplit hp).symm.measurable.comp (measurable_const.prodMk measurable_id))
  calc (∫⁻ free, ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
          ∂retainedFixedTopKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf) epsilon
            (leafTop free)
          ∂retainedFixedTopKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
            (fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩))
      = ∫⁻ otherA, ∫⁻ free, ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
          ∂retainedFixedTopKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf) epsilon
            (leafTop free)
          ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
            ((topSplit freePath).symm
              ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), otherA))
          ∂(volume : Measure (ComplementTopPhase d freePath)) :=
        lintegral_retainedFixedTopKernel _ _ _ _ _ hOuter
    _ = ∫⁻ otherA, ∫⁻ free, ∫⁻ otherL, ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
          ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf)
            epsilon ((topSplit fixedPath).symm (leafTop free, otherL))
          ∂(volume : Measure (ComplementTopPhase d fixedPath))
          ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
            ((topSplit freePath).symm
              ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), otherA))
          ∂(volume : Measure (ComplementTopPhase d freePath)) := by
        apply lintegral_congr
        intro otherA
        apply lintegral_congr
        intro free
        exact lintegral_retainedFixedTopKernel _ _ _ _ _ (hInner free)
    _ = ∫⁻ otherA, ∫⁻ otherL, ∫⁻ free, ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
          ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf)
            epsilon ((topSplit fixedPath).symm (leafTop free, otherL))
          ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
            ((topSplit freePath).symm
              ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), otherA))
          ∂(volume : Measure (ComplementTopPhase d fixedPath))
          ∂(volume : Measure (ComplementTopPhase d freePath)) := by
        apply lintegral_congr
        intro otherA
        exact lintegral_lintegral_swap (hSwap otherA)
    _ = ∫⁻ otherA, ∫⁻ otherL, ∫⁻ state, Q state
          ∂backwardRegularStateKernel (canonicalSchedule wf) hp (canonicalFamily wf) epsilon
            ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
              (childlessComplementTopSplit data wf site childless d).symm (otherA, otherL)))
          ∂(volume : Measure (ComplementTopPhase d fixedPath))
          ∂(volume : Measure (ComplementTopPhase d freePath)) := by
        apply lintegral_congr
        intro otherA
        apply lintegral_congr
        intro otherL
        exact (topFiber data wf site childless fixedAreTop he fixed otherA otherL hQ).symm
    _ = ∫⁻ otherX, ∫⁻ state, Q state
          ∂backwardRegularStateKernel (canonicalSchedule wf) hp (canonicalFamily wf) epsilon
            ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩), otherX))
          ∂(volume : Measure (ComplementTopPhase d hp)) :=
        (lintegral_original_eq_childlessComplementTopSplit data wf site childless hSource).symm
    _ = _ := (lintegral_retainedFixedTopKernel _ _ _ _ _ hQ).symm

end Step

/-! ## The spine law -/

/-- **Every fixed-top spine reproduces the source's native top law** at every
fixed tuple, positive epsilon and dimension. -/
theorem topSpineKernel_eq_fixedSideKernel {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : TopSpine tree) (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    FixedEndsAreTop data →
      topSpineKernel spine d epsilon = fixedSideKernel data wf (canonicalFamily wf) .top d epsilon := by
  induction spine with
  | leaf data wf =>
      intro _
      rfl
  | @peel data wf site childless free next ih =>
      intro fixedAreTop
      have nextEq := ih (freeOutput_fixedEndsAreTop data wf site fixedAreTop)
      change topStepKernel data wf (Finset.univ.erase site) d (topSpineKernel next d epsilon)
          (fixedSideKernel _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            (canonicalFamily
              (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))
            .top d epsilon) = _
      rw [nextEq]
      apply Kernel.ext
      intro fixed
      exact topStep_law data wf site childless fixedAreTop he fixed

/-- **The Stage B composition (Propositions 8.14 and 8.18 for a fixed-top
source, every fixed tuple).** -/
theorem mixedFixedRootCompositionTopFixed : MixedFixedRootCompositionTopFixedStatement := by
  intro data wf tree spine fixedAreTop d epsilon he schedule presentations fixed
  rw [topSpineKernel_eq_fixedSideKernel spine d he fixedAreTop, fixedSideKernel_top_eq,
    retainedFixedTopKernel_eq_of_choices (canonicalSchedule wf) schedule wf.linePathWellFormed
      (canonicalFamily wf) presentations he]

/-! ## The maximal spine -/

/-- The fixed output of a single-site cut has exactly one atom. -/
theorem leaf_atomCount (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom) :
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.atomCount = 1 := by
  have card := Fintype.card_congr
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false)
  rw [Identity.card, Fintype.card_subtype] at card
  have filtered : (Finset.univ.filter fun atom : data.incidence.Atom =>
      decide (atom ∈ Finset.univ.erase site) = false) = {site} := by
    ext atom
    simp
  rw [filtered, Finset.card_singleton] at card
  exact card

theorem maximalTopSpine_complete_le (n : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed), data.incidence.atomCount ≤ n →
      (maximalTopSpine data wf).2.Complete := by
  induction n with
  | zero =>
      intro data wf bound
      rw [maximalTopSpine, dite_eq_right (by omega)]
      change data.incidence.atomCount ≤ 1
      omega
  | succ n ih =>
      intro data wf bound
      rw [maximalTopSpine]
      by_cases large : 2 ≤ data.incidence.atomCount
      · rw [dite_eq_left large]
        exact ih (generalCutOutputData data wf
            (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) true)
          (generalCutOutputData_wellFormed data wf
            (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) true)
          (by
            have := erase_free_atomCount data wf ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)
            omega)
      · rw [dite_eq_right large]
        change data.incidence.atomCount ≤ 1
        omega

/-- **The maximal spine is complete**: it peels every molecule down to at
most one atom. -/
theorem maximalTopSpine_complete (data : MoleculeData) (wf : data.WellFormed) :
    (maximalTopSpine data wf).2.Complete :=
  maximalTopSpine_complete_le data.incidence.atomCount data wf le_rfl

theorem maximalTopSpine_steps_le (n : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed), data.incidence.atomCount ≤ n →
      0 < data.incidence.atomCount →
      (maximalTopSpine data wf).2.steps + 1 = data.incidence.atomCount := by
  induction n with
  | zero =>
      intro data wf bound positive
      omega
  | succ n ih =>
      intro data wf bound positive
      rw [maximalTopSpine]
      by_cases large : 2 ≤ data.incidence.atomCount
      · rw [dite_eq_left large]
        have count := erase_free_atomCount data wf ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)
        have next := ih (generalCutOutputData data wf
            (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) true)
          (generalCutOutputData_wellFormed data wf
            (Finset.univ.erase ((canonicalSchedule wf).atomAt ⟨0, by omega⟩)) true)
          (by omega) (by omega)
        change (maximalTopSpine _ _).2.steps + 1 + 1 = _
        omega
      · rw [dite_eq_right large]
        change 0 + 1 = data.incidence.atomCount
        omega

/-- **The maximal spine cuts off every atom but one**, one genuine cut per
atom. -/
theorem maximalTopSpine_steps (data : MoleculeData) (wf : data.WellFormed)
    (positive : 0 < data.incidence.atomCount) :
    (maximalTopSpine data wf).2.steps + 1 = data.incidence.atomCount :=
  maximalTopSpine_steps_le data.incidence.atomCount data wf le_rfl positive

/-! ## The Section 14 root boundary -/

section Section14

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

/-- **`K_B` is the retained fixed-top kernel of the root boundary** at every
fixed tuple, for EVERY schedule and presentation family (in particular the
canonical last schedule and the canonical presentations of the Section 14
row), at every dimension and positive epsilon. -/
theorem section14TopFixedKernel_eq (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations :
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily) :
    section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon =
      retainedFixedTopKernel schedule
        (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed
        presentations epsilon := by
  apply Kernel.ext
  intro fixedTop
  change topSpineKernel (maximalTopSpine _
      (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed).2 d epsilon
      (fixedTopToAllFixed _ (section14RootBoundary_fixedEndsAreTop M uniqueRoot connected hasAtom)
        fixedTop) = _
  rw [mixedFixedRootCompositionTopFixed _
    (section14RootBoundary_fixedEndsAreTop M uniqueRoot connected hasAtom) d epsilon he
    schedule presentations]
  rfl

/-- **The whole joint measures agree** (ROOT's requirement): native volume on
the literal fixed-top tuple composed with `K_B` equals native volume composed
with the retained fixed-top kernel of the root boundary. -/
theorem section14TopFixedKernel_joint (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations :
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily) :
    (volume : Measure (FixedTopPhase d
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence)) ⊗ₘ
        section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon =
      (volume : Measure (FixedTopPhase d
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence)) ⊗ₘ
        retainedFixedTopKernel schedule
          (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed
          presentations epsilon := by
  rw [section14TopFixedKernel_eq M uniqueRoot connected hasAtom d he schedule presentations]

/-- The same joint measure is the original regular joint law of the root
boundary, read at its literal fixed top together with the complete state. -/
theorem section14TopFixedKernel_joint_source {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon)
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations :
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
        (fun state => (fixedTopReader state, state)) =
      (volume : Measure (FixedTopPhase d
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence)) ⊗ₘ
        section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon := by
  rw [section14TopFixedKernel_eq M uniqueRoot connected hasAtom d he schedule presentations]
  exact joint_map_retainedFixedTop_eq_compProd schedule
    (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed
    presentations hd he

end Section14

/-- **The Section 14 target holds.** -/
theorem section14TopFixed : Section14TopFixedStatement := by
  intro M uniqueRoot connected hasAtom
  refine ⟨maximalTopSpine_complete _ _, ?_⟩
  intro d epsilon he schedule presentations
  exact section14TopFixedKernel_eq M uniqueRoot connected hasAtom d he schedule presentations

end

end Boltzmann.Molecule.MixedFixedRootCompositionTopFixed
