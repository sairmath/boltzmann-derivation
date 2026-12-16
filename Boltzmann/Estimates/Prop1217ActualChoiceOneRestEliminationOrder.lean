module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneRestWordJoint
public import Boltzmann.Estimates.Section14FixedThreePullback
public import Boltzmann.Molecule.ActualFirstCUnitKernel
public import Boltzmann.Molecule.ActualLastCUnitKernel
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# One genuine normal-C elimination with a retained Choice1 head

The current original source is disintegrated by the proved normal-C JOINT
law. Its free argument is the literal actual free reader, so an arbitrary
measurable retained head weight survives the restoration of the C atom.
The original clock/cap indicator descends to that SAME free state. The
every-input first/last-C bound pays the exact fixed-child epsilon factor;
the free factor is retained, including every empty original component.

The second consumer applies this recursion to the SAME original Choice1
rest-word joint law when its complete normal continuation is one singleton
C Three. The co-singleton cut and the native Three are proved from the
recorded complete tally and its original Three. No normalized rest budget,
independent fixed source, or equality of unrelated source measures is an
input. In particular, the head contact gain is not counted a second time.

This is a source-recursion base case, not a proof for every normal tail.
Repeating it requires actual co-singleton normal-C geometry at each current
free ancestor and literal retained-head readback across those ancestors.
The fixed-tail order of a cutting is not asserted to be the original atom
schedule; every source identity below keeps the true scheduled source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutOutputKernelComposition GeneralCutRawStateRecovery TerminalFixedLine
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualNativeFreeSpine ActualNormalCFreeReadback ActualNormalCRecoveredStep
open ActualMixedNormalAngularPrefix ActualRecoveredClockCapDescent
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The complete inherited strict clock domain and all-edge velocity cap.
No original or native empty edge is removed from this test. -/
def q1217ActualClockCapUnit (data : MoleculeData) (d : ℕ)
    (tau : PositiveLayerWidth) (L : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
  {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L}.indicator (fun _ => 1)

private theorem measurable_clock_cap_unit (data : MoleculeData) (d : ℕ)
    (tau : PositiveLayerWidth) (L : ℝ) :
    Measurable (q1217ActualClockCapUnit data d tau L) := by
  apply measurable_const.indicator
  apply MeasurableSet.inter
  · exact (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  · change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d
      data.incidence | ∀ edge, ‖(state.1 edge).2‖ ≤ L}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edge => measurableSet_le
      (((measurable_pi_apply edge).comp measurable_fst).snd.norm) measurable_const

private theorem clock_cap_reader_absorption
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) {d : ℕ} (tau : PositiveLayerWidth) (L : ℝ)
    (original : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    q1217ActualClockCapUnit source d tau L original =
      q1217ActualClockCapUnit
          (generalCutOutputData source wf (Finset.univ.erase site) true) d tau L
          (actualFreeReader source wf site original) *
        q1217ActualClockCapUnit source d tau L original := by
  let S : Finset source.incidence.Atom := Finset.univ.erase site
  let pair := generalCutJointOutputState source wf S
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S original)
  have recovered : recoverOriginalCutPair source wf S d pair = original :=
    recoverOriginalCutPair_read source wf S d original
  have inherited := recovered_clock_cap_indicator_eq_free_mul source wf S full tau L
    pair.1 pair.2
  rw [recovered] at inherited
  exact inherited

private theorem normal_c_weighted_fixed_factor_budget
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : CGeometry source site)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData source wf (Finset.univ.erase site) false).incidence epsilon) *
      (∫⁻ original, W (actualFreeReader source wf site original) *
        q1217ActualClockCapUnit source d tau L original
        ∂actualSource source wf d epsilon) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)) *
      (∫⁻ state, W state *
        q1217ActualClockCapUnit
          (generalCutOutputData source wf (Finset.univ.erase site) true) d tau L state
        ∂actualSource (generalCutOutputData source wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true) d epsilon) := by
  let free := generalCutOutputData source wf (Finset.univ.erase site) true
  let freeWf := generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true
  let U := q1217ActualClockCapUnit source d tau L
  let V := fun state : Definition73AllEdgeRealAssociatedVariables d free.incidence =>
    W state * q1217ActualClockCapUnit free d tau L state
  let K := stepKernel source wf site full kind shape geometry d epsilon
  let mass := fun state : Definition73AllEdgeRealAssociatedVariables d free.incidence =>
    ∫⁻ output, U output ∂K state
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (generalCutOutputData source wf (Finset.univ.erase site) false).incidence epsilon)
  let coefficient := ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
    collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)
  have measurableU : Measurable U := measurable_clock_cap_unit source d tau L
  have measurableV : Measurable V := measurableW.mul (measurable_clock_cap_unit free d tau L)
  have measurableMass : Measurable mass := measurableU.lintegral_kernel
  have joint := lintegral_original_joint_eq_free_step source wf site full kind shape geometry
    (canonicalSchedule wf) (canonicalFamily wf) dimension positive
    ((measurableV.comp measurable_fst).mul (measurableU.comp measurable_snd))
  have law :
      (∫⁻ original, W (actualFreeReader source wf site original) * U original
        ∂actualSource source wf d epsilon) =
      ∫⁻ state, V state * mass state ∂actualSource free freeWf d epsilon := by
    calc
      _ = ∫⁻ original, V (actualFreeReader source wf site original) * U original
          ∂actualSource source wf d epsilon := by
        apply lintegral_congr
        intro original
        dsimp only [V, U]
        rw [mul_assoc, ← clock_cap_reader_absorption source wf site full tau L original]
      _ = ∫⁻ state, ∫⁻ output, V state * U output ∂K state
          ∂actualSource free freeWf d epsilon := joint
      _ = _ := by
        apply lintegral_congr
        intro state
        exact lintegral_const_mul (V state) measurableU
  have unit (state : Definition73AllEdgeRealAssociatedVariables d free.incidence) :
      factor * mass state ≤ coefficient := by
    cases geometry with
    | inl first =>
        exact ActualFirstCUnitKernel.stepKernel_original_clock_cap_unit_bound
          source wf site full kind shape first.val first.property dimension positive
          tau L nonnegative state
    | inr last =>
        exact ActualLastCUnitKernel.stepKernel_original_clock_cap_unit_bound
          source wf site full kind shape last.val last.property dimension positive
          tau L nonnegative state
  change factor * (∫⁻ original, W (actualFreeReader source wf site original) * U original
      ∂actualSource source wf d epsilon) ≤
    coefficient * (∫⁻ state, V state ∂actualSource free freeWf d epsilon)
  rw [law]
  calc
    _ = ∫⁻ state, factor * (V state * mass state)
        ∂actualSource free freeWf d epsilon :=
      (lintegral_const_mul factor (measurableV.mul measurableMass)).symm
    _ ≤ ∫⁻ state, coefficient * V state ∂actualSource free freeWf d epsilon := by
      apply lintegral_mono
      intro state
      calc
        factor * (V state * mass state) = V state * (factor * mass state) := by ac_rfl
        _ ≤ V state * coefficient := mul_le_mul_right (unit state) (V state)
        _ = coefficient * V state := mul_comm _ _
    _ = _ := lintegral_const_mul coefficient measurableV

/-- One CURRENT normal-C cut retains every measurable free-state head
weight and the inherited clock/cap test. Its actual joint source pays the
fixed-child factor and keeps the exact normalized free source. A weight
composed with any literal retained-head reader is therefore allowed; no
reader invariance or independent tail law is assumed by this estimate. -/
theorem q1217_actual_normal_c_retained_head_budget
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ original, W (actualFreeReader source wf site original) *
        q1217ActualClockCapUnit source d tau L original
        ∂actualSource source wf d epsilon) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData source wf (Finset.univ.erase site) true).incidence epsilon) *
        (∫⁻ state, W state *
          q1217ActualClockCapUnit
            (generalCutOutputData source wf (Finset.univ.erase site) true) d tau L state
          ∂actualSource (generalCutOutputData source wf (Finset.univ.erase site) true)
            (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true) d epsilon)) := by
  obtain ⟨_port, schedule, _fixed, _unique, oriented⟩ :=
    ActualNormalCNativeFactory.exists_extreme_native_source source wf site full kind shape
      (canonicalFamily wf)
  have geometry : Nonempty (CGeometry source site) := by
    rcases oriented with top | bottom
    · exact ⟨Sum.inl ⟨schedule, top.2.1⟩⟩
    · exact ⟨Sum.inr ⟨schedule, bottom.2.1⟩⟩
  obtain ⟨geometry⟩ := geometry
  have budget := normal_c_weighted_fixed_factor_budget source wf site full kind shape geometry
    dimension positive tau L nonnegative W measurableW
  let freeFactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (generalCutOutputData source wf (Finset.univ.erase site) true).incidence epsilon)
  let fixedFactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (generalCutOutputData source wf (Finset.univ.erase site) false).incidence epsilon)
  have partition : ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) =
      freeFactor * fixedFactor := by
    rw [← generalCutOutput_associatedEpsilonFactor_mul source wf
      (Finset.univ.erase site) d positive.ne']
    exact ENNReal.ofReal_mul (zpow_nonneg positive.le _)
  rw [partition, mul_assoc]
  exact (mul_le_mul_right budget freeFactor).trans_eq (by
    dsimp only [freeFactor]
    ac_rfl)

private theorem singleton_tail_geometry
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (n n' site : data.incidence.Atom)
    (recorded : T.steps = [(Finset.univ, {n, n'}), ({n, n'}ᶜ, {site})])
    (three : data.incidence.PieceIsThree {n, n'}ᶜ {site}) :
    {n, n'} = Finset.univ.erase site ∧
      (generalCutOutputData data wf {n, n'} false).incidence.PieceIsThree
        Finset.univ Finset.univ := by
  let A : Finset data.incidence.Atom := {n, n'}
  have siteMember : site ∈ Aᶜ :=
    T.piece_subset (Aᶜ, {site}) (by
      rw [recorded, List.mem_cons, List.mem_singleton]
      exact Or.inr rfl) (Finset.mem_singleton_self site)
  have removed : Aᶜ \ {site} = ∅ := by
    have complete := T.complete
    rw [start, recorded] at complete
    change (Finset.univ \ A) \ {site} = ∅ at complete
    simpa only [Finset.compl_eq_univ_sdiff] using complete
  have sole : Aᶜ = {site} := by
    apply Finset.Subset.antisymm
    · intro atom member
      by_contra outside
      have surviving : atom ∈ Aᶜ \ {site} := Finset.mem_sdiff.mpr ⟨member, outside⟩
      rw [removed] at surviving
      exact Finset.notMem_empty atom surviving
    · exact Finset.singleton_subset_iff.mpr siteMember
  have selection : A = Finset.univ.erase site := by
    calc
      A = (Aᶜ)ᶜ := (compl_compl A).symm
      _ = ({site} : Finset data.incidence.Atom)ᶜ :=
        congrArg (fun B : Finset data.incidence.Atom => Bᶜ) sole
      _ = Finset.univ.erase site := by
        rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_singleton_eq_erase]
  let fixed := generalCutOutputData data wf A false
  let atoms := generalCutOutputAtomEquiv data wf A false
  have siteOutside : site ∉ A := Finset.mem_compl.mp siteMember
  let atom := atoms.symm ⟨site, by simp [siteOutside]⟩
  have decoded : (atoms atom).val = site := congrArg Subtype.val (atoms.apply_symm_apply _)
  have nativeWhole : (Finset.univ : Finset fixed.incidence.Atom) = {atom} := by
    ext other
    constructor
    · intro _member
      apply Finset.mem_singleton.mpr
      apply atoms.injective
      apply Subtype.ext
      have member : (atoms other).val ∈ Aᶜ := by simpa using (atoms other).property
      rw [sole] at member
      exact (Finset.mem_singleton.mp member).trans decoded.symm
    · intro _member
      exact Finset.mem_univ other
  have nativeState :
      (Finset.univ.filter (fun other : fixed.incidence.Atom => (atoms other).val ∈ Aᶜ)) =
        Finset.univ := by
    ext other
    have member : (atoms other).val ∈ Aᶜ := by simpa using (atoms other).property
    simp only [Finset.mem_filter, Finset.mem_univ, member, and_self]
  have pull := section14_fixed_three_pullback data wf regular Aᶜ Aᶜ (Finset.Subset.refl _)
  dsimp only at pull
  rw [compl_compl A] at pull
  have nativeThree := pull atom (decoded.symm ▸ siteMember) (decoded.symm ▸ three)
  change fixed.incidence.PieceIsThree
    (Finset.univ.filter (fun other : fixed.incidence.Atom => (atoms other).val ∈ Aᶜ)) {atom}
    at nativeThree
  rw [nativeState, ← nativeWhole] at nativeThree
  exact ⟨selection, nativeThree⟩

/-- The SAME complete Choice1 run with one original normal-C Three tail
produces the normalized budget for its actual correlated rest words. The
head weight is arbitrary and remains on the exact actual free-pair source.
The native Three and the co-singleton selection are conclusions of the
real tally geometry. The chosen schedule is still the original scheduled
source, with its produced descendants prefix and all recovered contacts. -/
theorem q1217_actual_choice_one_single_c_rest_word_budget
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (n n' site : N.data.incidence.Atom)
    (primitive : N.data.incidence.PrimitivePair N.data.layers n n')
    (T : N.data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (recorded : T.steps = [(Finset.univ, {n, n'}), ({n, n'}ᶜ, {site})])
    (three : N.data.incidence.PieceIsThree {n, n'}ᶜ {site})
    (kind : N.data.incidence.atomKind site = .C)
    (p : N.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L) :
    let A : Finset N.data.incidence.Atom := {n, n'}
    let free := generalCutOutputData N.data N.wellFormed A true
    let fixed := generalCutOutputData N.data N.wellFormed A false
    let freeWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let Rest := {line : N.data.incidence.Line //
      line ∉ Set.range (outputOldLine N.data N.wellFormed A true)} → PhasePoint d
    let Native := Definition73AllEdgeRealAssociatedVariables d free.incidence
    let Pair := Native × Definition73AllEdgeRealAssociatedVariables d fixed.incidence
    A = Finset.univ.erase site ∧ fixed.incidence.PieceIsThree Finset.univ Finset.univ ∧
      ∃ schedule : N.data.incidence.Definition73AtomLinearization,
        (∀ atom : N.data.incidence.Atom, schedule.indexOf atom ≤ schedule.indexOf n ↔
          atom ∈ N.data.incidence.descendantsIn Finset.univ n) ∧
        ∀ W : Native → ℝ≥0∞, Measurable W →
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d N.data.incidence epsilon) *
            (∫⁻ spectators : Rest, ∫⁻ native : Native, ∫⁻ pair : Pair,
              W native * q1217ActualClockCapUnit N.data d tau L
                (recoverOriginalCutPair N.data N.wellFormed A d pair)
              ∂q1217ActualChoiceOneRestWordSource N.data N.wellFormed noTwo n n'
                primitive schedule p epsilon (spectators, native)
              ∂actualSource free freeWf d epsilon) ≤
            (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
              collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)) *
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor d free.incidence epsilon) *
              (∫⁻ native : Native, W native * q1217ActualClockCapUnit free d tau L native
                ∂actualSource free freeWf d epsilon)) := by
  intro A free fixed freeWf Rest Native Pair
  obtain ⟨selection, fixedThree⟩ := singleton_tail_geometry N.data N.wellFormed regular
    T start n n' site recorded three
  have head : T.toproposition1217Run.steps.head? = some (Finset.univ, A) := by
    rw [recorded]
    rfl
  obtain ⟨schedule, _sameHead, prefixOrder, _contacts, joint⟩ :=
    q1217_actual_choice_one_original_rest_word_joint M N sourceForests trace regular full noTwo
      n n' primitive T.toproposition1217Run head p dimension positive
  refine ⟨selection, fixedThree, schedule, prefixOrder, ?_⟩
  intro W measurableW
  have measurableU := measurable_clock_cap_unit N.data d tau L
  have identity := joint
    (fun pair : Definition73AllEdgeRealAssociatedVariables d N.data.incidence × Native =>
      W pair.2 * q1217ActualClockCapUnit N.data d tau L pair.1)
    ((measurableW.comp measurable_snd).mul (measurableU.comp measurable_fst))
  rw [← identity]
  have budget := q1217_actual_normal_c_retained_head_budget N.data N.wellFormed site full kind
  dsimp only [actualFreeReader] at budget
  rw [← selection] at budget
  exact budget fixedThree dimension positive tau L nonnegative W measurableW

end

end Boltzmann.HardSphere
