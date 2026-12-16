module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneRestEliminationOrder
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback
public import Boltzmann.Molecule.ActualNormalOUnitKernel
public import Boltzmann.Molecule.ODeletionAutomaticNormalization
public import Boltzmann.Molecule.ODeletionAtSiteCanonicalConstruction

/-!
# Genuine normal-O source elimination with a retained head weight

The existing kept-O JOINT law retains the complete literal free reader on
the SAME native fiber. The original clock/cap support descends through true
recovery, and its every-input native unit bound pays the actual fixed-child
epsilon factor. Arbitrary measurable weights of the retained free state
remain outside this one kept step, including weights of an original head
read through that current state. No independent normal-tail source replaces
the current copied-boundary kernel.

The public O consumer constructs the certified deletion from the current
well-formed full molecule and its O-kind alone. The second consumer selects
the genuine C geometry or that actual O deletion by the current atom kind.
Both use the exact original/free/fixed epsilon factors and all inherited
clocks, fixed copies and empty components.

This supplies the local source-recursion estimate for an actual singleton
Three fixed child. It does not produce a co-singleton elimination order
from an arbitrary normal free-cut list, identify a cut order with the
original atom schedule, or prove a complete normal-tail budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutOutputKernelComposition GeneralCutRawStateRecovery
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualRecoveredClockCapDescent
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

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
          (freeReader source wf (Finset.univ.erase site) d original) *
        q1217ActualClockCapUnit source d tau L original := by
  let S : Finset source.incidence.Atom := Finset.univ.erase site
  let pair := generalCutJointOutputState source wf S
    (RawIncidence.OvSegment.GeneralCutOriginalFactors.generalCutOriginalState
      wf.linePathWellFormed wf.parentAcyclic S original)
  have recovered : recoverOriginalCutPair source wf S d pair = original :=
    recoverOriginalCutPair_read source wf S d original
  have inherited := recovered_clock_cap_indicator_eq_free_mul source wf S full tau L
    pair.1 pair.2
  rw [recovered] at inherited
  exact inherited

private theorem normal_o_weighted_fixed_factor_budget
    {source target : MoleculeData} (deletion : ODeletion source target)
    (full : source.IsFull)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
      (∫⁻ original, W (freeReader source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d original) *
        q1217ActualClockCapUnit source d tau L original
        ∂actualSource source deletion.sourceWellFormed d epsilon) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)) *
      (∫⁻ state, W state * q1217ActualClockCapUnit
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true) d tau L state
        ∂actualSource (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
          (generalCutOutputData_wellFormed source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true) d epsilon) := by
  let wf := deletion.sourceWellFormed
  let site := deletion.site.atom
  let free := generalCutOutputData source wf (Finset.univ.erase site) true
  let freeWf := generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true
  let U := q1217ActualClockCapUnit source d tau L
  let V := fun state : Definition73AllEdgeRealAssociatedVariables d free.incidence =>
    W state * q1217ActualClockCapUnit free d tau L state
  let K := normalStepKernel deletion full shape d epsilon
  let mass := fun state : Definition73AllEdgeRealAssociatedVariables d free.incidence =>
    ∫⁻ output, U output ∂K state
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (generalCutOutputData source wf (Finset.univ.erase site) false).incidence epsilon)
  let coefficient := ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
    collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)
  have measurableU : Measurable U := measurable_clock_cap_unit source d tau L
  have measurableV : Measurable V := measurableW.mul (measurable_clock_cap_unit free d tau L)
  have measurableMass : Measurable mass := measurableU.lintegral_kernel
  have joint := lintegral_normalStep_joint_readback deletion full d epsilon shape
    (fun pair => V pair.1 * U pair.2)
    ((measurableV.comp measurable_fst).mul (measurableU.comp measurable_snd))
  have law :
      (∫⁻ original, W (freeReader source wf (Finset.univ.erase site) d original) * U original
        ∂actualSource source wf d epsilon) =
      ∫⁻ state, V state * mass state ∂actualSource free freeWf d epsilon := by
    calc
      _ = ∫⁻ original, V (freeReader source wf (Finset.univ.erase site) d original) * U original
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
      factor * mass state ≤ coefficient :=
    ActualNormalOUnitKernel.normalStepKernel_original_clock_cap_unit_bound
      deletion full shape dimension positive tau L nonnegative state
  change factor * (∫⁻ original, W (freeReader source wf (Finset.univ.erase site) d original) * U original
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

private theorem normal_o_retained_head_budget_of_deletion
    {source target : MoleculeData} (deletion : ODeletion source target)
    (full : source.IsFull)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ original, W (freeReader source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d original) *
        q1217ActualClockCapUnit source d tau L original
        ∂actualSource source deletion.sourceWellFormed d epsilon) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true).incidence epsilon) *
        (∫⁻ state, W state * q1217ActualClockCapUnit
          (generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true) d tau L state
          ∂actualSource (generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true)
            (generalCutOutputData_wellFormed source deletion.sourceWellFormed
              (Finset.univ.erase deletion.site.atom) true) d epsilon)) := by
  have budget := normal_o_weighted_fixed_factor_budget deletion full shape
    dimension positive tau L nonnegative W measurableW
  let freeFactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence epsilon)
  let fixedFactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence epsilon)
  have partition : ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) =
      freeFactor * fixedFactor := by
    rw [← generalCutOutput_associatedEpsilonFactor_mul source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) d positive.ne']
    exact ENNReal.ofReal_mul (zpow_nonneg positive.le _)
  rw [partition, mul_assoc]
  exact (mul_le_mul_right budget freeFactor).trans_eq (by
    dsimp only [freeFactor]
    ac_rfl)

/-- Current full well-formed O geometry produces the certified deletion;
its SAME parent/free joint law pays one actual normal Three factor while
retaining arbitrary measurable head weight and complete free support. -/
theorem q1217_actual_normal_o_retained_head_budget
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .O)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ original, W (freeReader source wf (Finset.univ.erase site) d original) *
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
  let selected : source.incidence.OAtom := ⟨site, kind⟩
  let surgerySite := oDeletionSiteOfOAtom source wf selected
  let result := canonicalODeletionAtSiteResult source surgerySite wf
    (oDeletionSiteOfOAtom_spliceAdmissible_of_full source wf full selected)
  have siteRead : result.deletion.site.atom = site := by
    rw [result.deletion_site]
    rfl
  have budget := normal_o_retained_head_budget_of_deletion result.deletion full
  rw [siteRead] at budget
  exact budget shape dimension positive tau L nonnegative W measurableW

/-- The actual current fixed singleton Three chooses its own C/O normal
source step. C extreme geometry and O certified surgery are both produced;
the output retains the same literal free reader, all clocks and caps, and
the exact free normalization. No factory, source law, or numerical success
condition is supplied by the caller. -/
theorem q1217_actual_normal_singleton_retained_head_budget
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ original, W (freeReader source wf (Finset.univ.erase site) d original) *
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
  cases kind : source.incidence.atomKind site with
  | C =>
      exact q1217_actual_normal_c_retained_head_budget source wf site full kind shape
        dimension positive tau L nonnegative W measurableW
  | O =>
      exact q1217_actual_normal_o_retained_head_budget source wf site full kind shape
        dimension positive tau L nonnegative W measurableW

end

end Boltzmann.HardSphere
