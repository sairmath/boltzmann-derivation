module

public import Boltzmann.Estimates.Section14OriginalTreeActiveTopChart
public import Boltzmann.Estimates.Section14OriginalTreeGaussianReduction
public import Boltzmann.Molecule.Section14OriginalTreeWholeAngular

/-!
# Section 14: angular formula for the actual original retained source

The full active chart is (14.7) under the actual atom permutation. The
existing terminal history chart reconstructs every raw edge and time.
Consequently the whole angular identity is an identity of the existing
fixed-root retained kernel, preserving any measurable full-state test.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory ProbabilityTheory RetainedFixedTopDisintegration
open RegularJointBackwardAssembly BackwardPrefixJoint
open scoped ENNReal

noncomputable section

private theorem mapped_history {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M)
    {Q : Definition73LinePhaseConfiguration d M × Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (top, state) ∂backwardRegularStateKernel schedule path presentations epsilon top) =
      ∫⁻ history, Q (top, terminalStateMeasurableEquiv schedule path presentations history)
        ∂backwardPrefixKernel schedule path presentations epsilon M.atomCount le_rfl top := by
  rw [backwardRegularStateKernel_apply]
  exact lintegral_map (hQ.comp measurable_prodMk_left) (terminalStateMeasurableEquiv schedule path presentations).measurable

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- Every supplied root has the full original atom/free-top source formula,
retaining both the original complete top and the entire original raw state. -/
theorem section14_lintegral_originalTree_top_raw_angular
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (z : PhasePoint d)
    {Q : Lines × State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ free : M.data.incidence.Atom → PhasePoint d,
      let top := M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free
      ∫⁻ state, Q (top, state)
        ∂backwardRegularStateKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon top) =
      ENNReal.ofReal (epsilon ^ (d - 1)) ^ M.data.incidence.atomCount *
        ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
          let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => z) parameters
          realized.2 * Q (realized.1.1,
            terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations realized.1.2)
          ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := by
  let path := (B).wellFormed.linePathWellFormed
  let top := M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero (d := d) z
  have htop : Measurable top := (topSplit path).symm.measurable.comp
    (f := fun free : M.data.incidence.Atom → PhasePoint d =>
      ((fun _ => z), M.section14OriginalTreeFreeTopPhaseEquiv uniqueRoot connected hasAtom allDescendants rhoZero d free))
    (measurable_const.prodMk (M.section14OriginalTreeFreeTopPhaseEquiv uniqueRoot connected hasAtom allDescendants rhoZero d).measurable)
  let law := backwardRegularStateKernel (d := d) schedule path presentations epsilon
  letI : IsSFiniteKernel law := isSFiniteKernel_backwardRegularStateKernel schedule path presentations epsilon
  let F := fun lines : Lines => ∫⁻ state, Q (lines, state) ∂law lines
  have hF : Measurable F := hQ.lintegral_kernel_prod_right' (κ := law)
  let chart := MeasurableEquiv.piCongrLeft (fun _ : M.data.incidence.Atom => PhasePoint d) schedule.atomAt
  have reindex := (volume_measurePreserving_piCongrLeft (fun _ : M.data.incidence.Atom => PhasePoint d) schedule.atomAt).lintegral_comp
    (hF.comp (f := top) htop)
  let joint := fun point : Lines × Definition73GrowingHistoryPrefix d (B).data.incidence M.data.incidence.atomCount =>
    Q (point.1, terminalStateMeasurableEquiv schedule path presentations point.2)
  have hjoint : Measurable joint := hQ.comp
    (f := fun point : Lines × Definition73GrowingHistoryPrefix d (B).data.incidence M.data.incidence.atomCount =>
      (point.1, terminalStateMeasurableEquiv schedule path presentations point.2))
    (measurable_fst.prodMk ((terminalStateMeasurableEquiv schedule path presentations).measurable.comp measurable_snd))
  calc
    _ = ∫⁻ values : Fin M.data.incidence.atomCount → PhasePoint d, F (top (chart values)) := reindex.symm
    _ = ∫⁻ values : Fin M.data.incidence.atomCount → PhasePoint d,
        let active := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
          M.data.incidence.atomCount le_rfl (fun _ => z) values
        ∫⁻ history, joint (active, history)
          ∂backwardPrefixKernel schedule path presentations epsilon M.data.incidence.atomCount le_rfl active := by
      apply lintegral_congr
      intro values
      have chartEq := M.section14OriginalTreeActiveTop_full uniqueRoot connected hasAtom allDescendants rhoZero schedule z values
      exact (congrArg F chartEq.symm).trans
        (mapped_history schedule path presentations epsilon _ hQ)
    _ = _ := M.section14_lintegral_originalTree_whole_angular uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd he M.data.incidence.atomCount le_rfl (fun _ => z) hjoint

/-- The existing retained fixed-root kernel itself has the complete angular
formula at EVERY root phase; no replacement kernel or conditional law is used. -/
theorem section14_lintegral_originalTree_retained_angular
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (z : PhasePoint d)
    {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) ^ M.data.incidence.atomCount *
        ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
          let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => z) parameters
          realized.2 * Q (terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations realized.1.2)
          ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) :=
  (M.section14_lintegral_originalTree_retained uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations epsilon z Q hQ).trans
    (M.section14_lintegral_originalTree_top_raw_angular uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations hd he z
      (Q := fun point => Q point.2) (hQ.comp measurable_snd))

end

end Boltzmann.Molecule.LabeledMolecule
