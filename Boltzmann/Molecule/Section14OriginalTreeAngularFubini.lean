module

public import Boltzmann.Molecule.Section14OriginalTreeAngularStepIntegral
public import Boltzmann.Molecule.Section14OriginalTreeActiveIntegral

/-!
# Section 14: one actual finite angular recursion under the whole free-input volume

Native finite phase volume is split at the actual last index. The proved
same-background angular step holds for every earlier free tuple. Tonelli
then moves only the independent native angular triple outside the earlier
inputs; the complete dependent backward-history kernel stays intact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory ProbabilityTheory BackwardPrefixSuccessor BackwardPrefixJoint
open scoped ENNReal

noncomputable section

private theorem native_parameters {d : ℕ}
    {F : ℝ × (HardSphere.CollisionNormal d × Velocity d) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
      F (time, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d) =
      ∫⁻ parameters, F parameters
        ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) := by
  symm
  refine (lintegral_prod _ hF.aemeasurable).trans ?_
  apply lintegral_congr
  intro time
  exact lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable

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
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- Exact actual finite angular recursion: the remaining free-input
integral is the previous actual prefix at the recovered background, tested
by the complete original continuation. No source identity is assumed. -/
theorem section14_lintegral_originalTree_active_angular_succ
    (index : Fin M.data.incidence.atomCount) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (base : Lines)
    {Q : Definition73LinePhaseConfiguration d (B).data.incidence ×
      Definition73GrowingHistoryPrefix d (B).data.incidence (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let owners := actualBottomOwnerPair schedule presentations index
    (∫⁻ values : Fin (index.val + 1) → PhasePoint d,
      let top := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) base values
      ∫⁻ history, Q (top, history)
        ∂backwardPrefixKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) top) =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ parameters : Parameters,
        let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations index epsilon base parameters
        let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
        draw.2.2 * ∫⁻ earlier : Fin index.val → PhasePoint d,
          let previous := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
            (Nat.le_of_lt index.isLt) updated earlier
          ∫⁻ past,
            Q (M.section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
              index epsilon base parameters (previous, past))
            ∂backwardPrefixKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon index.val
              (Nat.le_of_lt index.isLt) previous
        ∂volume ∂angularVolume := by
  let A := Fin index.val → PhasePoint d
  let X := A × Parameters
  let Past := Definition73GrowingHistoryPrefix d (B).data.incidence index.val
  let owners := actualBottomOwnerPair schedule presentations index
  let law := backwardPrefixKernel (d := d) schedule (B).wellFormed.linePathWellFormed presentations epsilon index.val
    (Nat.le_of_lt index.isLt)
  letI : IsSFiniteKernel law := isSFiniteKernel_backwardPrefixKernel schedule (B).wellFormed.linePathWellFormed
    presentations epsilon index.val (Nat.le_of_lt index.isLt)
  let draw := fun parameters : Parameters => M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index epsilon base parameters
  have hdraw : Measurable draw :=
    (M.measurable_section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      index epsilon).comp (f := fun parameters : Parameters => (base, parameters))
      (measurable_const.prodMk measurable_id)
  let updated := fun parameters : Parameters =>
    Function.update (Function.update base owners.1 (draw parameters).2.1.2.1) owners.2 (draw parameters).2.1.2.2
  have hupdated : Measurable updated := by dsimp only [updated]; fun_prop
  let previous := fun input : X => M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero
    schedule index.val (Nat.le_of_lt index.isLt) (updated input.2) input.1
  have hprevious : Measurable previous :=
    (M.measurable_section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
      index.val (Nat.le_of_lt index.isLt)).comp
      (f := fun input : X => (updated input.2, input.1)) ((hupdated.comp measurable_snd).prodMk measurable_fst)
  let observation := fun input : X × Past => M.section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index epsilon base input.1.2 (previous input.1, input.2)
  have hobservation : Measurable observation :=
    (M.measurable_section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      index epsilon base).comp
      (f := fun input : X × Past => (input.1.2, (previous input.1, input.2)))
      (measurable_fst.snd.prodMk ((hprevious.comp measurable_fst).prodMk measurable_snd))
  let kernel : Kernel X Past := law.comap previous hprevious
  let integral := fun input : X => ∫⁻ past, Q (observation (input, past)) ∂kernel input
  have hintegral : Measurable integral :=
    (hQ.comp (f := observation) hobservation).lintegral_kernel_prod_right' (κ := kernel)
  let T := fun input : X => (draw input.2).2.2 * integral input
  have hT : Measurable T := (hdraw.snd.snd.comp measurable_snd).mul hintegral
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  have pointwise (earlier : A) :
      (∫⁻ phase : PhasePoint d,
        let top := Function.update
          (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
            (Nat.le_of_lt index.isLt) base earlier)
          (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase
        ∫⁻ history, Q (top, history)
          ∂backwardPrefixKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (index.val + 1)
            (Nat.succ_le_of_lt index.isLt) top) = c * ∫⁻ parameters : Parameters, T (earlier, parameters) ∂angularVolume :=
    (M.section14_lintegral_originalTree_active_free_step uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index hd he base earlier hQ).trans
      (congrArg (fun value : ℝ≥0∞ => c * value)
        (native_parameters (hT.comp measurable_prodMk_left)))
  calc
    _ = ∫⁻ earlier : A,
        ∫⁻ phase : PhasePoint d,
          let top := Function.update
            (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
              (Nat.le_of_lt index.isLt) base earlier)
            (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase
          ∫⁻ history, Q (top, history)
            ∂backwardPrefixKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (index.val + 1)
              (Nat.succ_le_of_lt index.isLt) top :=
      M.section14_lintegral_originalTree_active_succ uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        epsilon index base hQ
    _ = ∫⁻ earlier : A, c * ∫⁻ parameters : Parameters, T (earlier, parameters) ∂angularVolume := lintegral_congr pointwise
    _ = c * ∫⁻ earlier : A, ∫⁻ parameters : Parameters, T (earlier, parameters) ∂angularVolume :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = c * ∫⁻ parameters : Parameters, ∫⁻ earlier : A, T (earlier, parameters) ∂volume ∂angularVolume :=
      congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_lintegral_swap hT.aemeasurable)
    _ = _ := by
      apply congrArg (fun value : ℝ≥0∞ => c * value)
      apply lintegral_congr
      intro parameters
      exact lintegral_const_mul' _ _ (show (draw parameters).2.2 ≠ ⊤ from ENNReal.ofReal_ne_top)

end

end Boltzmann.Molecule.LabeledMolecule
