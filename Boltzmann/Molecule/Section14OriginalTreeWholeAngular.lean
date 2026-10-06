module

public import Boltzmann.Molecule.Section14OriginalTreeAngularFubini

/-!
# Section 14: the whole finite original-tree angular source identity

Induction on the actual bounded schedule applies the proved finite-source
successor equation. The angular law is the ordinary finite product of
native time/full-sphere/velocity measures; the deterministic reconstruction
retains the complete original top, history, signed clocks and all fluxes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory ProbabilityTheory BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixBase
open scoped ENNReal

noncomputable section

private theorem pi_snoc {X : Type*} [MeasurableSpace X] (mu : Measure X) [SigmaFinite mu]
    (count : ℕ) {F : (Fin (count + 1) → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ values, F values ∂Measure.pi (fun _ : Fin (count + 1) => mu)) =
      ∫⁻ last : X, ∫⁻ earlier : Fin count → X, F (Fin.snoc earlier last)
        ∂Measure.pi (fun _ : Fin count => mu) ∂mu := by
  let chart := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (count + 1) => X) (Fin.last count)
  have preserving := (measurePreserving_piFinSuccAbove (fun _ : Fin (count + 1) => mu) (Fin.last count)).symm
  calc
    _ = ∫⁻ pair : X × (Fin count → X), F (chart.symm pair)
        ∂mu.prod (Measure.pi (fun _ : Fin count => mu)) := (preserving.lintegral_comp hF).symm
    _ = ∫⁻ last : X, ∫⁻ earlier : Fin count → X, F (chart.symm (last, earlier))
        ∂Measure.pi (fun _ : Fin count => mu) ∂mu := lintegral_prod _ (hF.comp chart.symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro last
      apply lintegral_congr
      intro earlier
      exact congrArg F (Fin.insertNth_last' last earlier)

private theorem native_zero {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bound : 0 ≤ M.atomCount) (base : Definition73LinePhaseConfiguration d M)
    {Q : Definition73LinePhaseConfiguration d M × Definition73GrowingHistoryPrefix d M 0 → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ _ : Fin 0 → PhasePoint d, ∫⁻ history, Q (base, history)
      ∂backwardPrefixKernel schedule path presentations epsilon 0 bound base) = Q (base, backwardZeroHistory path base) := by
  have source : (∫⁻ history, Q (base, history)
      ∂backwardPrefixKernel schedule path presentations epsilon 0 bound base) = Q (base, backwardZeroHistory path base) :=
    Kernel.lintegral_deterministic' (measurable_backwardZeroHistory path) (hQ.comp measurable_prodMk_left)
  calc
    _ = ∫⁻ _ : Fin 0 → PhasePoint d, Q (base, backwardZeroHistory path base) := lintegral_congr fun _ => source
    _ = _ := by rw [lintegral_const, volume_pi, Measure.pi_empty_univ, mul_one]

private theorem empty_angular {X : Type*} [MeasurableSpace X] (mu : Measure X) (c value : ℝ≥0∞) :
    c ^ 0 * (∫⁻ _ : Fin 0 → X, 1 * value ∂Measure.pi (fun _ : Fin 0 => mu)) = value := by
  simp only [pow_zero, one_mul, lintegral_const, Measure.pi_empty_univ, mul_one]

private theorem snoc_formula {X Y : Type*} {count : ℕ}
    (F : (Fin (count + 1) → X) → Y) (R : (Fin count → X) → X → Y)
    (equation : ∀ parameters, F parameters = R (fun index => parameters index.castSucc) (parameters (Fin.last count)))
    (earlier : Fin count → X) (last : X) : F (Fin.snoc earlier last) = R earlier last := by
  rw [equation]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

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

/-- The WHOLE actual finite backward prefix, integrated over precisely its
original active free inputs, is the native finite angular product with
the complete reconstructed joint test and all original fluxes. -/
theorem section14_lintegral_originalTree_whole_angular
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) (base : Lines)
    {Q : Definition73LinePhaseConfiguration d (B).data.incidence ×
      Definition73GrowingHistoryPrefix d (B).data.incidence count → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ values : Fin count → PhasePoint d,
      let top := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule count bound base values
      ∫⁻ history, Q (top, history)
        ∂backwardPrefixKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon count bound top) =
      ENNReal.ofReal (epsilon ^ (d - 1)) ^ count * ∫⁻ parameters : Fin count → Parameters,
        let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          epsilon count bound base parameters
        realized.2 * Q realized.1
        ∂Measure.pi (fun _ : Fin count => angularVolume) := by
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  induction count generalizing base with
  | zero =>
      exact (native_zero schedule (B).wellFormed.linePathWellFormed presentations epsilon bound base hQ).trans
        (empty_angular angularVolume c (Q (base, backwardZeroHistory (B).wellFormed.linePathWellFormed base))).symm
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let oldBound := Nat.le_trans (Nat.le_succ count) bound
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := fun parameters : Parameters => M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index epsilon base parameters
      let updated := fun parameters : Parameters =>
        Function.update (Function.update base owners.1 (draw parameters).2.1.2.1) owners.2 (draw parameters).2.1.2.2
      let previous := fun (parameters : Parameters) (earlier : Fin count → Parameters) =>
        M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          epsilon count oldBound (updated parameters) earlier
      let continuation := fun (parameters : Parameters) =>
        M.section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          index epsilon base parameters
      let H := fun (parameters : Parameters) (earlier : Fin count → Parameters) =>
        (previous parameters earlier).2 * Q (continuation parameters (previous parameters earlier).1)
      let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        epsilon (count + 1) bound base
      have hrealized : Measurable realized :=
        (M.measurable_section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          epsilon (count + 1) bound).comp (f := fun parameters : Fin (count + 1) → Parameters => (base, parameters))
          (measurable_const.prodMk measurable_id)
      let F := fun parameters : Fin (count + 1) → Parameters => (realized parameters).2 * Q (realized parameters).1
      have hF : Measurable F := hrealized.snd.mul
        (hQ.comp (f := fun parameters => (realized parameters).1) hrealized.fst)
      let R := fun (earlier : Fin count → Parameters) (parameters : Parameters) =>
        (continuation parameters (previous parameters earlier).1, (draw parameters).2.2 * (previous parameters earlier).2)
      have reconstruction (parameters : Fin (count + 1) → Parameters) :
          realized parameters = R (fun earlier => parameters earlier.castSucc) (parameters (Fin.last count)) :=
        M.section14OriginalTreeAngularRealization_succ_continue uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations epsilon count bound base parameters
      have term (parameters : Parameters) (earlier : Fin count → Parameters) :
          (draw parameters).2.2 * H parameters earlier = F (Fin.snoc earlier parameters) :=
        (mul_assoc _ _ _).symm.trans
          (congrArg (fun result : (Lines × Definition73GrowingHistoryPrefix d (B).data.incidence (count + 1)) × ℝ≥0∞ =>
            result.2 * Q result.1) (snoc_formula realized R reconstruction earlier parameters)).symm
      have iteration (parameters : Parameters) := by
        have hcontinuation : Measurable (continuation parameters) :=
          (M.measurable_section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
            index epsilon base).comp
            (f := fun point : Lines × Definition73GrowingHistoryPrefix d (B).data.incidence count => (parameters, point))
            (measurable_const.prodMk measurable_id)
        exact ih oldBound (updated parameters) (Q := Q ∘ continuation parameters)
          (hQ.comp (f := continuation parameters) hcontinuation)
      have source := M.section14_lintegral_originalTree_active_angular_succ uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index hd he base hQ
      refine source.trans ?_
      calc
        _ = c * ∫⁻ parameters : Parameters, (draw parameters).2.2 *
            (c ^ count * ∫⁻ earlier : Fin count → Parameters, H parameters earlier
              ∂Measure.pi (fun _ : Fin count => angularVolume)) ∂angularVolume :=
          congrArg (fun value : ℝ≥0∞ => c * value)
            (lintegral_congr fun parameters => congrArg (fun value : ℝ≥0∞ => (draw parameters).2.2 * value) (iteration parameters))
        _ = c * ∫⁻ parameters : Parameters, c ^ count *
            (∫⁻ earlier : Fin count → Parameters, F (Fin.snoc earlier parameters)
              ∂Measure.pi (fun _ : Fin count => angularVolume)) ∂angularVolume := by
          apply congrArg (fun value : ℝ≥0∞ => c * value)
          apply lintegral_congr
          intro parameters
          calc
            _ = c ^ count * ((draw parameters).2.2 * ∫⁻ earlier : Fin count → Parameters, H parameters earlier
                ∂Measure.pi (fun _ : Fin count => angularVolume)) := by ac_rfl
            _ = c ^ count * ∫⁻ earlier : Fin count → Parameters, (draw parameters).2.2 * H parameters earlier
                ∂Measure.pi (fun _ : Fin count => angularVolume) :=
              congrArg (fun value : ℝ≥0∞ => c ^ count * value)
                (lintegral_const_mul' _ _ (show (draw parameters).2.2 ≠ ⊤ from ENNReal.ofReal_ne_top)).symm
            _ = _ := congrArg (fun value : ℝ≥0∞ => c ^ count * value) (lintegral_congr (term parameters))
        _ = c * (c ^ count * ∫⁻ parameters : Parameters, ∫⁻ earlier : Fin count → Parameters,
            F (Fin.snoc earlier parameters) ∂Measure.pi (fun _ : Fin count => angularVolume) ∂angularVolume) :=
          congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
        _ = c ^ (count + 1) * ∫⁻ parameters : Fin (count + 1) → Parameters, F parameters
            ∂Measure.pi (fun _ : Fin (count + 1) => angularVolume) := by
          rw [← pi_snoc angularVolume count hF, pow_succ]
          ac_rfl

end

end Boltzmann.Molecule.LabeledMolecule
