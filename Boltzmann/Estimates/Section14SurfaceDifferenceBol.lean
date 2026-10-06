module

public import Boltzmann.Estimates.Section14SurfaceDifferenceIntegral

/-! # P14.5: the actual surface difference in the paper's shifted Bol norm -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

private theorem bol_le_scaled_sum {I : Type*} [Fintype I] {d : ℕ}
    (beta : ℝ) (f : PhasePoint d → ℝ) (g : I → PhasePoint d → ℝ)
    {delta : ℝ} (nonnegative : 0 ≤ delta)
    (bound : ∀ z, |f z| ≤ delta * ∑ i, |g i z|) :
    bolNormReal beta f ≤ ENNReal.ofReal delta * ∑ i, bolNormReal beta (g i) := by
  have point (z : PhasePoint d) : ENNReal.ofReal |f z| ≤ ENNReal.ofReal delta * ∑ i, ENNReal.ofReal |g i z| := by
    simpa only [ENNReal.ofReal_mul nonnegative, ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] using
      ENNReal.ofReal_le_ofReal (bound z)
  calc
    _ ≤ ∑' cell : Fin d → ℤ, ENNReal.ofReal delta * ∑ i,
        bolLocalSup beta (fun z => ENNReal.ofReal |g i z|) cell := by
      apply ENNReal.tsum_le_tsum
      intro cell
      apply iSup_le
      intro z
      calc
        _ ≤ maxwellianWeight beta z.val * (ENNReal.ofReal delta * ∑ i, ENNReal.ofReal |g i z.val|) :=
          mul_le_mul' le_rfl (point z.val)
        _ = ENNReal.ofReal delta * ∑ i, maxwellianWeight beta z.val * ENNReal.ofReal |g i z.val| := by
          rw [mul_left_comm, Finset.mul_sum]
        _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum (fun i _ =>
          le_iSup (fun w : {w : PhasePoint d // ‖w.1-latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} =>
            bolIntegrand beta (fun z => ENNReal.ofReal |g i z|) w.val) z)) _
    _ = _ := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      simpa only [bolNormReal, bolNorm, tsum_fintype] using (ENNReal.tsum_comm (f := fun cell i =>
        bolLocalSup beta (fun z => ENNReal.ofReal |g i z|) cell))

namespace LabeledMolecule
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

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
  (previous : ℕ) (inRange : previous+1 ≤ L)

local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "sourceMeasure" => Measure.pi (fun _ : Fin M.data.incidence.atomCount =>
  Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d))))
local notation "weight" => Boltzmann.layerBeta L beta previous
local notation "sigma" => section14IntermediateBeta L beta previous
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)

include hd positiveLayers betaPositive largeLayers timeBudget singleLayer inRange

/-- The actual diameter-source integral minus the literal zero-tree
integral has an explicit Bol bound, with the genuine derivative appearing
in exactly one envelope input. This is the quantitative step of (14.22),
before absorbing finite input norms and the atom-count factors. -/
theorem section14_surface_difference_bol_bound {epsilon : ℝ}
    (smallDiameter : (M.data.incidence.atomCount : ℝ) * |epsilon| ≤ 1)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (finite : bolNormReal weight input ≠ ⊤)
    (gradientFinite : bolNormReal weight (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≠ ⊤)
    (time : ℝ) :
    let inputs := fun (selected edge : (B).data.incidence.BottomEnd) => if edge=selected then
      Estimates.section14InputNeighborhoodEnvelope weight
        (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖)
      else Estimates.section14InputNeighborhoodEnvelope weight input
    bolNormReal sigma (fun phase =>
      (∫ parameters, M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon tau time (fun _ => input) (freeTransport (-(tau.val : ℝ)) phase) parameters ∂sourceMeasure) -
      M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        tau time (fun _ => input) (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal ((M.data.incidence.atomCount : ℝ)*|epsilon|) * ∑ selected : (B).data.incidence.BottomEnd,
        ENNReal.ofReal (K ^ M.data.incidence.atomCount) * ∏ edge, bolNormReal weight (inputs selected edge) := by
  intro inputs
  have inputContinuous (selected edge) : Continuous (inputs selected edge) := by
    dsimp only [inputs]
    split_ifs
    · exact Estimates.continuous_section14InputNeighborhoodEnvelope gradientFinite
    · exact Estimates.continuous_section14InputNeighborhoodEnvelope finite
  have inputNonnegative (selected edge) (z : PhasePoint d) : 0 ≤ inputs selected edge z := by
    dsimp only [inputs]
    split_ifs <;> exact Estimates.section14InputNeighborhoodEnvelope_nonnegative _ _ _
  have inputFinite (selected edge) : bolNormReal weight (inputs selected edge) ≠ ⊤ := by
    dsimp only [inputs]
    split_ifs
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) gradientFinite)
        (Estimates.section14InputNeighborhoodEnvelope_bol_bound gradientFinite)
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) finite)
        (Estimates.section14InputNeighborhoodEnvelope_bol_bound finite)
  let J := fun (selected : (B).data.incidence.BottomEnd) (phase : PhasePoint d) =>
    M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      tau time (inputs selected) (freeTransport (-(tau.val : ℝ)) phase)
  have nonnegative (selected) (phase : PhasePoint d) : 0 ≤ J selected phase := by
    apply integral_nonneg
    intro parameters
    apply mul_nonneg ENNReal.toReal_nonneg
    split_ifs
    · exact Finset.prod_nonneg (fun edge _ => inputNonnegative selected edge _)
    · exact le_rfl
  have point (phase : PhasePoint d) := M.section14_surface_difference_integral_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange
    smallDiameter input measurable differentiable finite gradientFinite time (freeTransport (-(tau.val : ℝ)) phase)
  have comparison := bol_le_scaled_sum sigma _ J (by positivity : 0 ≤ (M.data.incidence.atomCount : ℝ)*|epsilon|)
    (fun phase => by simpa only [abs_of_nonneg (nonnegative _ _)] using point phase)
  apply comparison.trans
  exact mul_le_mul_right (Finset.sum_le_sum (fun selected _ =>
    (M.section14_zero_signed_inputProduct_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange time (inputs selected)
      (fun edge => (inputContinuous selected edge).measurable)
      (fun edge v => (inputContinuous selected edge).comp (continuous_id.prodMk continuous_const))
      (inputFinite selected)).2)) _

end LabeledMolecule
end
end Boltzmann.Molecule
