module

public import Boltzmann.Estimates.Section14PositiveSignedInputBol
public import Boltzmann.Estimates.Section14NormalizedInputLimit
public import Boltzmann.Molecule.Section14TreeTimeInputTransport

/-! # Equation (14.13): actual positive-radius tree input replacement -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

private theorem product_difference {I : Type*} [DecidableEq I]
    (s : Finset I) (a b f g : I → ℝ) {delta : ℝ} (nonnegative : 0 ≤ delta)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : ∀ i, |a i| ≤ f i) (hb : ∀ i, |b i| ≤ f i)
    (difference : ∀ i, |a i-b i| ≤ delta * g i) :
    |(∏ i ∈ s, a i)-(∏ i ∈ s, b i)| ≤
      delta * ∑ i ∈ s, ∏ j ∈ s, if j=i then g j else f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s outside ih =>
      have productBound : |∏ j ∈ s, a j| ≤ ∏ j ∈ s, f j := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ha j)
      have expansion : (∑ j ∈ insert i s, ∏ k ∈ insert i s, if k=j then g k else f k) =
          g i * (∏ j ∈ s, f j) + f i * ∑ j ∈ s, ∏ k ∈ s, if k=j then g k else f k := by
        rw [Finset.sum_insert outside]
        have first : (∏ k ∈ insert i s, if k=i then g k else f k) = g i * ∏ k ∈ s, f k := by
          rw [Finset.prod_insert outside, ite_eq_left rfl]
          congr 1
          apply Finset.prod_congr rfl
          intro k hk
          exact ite_eq_right (by intro h; subst k; exact outside hk)
        rw [first, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.prod_insert outside, ite_eq_right (by intro h; subst j; exact outside hj)]
      rw [Finset.prod_insert outside, Finset.prod_insert outside, expansion]
      calc
        _ = |(a i-b i) * (∏ j ∈ s, a j) + b i * ((∏ j ∈ s, a j)-(∏ j ∈ s, b j))| := by congr 1; ring
        _ ≤ |a i-b i| * |∏ j ∈ s, a j| + |b i| * |(∏ j ∈ s, a j)-(∏ j ∈ s, b j)| := by
          simpa only [abs_mul] using abs_add_le ((a i-b i)*(∏ j ∈ s,a j)) (b i*((∏ j ∈ s,a j)-(∏ j ∈ s,b j)))
        _ ≤ (delta*g i)*(∏ j ∈ s,f j) + f i*(delta*∑ j ∈ s,∏ k ∈ s,if k=j then g k else f k) :=
          add_le_add (mul_le_mul (difference i) productBound (abs_nonneg _) (mul_nonneg nonnegative (hg i)))
            (mul_le_mul (hb i) ih (abs_nonneg _) (hf i))
        _ = _ := by ring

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

private theorem section14_bolNormReal_add_le
    {d : ℕ} (beta : ℝ) (f g : Boltzmann.PhasePoint d → ℝ) :
    bolNormReal beta (fun z => f z + g z) ≤
      bolNormReal beta f + bolNormReal beta g := by
  have hcell (k : Fin d → ℤ) :
      bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k ≤
        bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
          bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k := by
    apply iSup_le
    intro z
    calc
      bolIntegrand beta (fun w => ENNReal.ofReal |f w + g w|) z.1 ≤
          maxwellianWeight beta z.1 *
            (ENNReal.ofReal |f z.1| + ENNReal.ofReal |g z.1|) := by
          unfold bolIntegrand
          apply mul_le_mul' le_rfl
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = bolIntegrand beta (fun w => ENNReal.ofReal |f w|) z.1 +
            bolIntegrand beta (fun w => ENNReal.ofReal |g w|) z.1 := by
          simp only [bolIntegrand, mul_add]
      _ ≤ _ := add_le_add
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              bolIntegrand beta (fun q => ENNReal.ofReal |f q|) w.1) z)
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              bolIntegrand beta (fun q => ENNReal.ofReal |g q|) w.1) z)
  unfold bolNormReal bolNorm
  calc
    (∑' k : Fin d → ℤ,
        bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k) ≤
        ∑' k : Fin d → ℤ,
          (bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
            bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k) :=
      ENNReal.tsum_le_tsum hcell
    _ = (∑' k : Fin d → ℤ,
          bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k) +
        ∑' k : Fin d → ℤ,
          bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k :=
      ENNReal.tsum_add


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


local notation "State" => Definition73AllEdgeRealAssociatedVariables d
  (MoleculeData.incidence (LabeledMolecule.data (M.section14RootBoundary uniqueRoot connected hasAtom)))
local notation "sigma" => section14IntermediateBeta L beta previous
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)

include allDescendants rhoZero hd positiveLayers betaPositive largeLayers timeBudget singleLayer inRange

/-- Replace the actual bottom input at every original end. The difference
is bounded by the sum of original positive-radius tree integrals with one
literal input difference. Both original sources are proved integrable first;
no regularity of the approximate input beyond measurability and finite Bol
norm is assumed. Consumer: (14.13), then P6.1 and Theorem 1. -/
theorem section14_positive_input_replacement_bol_bound {epsilon : ℝ} (positive : 0 < epsilon)
    (time : ℝ) (f g : PhasePoint d → ℝ) (mf : Measurable f) (mg : Measurable g)
    (ff : bolNormReal weight f ≠ ⊤) (fg : bolNormReal weight g ≠ ⊤) :
    let h := fun (selected edge : (B).data.incidence.BottomEnd) =>
      if edge=selected then (fun z : PhasePoint d => |f z-g z|) else (fun z => |f z|+|g z|)
    bolNormReal sigma (fun phase =>
      (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
        ∫ state : State, (B).data.section14TreeTimeInput tau time f state
          ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
            (fun _ => freeTransport (-(tau.val : ℝ)) phase)) -
      (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
        ∫ state : State, (B).data.section14TreeTimeInput tau time g state
          ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
            (fun _ => freeTransport (-(tau.val : ℝ)) phase))) ≤
      ∑ selected : (B).data.incidence.BottomEnd, ENNReal.ofReal (K^M.data.incidence.atomCount) *
        ∏ edge, bolNormReal weight (h selected edge) := by
  intro h
  let H := fun z : PhasePoint d => |f z|+|g z|
  have hH (z) : 0 ≤ H z := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have boundH : bolNormReal weight H ≤ bolNormReal weight f + bolNormReal weight g := by
    simpa only [bolNormReal,abs_abs] using section14_bolNormReal_add_le weight (fun z => |f z|) (fun z => |g z|)
  have finiteH : bolNormReal weight H ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ff,fg⟩) boundH
  have finiteDifference : bolNormReal weight (fun z => |f z-g z|) ≠ ⊤ := by
    apply ne_top_of_le_ne_top finiteH
    apply bolNormReal_mono
    intro z
    simpa only [abs_abs,abs_of_nonneg (hH z),sub_zero,zero_sub,abs_neg] using abs_sub_le (f z) 0 (g z)
  have hm (selected edge) : Measurable (h selected edge) := by
    dsimp only [h]
    split_ifs
    · exact (mf.sub mg).abs
    · exact mf.abs.add mg.abs
  have hf (selected edge) : bolNormReal weight (h selected edge) ≠ ⊤ := by
    dsimp only [h]
    split_ifs
    · exact finiteDifference
    · exact finiteH
  have hn (selected edge) (z : PhasePoint d) : 0 ≤ h selected edge z := by
    dsimp only [h]
    split_ifs
    · exact abs_nonneg _
    · exact hH z
  let S := fun (inputs : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (root : PhasePoint d) =>
    M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon tau time inputs root
  let J := fun (selected : (B).data.incidence.BottomEnd) (phase : PhasePoint d) =>
    ∫ parameters, S (h selected) (freeTransport (-(tau.val : ℝ)) phase) parameters ∂sourceMeasure
  have sourceIntegrable (inputs) (measurable : ∀ edge, Measurable (inputs edge))
      (finite : ∀ edge, bolNormReal weight (inputs edge) ≠ ⊤) (root : PhasePoint d) :
      Integrable (S inputs root) sourceMeasure :=
    M.integrable_section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange epsilon time inputs measurable finite root
  have jNonnegative (selected) (phase : PhasePoint d) : 0 ≤ J selected phase := by
    apply integral_nonneg
    intro parameters
    apply mul_nonneg ENNReal.toReal_nonneg
    split_ifs
    · exact Finset.prod_nonneg (fun edge _ => hn selected edge _)
    · exact le_rfl
  have sourceDifference (root : PhasePoint d) (parameters) :
      |S (fun _ => f) root parameters-S (fun _ => g) root parameters| ≤
        ∑ selected, S (h selected) root parameters := by
    let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => root) parameters
    let z := fun edge : (B).data.incidence.BottomEnd => realized.1.2.1 edge
    have product := product_difference Finset.univ (fun edge => f (z edge)) (fun edge => g (z edge))
      (fun edge => H (z edge)) (fun edge => |f (z edge)-g (z edge)|) (by norm_num : (0 : ℝ) ≤ 1)
      (fun edge => hH (z edge)) (fun _ => abs_nonneg _)
      (fun edge => le_add_of_nonneg_right (abs_nonneg _))
      (fun edge => le_add_of_nonneg_left (abs_nonneg _)) (fun _ => by simp)
    simp only [one_mul] at product
    let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
    by_cases inside : clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧ ∀ atom, clocks atom < time
    · dsimp only [clocks] at inside
      change |realized.2.toReal * (if _ then _ else 0)-realized.2.toReal * (if _ then _ else 0)| ≤ _
      rw [ite_eq_left inside,ite_eq_left inside,← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      apply (mul_le_mul_of_nonneg_left product ENNReal.toReal_nonneg).trans_eq
      simp only [S,section14TreeSurfaceInputSource,ite_eq_left inside,← Finset.mul_sum]
      simp only [h,ite_apply,H,z,realized]
    · dsimp only [clocks] at inside
      simp only [S,section14TreeSurfaceInputSource,ite_eq_right inside,mul_zero,sub_self,abs_zero,Finset.sum_const_zero,le_refl]
  have point (phase : PhasePoint d) :
      |(∫ parameters, S (fun _ => f) (freeTransport (-(tau.val : ℝ)) phase) parameters ∂sourceMeasure) -
        (∫ parameters, S (fun _ => g) (freeTransport (-(tau.val : ℝ)) phase) parameters ∂sourceMeasure)| ≤
        ∑ selected, J selected phase := by
    let root := freeTransport (-(tau.val : ℝ)) phase
    have first := sourceIntegrable (fun _ => f) (fun _ => mf) (fun _ => ff) root
    have second := sourceIntegrable (fun _ => g) (fun _ => mg) (fun _ => fg) root
    have upper (selected) := sourceIntegrable (h selected) (hm selected) (hf selected) root
    rw [← integral_sub first second]
    calc
      _ ≤ ∫ parameters, |S (fun _ => f) root parameters-S (fun _ => g) root parameters| ∂sourceMeasure := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun parameters => S (fun _ => f) root parameters-S (fun _ => g) root parameters)
      _ ≤ ∫ parameters, ∑ selected, S (h selected) root parameters ∂sourceMeasure :=
        integral_mono (first.sub second).abs (integrable_finsetSum Finset.univ (fun selected _ => upper selected))
          (sourceDifference root)
      _ = _ := integral_finsetSum Finset.univ (fun selected _ => upper selected)
  have normBound (selected) : bolNormReal sigma (J selected) ≤ ENNReal.ofReal (K^M.data.incidence.atomCount) *
      ∏ edge, bolNormReal weight (h selected edge) := by
    have actual := (M.section14_positive_signed_inputProduct_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer positive previous inRange
      time (h selected) (hm selected) (hf selected)).2
    have identity (phase : PhasePoint d) := M.section14_normalized_input_eq_surface uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd positive tau time (h selected) (hm selected) (freeTransport (-(tau.val : ℝ)) phase)
    convert actual using 1
    congr 1
    funext phase
    exact (identity phase).symm
  have comparison := bol_le_scaled_sum sigma _ J (by norm_num : (0 : ℝ) ≤ 1)
    (fun phase => by simpa only [one_mul,abs_of_nonneg (jNonnegative _ _)] using point phase)
  simp only [ENNReal.ofReal_one,one_mul] at comparison
  have firstIdentity (phase : PhasePoint d) := M.section14_normalized_input_eq_surface uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positive tau time (fun _ => f) (fun _ => mf) (freeTransport (-(tau.val : ℝ)) phase)
  have secondIdentity (phase : PhasePoint d) := M.section14_normalized_input_eq_surface uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positive tau time (fun _ => g) (fun _ => mg) (freeTransport (-(tau.val : ℝ)) phase)
  simp only [MoleculeData.section14TreeTimeInput]
  simp_rw [firstIdentity,secondIdentity]
  exact comparison.trans (Finset.sum_le_sum (fun selected _ => normBound selected))

end LabeledMolecule
end
end Boltzmann.Molecule
