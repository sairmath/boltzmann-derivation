module

public import Boltzmann.Estimates.Section14InputDerivativeEnvelope
public import Boltzmann.Molecule.Section14SurfaceSignedLimit

/-! # P14.5: quantitative difference of the actual original surface inputs -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Kinetic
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

variable {d : ℕ}
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- The original surface-source difference is bounded by the actual zero
surface sources with one genuine-derivative envelope input. The original
clock domain and flux are identical, and the actual diameter displacement
supplies the factor |epsilon| times the atom count. Consumer: (14.22). -/
theorem section14TreeSurfaceInputSource_difference_bound {beta epsilon : ℝ}
    (smallDiameter : (M.data.incidence.atomCount : ℝ) * |epsilon| ≤ 1)
    (input : PhasePoint d → ℝ)
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (finite : bolNormReal beta input ≠ ⊤)
    (gradientFinite : bolNormReal beta (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≠ ⊤)
    (tau : PositiveLayerWidth) (time : ℝ) (root : PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → Parameters) :
    |M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        epsilon tau time (fun _ => input) root parameters -
      M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        0 tau time (fun _ => input) root parameters| ≤
      ((M.data.incidence.atomCount : ℝ) * |epsilon|) * ∑ selected : (B).data.incidence.BottomEnd,
        M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          0 tau time (fun edge => if edge=selected then
            Estimates.section14InputNeighborhoodEnvelope beta
              (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖)
            else Estimates.section14InputNeighborhoodEnvelope beta input) root parameters := by
  let realized := fun epsilon : ℝ => M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom
    allDescendants rhoZero schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => root) parameters
  let a := fun edge : (B).data.incidence.BottomEnd => (realized epsilon).1.2.1 edge
  let b := fun edge : (B).data.incidence.BottomEnd => (realized 0).1.2.1 edge
  let delta := (M.data.incidence.atomCount : ℝ) * |epsilon|
  let f := fun edge : (B).data.incidence.BottomEnd => Estimates.section14InputNeighborhoodEnvelope beta input (b edge)
  let g := fun edge : (B).data.incidence.BottomEnd => Estimates.section14InputNeighborhoodEnvelope beta
    (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) (b edge)
  have same := M.section14OriginalTreeSurfaceRealization_velocity_clock_flux uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon 0 M.data.incidence.atomCount le_rfl (fun _ => root) (fun _ => root) (fun _ => rfl) parameters
  have near (edge : (B).data.incidence.BottomEnd) : ‖(a edge).1-(b edge).1‖ ≤ delta := by
    simpa only [zero_add, sub_zero] using
      (M.section14OriginalTreeSurfaceRealization_position_bound uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon 0 M.data.incidence.atomCount le_rfl (fun _ => root) (fun _ => root)
        (fun _ => rfl) 0 (by intro line; simp) parameters).2.1 edge
  have hf (edge) : 0 ≤ f edge := Estimates.section14InputNeighborhoodEnvelope_nonnegative _ _ _
  have hg (edge) : 0 ≤ g edge := Estimates.section14InputNeighborhoodEnvelope_nonnegative _ _ _
  have aRead (edge) : a edge = ((a edge).1,(b edge).2) := Prod.ext rfl (same.2.1 edge)
  have aBound (edge) : |input (a edge)| ≤ f edge := by
    rw [aRead edge]
    exact Estimates.section14_input_nearby_le_envelope finite _ _ _ ((near edge).trans smallDiameter)
  have bBound (edge) : |input (b edge)| ≤ f edge :=
    Estimates.section14_input_nearby_le_envelope finite _ _ _ (by simp)
  have difference (edge) : |input (a edge)-input (b edge)| ≤ delta * g edge := by
    rw [aRead edge]
    exact (Estimates.section14_input_sub_le_derivativeEnvelope differentiable gradientFinite _ _ _
      ((near edge).trans smallDiameter)).trans (mul_le_mul_of_nonneg_right (near edge) (hg edge))
  have product := product_difference Finset.univ (fun edge => input (a edge)) (fun edge => input (b edge)) f g
    (by positivity : 0 ≤ delta) hf hg aBound bBound difference
  let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
  by_cases inside : clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧ ∀ atom, clocks atom < time
  · dsimp only [clocks] at inside
    change |(realized epsilon).2.toReal * (if _ then _ else 0) - (realized 0).2.toReal * (if _ then _ else 0)| ≤ _
    rw [ite_eq_left inside, ite_eq_left inside, show (realized epsilon).2 = (realized 0).2 from same.2.2.2,
      ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have scaled := mul_le_mul_of_nonneg_left product (show 0 ≤ (realized 0).2.toReal from ENNReal.toReal_nonneg)
    apply scaled.trans_eq
    simp only [section14TreeSurfaceInputSource, ite_eq_left inside, ← Finset.mul_sum]
    simp only [f,g,b,ite_apply,delta,realized]
    ring
  · dsimp only [clocks] at inside
    simp only [section14TreeSurfaceInputSource, ite_eq_right inside, mul_zero, sub_self, abs_zero, Finset.sum_const_zero, le_refl]

end LabeledMolecule
end
end Boltzmann.Molecule
