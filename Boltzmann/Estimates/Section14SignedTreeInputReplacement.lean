module

public import Boltzmann.Estimates.Section14PositiveInputDifference
public import Boltzmann.Estimates.Section14TreeClassPositiveInput

/-! # Equation (14.13): original signed tree input replacement with finite numerical bounds -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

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


private theorem singleLayer {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    (atom : M.data.incidence.Atom) : (M.data.layers.atomLayer atom).val = 1 := by
  have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).property
  have lower := tree.lowerLayer
  have upper := tree.upperLayer
  omega

private theorem bottomCount {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M) :
    Fintype.card (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data.incidence.BottomEnd = n + 1 := by
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  have count : Fintype.card B.data.incidence.BottomEnd = B.data.incidence.bottomEndEdges.card := by
    exact (@Fintype.card_congr B.data.incidence.BottomEnd (↥B.data.incidence.bottomEndEdges) _ _ (Equiv.refl _)).trans
      (Fintype.card_coe B.data.incidence.bottomEndEdges)
  exact count.trans ((B.data.incidence.card_bottomEndEdges B.wellFormed.lineEndWellFormed).trans
    ((show Fintype.card B.data.incidence.Line = M.data.incidence.lineCount from Identity.card).trans tree.particleCount))

/-- The actual signed original tree has n+1 input slots. One slot carries
the genuine difference, the other n slots the sum of the two input norms.
This quantitative replacement bound is consumed by the original-class
finite sum in (14.13), then P6.1 and Theorem 1. -/
theorem Section14DescendantTree.canonicalSignedPositiveInput_difference_bol_bound
    {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40*(L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T) (previous : ℕ) (inRange : previous+1 ≤ L)
    {epsilon : ℝ} (positive : 0 < epsilon) (time : ℝ)
    (f g : PhasePoint d → ℝ) (mf : Measurable f) (mg : Measurable g)
    (R D : ℝ≥0∞) (finite : R ≠ ⊤)
    (bf : bolNormReal (Boltzmann.layerBeta L beta previous) f ≤ R)
    (bg : bolNormReal (Boltzmann.layerBeta L beta previous) g ≤ R)
    (bd : bolNormReal (Boltzmann.layerBeta L beta previous) (fun z => f z-g z) ≤ D) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      tree.canonicalSignedPositiveInput epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
      tree.canonicalSignedPositiveInput epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ))^n) *
        (n+1 : ℕ) * D * (R+R)^n := by
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  let w := Boltzmann.layerBeta L beta previous
  let h := fun (selected edge : B.data.incidence.BottomEnd) =>
    if edge=selected then (fun z : PhasePoint d => |f z-g z|) else (fun z => |f z|+|g z|)
  have boundH : bolNormReal w (fun z => |f z|+|g z|) ≤ R+R := by
    have raw := section14_bolNormReal_add_le w (fun z => |f z|) (fun z => |g z|)
    have clean : bolNormReal w (fun z => |f z|+|g z|) ≤ bolNormReal w f+bolNormReal w g := by
      simpa only [bolNormReal,abs_abs] using raw
    exact clean.trans (add_le_add bf bg)
  have normBound (selected edge : B.data.incidence.BottomEnd) :
      bolNormReal w (h selected edge) ≤ if edge=selected then D else R+R := by
    dsimp only [h]
    split_ifs
    · simpa only [bolNormReal,abs_abs] using bd
    · exact boundH
  have prodBound (selected : B.data.incidence.BottomEnd) :
      (∏ edge, bolNormReal w (h selected edge)) ≤ D*(R+R)^n := by
    apply (Finset.prod_le_prod (fun edge (_ : edge ∈ (Finset.univ : Finset B.data.incidence.BottomEnd)) => normBound selected edge)).trans_eq
    rw [← Finset.mul_prod_erase Finset.univ (fun edge : B.data.incidence.BottomEnd => if edge=selected then D else R+R) (Finset.mem_univ selected),ite_eq_left rfl]
    congr 1
    have same : (∏ edge ∈ (Finset.univ : Finset B.data.incidence.BottomEnd).erase selected,
        if edge=selected then D else R+R) = ∏ _edge ∈ (Finset.univ : Finset B.data.incidence.BottomEnd).erase selected, (R+R) := by
      apply Finset.prod_congr rfl
      intro edge member
      exact ite_eq_right (Finset.mem_erase.mp member).1
    rw [same,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ selected),Finset.card_univ]
    rw [show Fintype.card B.data.incidence.BottomEnd = n+1 from bottomCount tree]
    simp
  let unsigned := fun (input : PhasePoint d → ℝ) (phase : PhasePoint d) =>
    definition73AssociatedEpsilonFactor d B.data.incidence epsilon *
      ∫ state, B.data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel tree.canonicalSchedule B.wellFormed.linePathWellFormed
          B.section14CanonicalPresentations epsilon (fun _ => freeTransport (-(tau.val : ℝ)) phase)
  have signed : bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      tree.canonicalSignedPositiveInput epsilon tau time f (freeTransport (-(tau.val : ℝ)) phase) -
      tree.canonicalSignedPositiveInput epsilon tau time g (freeTransport (-(tau.val : ℝ)) phase)) ≤
      bolNormReal (section14IntermediateBeta L beta previous) (fun phase => unsigned f phase-unsigned g phase) := by
    apply bolNormReal_mono
    intro phase
    change |(-1 : ℝ)^M.data.incidence.overlapAtoms.card * unsigned f phase -
      (-1 : ℝ)^M.data.incidence.overlapAtoms.card * unsigned g phase| ≤ _
    rw [← mul_sub,abs_mul]
    simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul,le_refl]
  have raw := M.section14_positive_input_replacement_bol_bound tree.uniqueRoot tree.connected tree.hasAtom
    tree.allDescendants tree.rhoZero tree.canonicalSchedule B.section14CanonicalPresentations hd positiveLayers
    betaPositive largeLayers tau timeBudget (singleLayer tree) previous inRange positive time f g mf mg
    (ne_top_of_le_ne_top finite bf) (ne_top_of_le_ne_top finite bg)
  apply signed.trans (raw.trans ?_)
  calc
    _ ≤ ∑ _selected : B.data.incidence.BottomEnd,
        ENNReal.ofReal ((section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ))^M.data.incidence.atomCount) *
          (D*(R+R)^n) := Finset.sum_le_sum (fun selected _ => mul_le_mul' le_rfl (prodBound selected))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,tree.atomCount,
        show Fintype.card B.data.incidence.BottomEnd = n+1 from bottomCount tree]
      ring

end
end Boltzmann.Molecule
