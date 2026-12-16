module

public import Boltzmann.HardSphere.Section5ActualInitialCoherentCumulant
public import Boltzmann.HardSphere.Section5ActualAllocatedRootProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The genuine initial cumulant as a local signed tail series

The finite subset inversion is applied to the actual normalized initial
correlations on the same root carrier.  Each summand subsequently uses its
original initial sector and its original tail variables.  Thus the finite
sum may be put inside the particle-number sum and the tail integral using
the already proved native absolute convergence and section L1 statements.
No ambient equation-(5.79) summand is identified with a local cumulant.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Main Boltzmann.Molecule
  Boltzmann.Statistical Section4ActualAE
open scoped BigOperators NNReal ENNReal
noncomputable section

namespace ActualInitialLocalSeries

private def transform (f : ℕ → ℝ) (value : Finset ℕ → ℝ) (Q : Finset ℕ) : ℝ :=
  ∑ H ∈ Q.powerset, (∏ label ∈ Q \ H, f label) * value H

private theorem transform_congr (f : ℕ → ℝ) {first second : Finset ℕ → ℝ}
    (Q : Finset ℕ) (same : ∀ H ⊆ Q, first H = second H) :
    transform f first Q = transform f second Q := by
  apply Finset.sum_congr rfl
  intro H member
  rw [same H (Finset.mem_powerset.mp member)]

private theorem transform_add (f : ℕ → ℝ) (first second : Finset ℕ → ℝ)
    (Q : Finset ℕ) :
    transform f (fun H => first H + second H) Q =
      transform f first Q + transform f second Q := by
  simp only [transform, mul_add, Finset.sum_add_distrib]

private theorem transform_mul (f : ℕ → ℝ) (value : Finset ℕ → ℝ)
    (constant : ℝ) (Q : Finset ℕ) :
    transform f (fun H => constant * value H) Q =
      constant * transform f value Q := by
  simp only [transform, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  ring

private theorem transform_insert (f : ℕ → ℝ) (value : Finset ℕ → ℝ)
    (Q : Finset ℕ) (label : ℕ) (absent : label ∉ Q) :
    transform f value (insert label Q) =
      f label * transform f value Q +
        transform f (fun H => value (insert label H)) Q := by
  unfold transform
  rw [Finset.sum_powerset_insert absent, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro H member
    have missing : label ∉ H := fun present =>
      absent ((Finset.mem_powerset.mp member) present)
    rw [Finset.insert_sdiff_of_notMem Q missing,
      Finset.prod_insert (by simp [absent])]
    ring
  · apply Finset.sum_congr rfl
    intro H _
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem absent]

private theorem transform_inverse (f : ℕ → ℝ) (Q : Finset ℕ)
    (value : Finset ℕ → ℝ) :
    transform (fun label => -f label) (transform f value) Q = value Q := by
  induction Q using Finset.induction_on generalizing value with
  | empty => simp [transform]
  | @insert label Q absent ih =>
      rw [transform_insert _ _ Q label absent]
      have inner : transform (fun label => -f label)
          (fun H => transform f value (insert label H)) Q =
          transform (fun label => -f label)
            (fun H => f label * transform f value H +
              transform f (fun J => value (insert label J)) H) Q := by
        apply transform_congr
        intro H included
        exact transform_insert f value H label (fun member => absent (included member))
      rw [inner, transform_add, transform_mul, ih, ih]
      ring

private def extend {d : ℕ} (Q : Finset ℕ) (root : LabelConfiguration d Q) :
    ℕ → PhasePoint d :=
  fun label => if member : label ∈ Q then root ⟨label, member⟩ else 0

private theorem extend_read {d : ℕ} (Q : Finset ℕ)
    (root : LabelConfiguration d Q) (label : {label // label ∈ Q}) :
    extend Q root label.1 = root label := by
  simp only [extend, dite_eq_left label.2]

private theorem tensor_global {d : ℕ} (f : PhasePoint d → ℝ)
    (global : ℕ → PhasePoint d) (Q : Finset ℕ) (H : Equation570Subset Q) :
    equation570TensorComplement f H (fun label => global label.1) =
      ∏ label ∈ Q \ H.1, f (global label) := by
  unfold equation570TensorComplement
  change (∏ label : {label // label ∈ Q},
    (fun label : ℕ => if label ∈ H.1 then 1 else f (global label)) label.1) = _
  rw [← Finset.prod_subtype Q (fun _ => Iff.rfl)
    (fun label : ℕ => if label ∈ H.1 then 1 else f (global label))]
  simp only [Finset.prod_ite, Finset.prod_const_one, one_mul]
  congr 1
  ext label
  simp only [Finset.mem_filter, Finset.mem_sdiff]

private theorem expansion_global {d : ℕ} (f : PhasePoint d → ℝ)
    (coefficient : Equation570CumulantFamily d) (global : ℕ → PhasePoint d)
    (Q : Finset ℕ) :
    equation570Expansion f coefficient Q (fun label => global label.1) =
      transform (fun label => f (global label))
        (fun H => coefficient H (fun label => global label.1)) Q := by
  unfold equation570Expansion transform
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro H _
  rw [tensor_global]
  rfl

private theorem constructor_mobius {d : ℕ} (f : PhasePoint d → ℝ)
    (target : Equation570CumulantFamily d) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) :
    equation570CumulantFamilyOfCorrelation f target Q root =
      ∑ H : Equation570Subset Q, (-1 : ℝ) ^ (Q \ H.1).card *
        equation570TensorComplement f H root * target H.1 (equation570Restrict H root) := by
  let global := extend Q root
  let coefficient := equation570CumulantFamilyOfCorrelation f target
  have reconstruction (R : Finset ℕ) :
      transform (fun label => f (global label))
          (fun H => coefficient H (fun label => global label.1)) R =
        target R (fun label => global label.1) := by
    rw [← expansion_global]
    exact equation570Expansion_cumulantFamilyOfCorrelation f target R _
  have inverse := transform_inverse (fun label => f (global label)) Q
    (fun H => coefficient H (fun label => global label.1))
  have reconstructs :
      transform (fun label => f (global label))
          (fun H => coefficient H (fun label => global label.1)) =
        fun R => target R (fun label => global label.1) :=
    funext reconstruction
  rw [reconstructs] at inverse
  have original : (fun label : {label // label ∈ Q} => global label.1) = root := by
    funext label
    exact extend_read Q root label
  rw [original] at inverse
  change coefficient Q root = _
  rw [← inverse]
  unfold transform
  conv_lhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.prod_neg]
  have head : (fun label : {label // label ∈ H.1} => global label.1) =
      equation570Restrict H root := by
    funext label
    exact extend_read Q root ⟨label.1, Finset.mem_powerset.mp H.2 label.2⟩
  change ((-1 : ℝ) ^ (Q \ H.1).card * ∏ label ∈ Q \ H.1, f (global label)) *
    target H.1 (fun label => global label.1) = _
  rw [head]
  have tensor := tensor_global f global Q H
  rw [original] at tensor
  rw [tensor]

private def head {d : ℕ} {Q : Finset ℕ} (H : Equation570Subset Q)
    (root : LabelConfiguration d Q) : Configuration d H.1.card :=
  fun index => equation570Restrict H root (H.1.equivFin.symm index)

private def coefficient {d : ℕ} (f0 : OneParticleProbabilityDensity d)
    {Q : Finset ℕ} (H : Equation570Subset Q) (root : LabelConfiguration d Q) : ℝ :=
  (-1 : ℝ) ^ (Q \ H.1).card *
    equation570TensorComplement (fun point => (f0 point).toReal) H root

private theorem actual_mobius {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) :
    (actualInitialCoherentCumulant hd positive f0 finite).coherent.value Q root =
      ∑ H : Equation570Subset Q, coefficient f0 H root *
        actualSignedCorrelation epsilon
          (fun _ point => (initialSectorDensity epsilon f0 point).toReal)
          H.1.card (head H root) := by
  change equation570CumulantFamilyOfCorrelation (fun point => (f0 point).toReal)
    (fun R phases => actualSignedCorrelation epsilon
      (fun _ point => (initialSectorDensity epsilon f0 point).toReal)
      R.card (fun index => phases (R.equivFin.symm index))) Q root = _
  exact constructor_mobius _ _ Q root

private theorem head_preserving {d : ℕ} {Q : Finset ℕ}
    (H : Equation570Subset Q) :
    MeasureTheory.QuasiMeasurePreserving (head (d := d) H) volume volume := by
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : Fin H.1.card => PhasePoint d) H.1.equivFin
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : Fin H.1.card => PhasePoint d) H.1.equivFin
  have restricted := actualRootRestriction_quasiMeasurePreserving
    (d := d) (Finset.mem_powerset.mp H.2)
  have law := preserving.quasiMeasurePreserving.comp restricted
  convert law using 1
  funext root index
  change head H root index = chart (equation570Restrict H root) index
  obtain ⟨label, rfl⟩ := H.1.equivFin.surjective index
  change head H root (H.1.equivFin label) =
    MeasurableEquiv.piCongrLeft (fun _ : Fin H.1.card => PhasePoint d)
      H.1.equivFin (equation570Restrict H root) (H.1.equivFin label)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp only [head, Equiv.symm_apply_apply]

private theorem ae_original_tails {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤) (Q : Finset ℕ) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      ∀ H : Equation570Subset Q,
        (∀ n : ℕ, Integrable (fun tail : Configuration d n =>
          (initialSectorDensity epsilon f0 (appendConfiguration (head H root) tail)).toReal)) ∧
        Summable (fun n : ℕ => (inverseFactorial n).toReal *
          ∫ tail : Configuration d n,
            (initialSectorDensity epsilon f0 (appendConfiguration (head H root) tail)).toReal) := by
  rw [ae_all_iff]
  intro H
  have sections : ∀ᵐ native : Configuration d H.1.card ∂volume,
      ∀ n : ℕ, Integrable (fun tail : Configuration d n =>
        (initialSectorDensity epsilon f0 (appendConfiguration native tail)).toReal) := by
    rw [ae_all_iff]
    intro n
    exact Statistical.Integrable.ae_integrable_tail_of_append
      (section4_integrable_initialSectorDensity_toReal (N := H.1.card + n) positive f0)
  have series := ae_actualCorrelationSeries_summable hd positive (fun _ => 1) 0
    1 (by norm_num) 0 (by intro layer first last; omega) f0 finite H.1.card
  have native : ∀ᵐ phases : Configuration d H.1.card ∂volume,
      (∀ n : ℕ, Integrable (fun tail : Configuration d n =>
        (initialSectorDensity epsilon f0 (appendConfiguration phases tail)).toReal)) ∧
      Summable (fun n : ℕ => (inverseFactorial n).toReal *
        ∫ tail : Configuration d n,
          (initialSectorDensity epsilon f0 (appendConfiguration phases tail)).toReal) := by
    filter_upwards [sections, series] with phases slices converges
    exact ⟨slices, converges.1⟩
  exact (head_preserving H).ae native

end ActualInitialLocalSeries

open ActualInitialLocalSeries

/-- The local finite-subset kernel of the actual initial cumulant.  All
subsets share the same `n` tail coordinates.  Every summand is an original
normalized grand-canonical sector, with its original rescaling. -/
def actualInitialCumulantLocalKernel {d : ℕ} (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) (n : ℕ) (tail : Configuration d n) : ℝ :=
  ∑ H : Equation570Subset Q,
    coefficient f0 H root * epsilon ^ (H.1.card * (d - 1)) *
      (initialSectorDensity epsilon f0 (appendConfiguration (head H root) tail)).toReal

/-- The true triangular initial coefficient is a local signed tail series.
The original native sector L1 and absolute summability supply all exchanges;
the empty carrier and the zero-tail sector are included. -/
theorem ae_actualInitialCumulant_eq_localSeries {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (Q : Finset ℕ) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      (∀ n, Integrable (actualInitialCumulantLocalKernel epsilon f0 Q root n)) ∧
      Summable (fun n : ℕ => (inverseFactorial n).toReal *
        ∫ tail : Configuration d n, actualInitialCumulantLocalKernel epsilon f0 Q root n tail) ∧
      (actualInitialCoherentCumulant hd positive f0 finite).coherent.value Q root =
        ∑' n : ℕ, (inverseFactorial n).toReal *
          ∫ tail : Configuration d n, actualInitialCumulantLocalKernel epsilon f0 Q root n tail := by
  filter_upwards [ae_original_tails hd positive f0 finite Q] with root old
  let term (H : Equation570Subset Q) (n : ℕ) : ℝ :=
    (coefficient f0 H root * epsilon ^ (H.1.card * (d - 1))) *
      ((inverseFactorial n).toReal * ∫ tail : Configuration d n,
        (initialSectorDensity epsilon f0 (appendConfiguration (head H root) tail)).toReal)
  have converges (H : Equation570Subset Q) : Summable (term H) :=
    (old H).2.mul_left _
  have slices (n : ℕ) : Integrable (actualInitialCumulantLocalKernel epsilon f0 Q root n) := by
    apply integrable_finsetSum
    intro H _
    exact ((old H).1 n).const_mul _
  have row (n : ℕ) :
      (inverseFactorial n).toReal *
          ∫ tail : Configuration d n, actualInitialCumulantLocalKernel epsilon f0 Q root n tail =
        ∑ H : Equation570Subset Q, term H n := by
    unfold actualInitialCumulantLocalKernel
    rw [integral_finsetSum _ (fun H _ => ((old H).1 n).const_mul _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro H _
    rw [integral_const_mul]
    dsimp [term]
    ring
  have joint : Summable (fun n : ℕ => ∑ H : Equation570Subset Q, term H n) :=
    summable_sum (fun H _ => converges H)
  refine ⟨slices, joint.congr (fun n => (row n).symm), ?_⟩
  rw [actual_mobius hd positive f0 finite Q root]
  simp_rw [row]
  rw [Summable.tsum_finsetSum (fun H _ => converges H)]
  apply Finset.sum_congr rfl
  intro H _
  dsimp only [term]
  rw [tsum_mul_left]
  unfold actualSignedCorrelation
  ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Main Boltzmann.Molecule
  Boltzmann.Statistical Section4ActualAE
open scoped BigOperators NNReal ENNReal
noncomputable section

namespace ActualInitialLocalSeries

private theorem tensor_split {d : ℕ} (f : PhasePoint d → ℝ)
    (Q : Finset ℕ) (H : Equation570Subset Q) (root : LabelConfiguration d Q) :
    equation570TensorComplement f H root *
        (∏ index : Fin H.1.card, f (head H root index)) =
      ∏ label : {label // label ∈ Q}, f (root label) := by
  let global := extend Q root
  have original : (fun label : {label // label ∈ Q} => global label.1) = root := by
    funext label
    exact extend_read Q root label
  have complement := tensor_global f global Q H
  rw [original] at complement
  have selected : (∏ index : Fin H.1.card, f (head H root index)) =
      ∏ label ∈ H.1, f (global label) := by
    calc
      _ = ∏ label : {label // label ∈ H.1}, f (equation570Restrict H root label) := by
        apply Fintype.prod_equiv H.1.equivFin.symm
        intro index
        rfl
      _ = ∏ label : {label // label ∈ H.1}, f (global label.1) := by
        apply Finset.prod_congr rfl
        intro label _
        exact congrArg f (extend_read Q root
          ⟨label.1, Finset.mem_powerset.mp H.2 label.2⟩).symm
      _ = _ := (Finset.prod_subtype H.1
        (p := fun label : ℕ => label ∈ H.1) (fun _ => Iff.rfl)
        (fun label => f (global label))).symm
  rw [complement, selected, Finset.prod_sdiff (Finset.mem_powerset.mp H.2)]
  rw [Finset.prod_subtype Q (p := fun label : ℕ => label ∈ Q)
    (fun _ => Iff.rfl) (fun label => f (global label))]
  apply Finset.prod_congr rfl
  intro label _
  exact congrArg f (extend_read Q root label)

private theorem initial_tensor_append {d s n : ℕ}
    (f0 : OneParticleProbabilityDensity d)
    (root : Configuration d s) (tail : Configuration d n) :
    productDensity f0 (appendConfiguration root tail) =
      productDensity f0 root * productDensity f0 tail := by
  unfold productDensity
  rw [Fin.prod_univ_add]
  simp only [appendConfiguration_castAdd, appendConfiguration_natAdd]

private theorem scale_activity (d s n : ℕ) {epsilon : ℝ} (positive : 0 < epsilon) :
    epsilon ^ (s * (d - 1)) * (boltzmannGradActivity d epsilon).toReal ^ (s + n) =
      (boltzmannGradActivity d epsilon).toReal ^ n := by
  unfold boltzmannGradActivity
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal positive.le]
  rw [pow_add, ← mul_assoc]
  have cancel : epsilon ^ (s * (d - 1)) * ((epsilon⁻¹) ^ (d - 1)) ^ s = 1 := by
    rw [← pow_mul, Nat.mul_comm (d - 1) s, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ positive.ne')
  rw [cancel, one_mul]

private theorem sector_tensor_read {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (Q : Finset ℕ)
    (H : Equation570Subset Q) (root : LabelConfiguration d Q)
    (n : ℕ) (tail : Configuration d n) :
    equation570TensorComplement (fun point => (f0 point).toReal) H root *
        epsilon ^ (H.1.card * (d - 1)) *
        (initialSectorDensity epsilon f0 (appendConfiguration (head H root) tail)).toReal =
      ((grandCanonicalPartitionFunction d epsilon f0).toReal⁻¹ *
        (boltzmannGradActivity d epsilon).toReal ^ n *
        (∏ label : {label // label ∈ Q}, (f0 (root label)).toReal) *
        (∏ index : Fin n, (f0 (tail index)).toReal)) *
        (nonoverlapIndicator d (H.1.card + n) epsilon
          (appendConfiguration (head H root) tail)).toReal := by
  rw [initialSectorDensity_eq, initial_tensor_append]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    productDensity, ENNReal.toReal_prod]
  have scale := scale_activity d H.1.card n positive
  have tensor := tensor_split (fun point => (f0 point).toReal) Q H root
  calc
    _ = ((grandCanonicalPartitionFunction d epsilon f0).toReal⁻¹ *
        (epsilon ^ (H.1.card * (d - 1)) *
          (boltzmannGradActivity d epsilon).toReal ^ (H.1.card + n)) *
        (equation570TensorComplement (fun point => (f0 point).toReal) H root *
          (∏ index : Fin H.1.card, (f0 (head H root index)).toReal)) *
        (∏ index : Fin n, (f0 (tail index)).toReal)) *
        (nonoverlapIndicator d (H.1.card + n) epsilon
          (appendConfiguration (head H root) tail)).toReal := by ring
    _ = _ := by rw [scale, tensor]

end ActualInitialLocalSeries

open ActualInitialLocalSeries

/-- The local finite-subset polynomial of the actual hard-core initial law.
Strict close events are exactly complementary to each displayed nonoverlap
indicator; the original contact convention is therefore unchanged. -/
def actualInitialCumulantLocalPolynomial {d : ℕ} (epsilon : ℝ)
    (Q : Finset ℕ) (root : LabelConfiguration d Q) (n : ℕ)
    (tail : Configuration d n) : ℝ :=
  ∑ H : Equation570Subset Q, (-1 : ℝ) ^ (Q \ H.1).card *
    (nonoverlapIndicator d (H.1.card + n) epsilon
      (appendConfiguration (head H root) tail)).toReal

/-- Extract exactly the common initial tensor, partition normalization and
activity from the true local series kernel.  No graph majorant or locality
assumption is an input. -/
theorem actualInitialCumulantLocalKernel_eq_polynomial {d : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) (n : ℕ) (tail : Configuration d n) :
    actualInitialCumulantLocalKernel epsilon f0 Q root n tail =
      ((grandCanonicalPartitionFunction d epsilon f0).toReal⁻¹ *
        (boltzmannGradActivity d epsilon).toReal ^ n *
        (∏ label : {label // label ∈ Q}, (f0 (root label)).toReal) *
        (∏ index : Fin n, (f0 (tail index)).toReal)) *
      actualInitialCumulantLocalPolynomial epsilon Q root n tail := by
  unfold actualInitialCumulantLocalKernel actualInitialCumulantLocalPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  unfold coefficient
  calc
    _ = (-1 : ℝ) ^ (Q \ H.1).card *
        (equation570TensorComplement (fun point => (f0 point).toReal) H root *
          epsilon ^ (H.1.card * (d - 1)) *
          (initialSectorDensity epsilon f0
            (appendConfiguration (head H root) tail)).toReal) := by ring
    _ = _ := by rw [sector_tensor_read positive f0 Q H root n tail]; ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
