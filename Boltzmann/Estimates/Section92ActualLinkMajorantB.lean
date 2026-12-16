module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Definition73InputSignIsolation

/-!
# The initial-link majorant of a qualified PLUS source

Locked arXiv:2408.07818v3: the initial-link factor (3.9) (printed p. 33), its
relaxed threshold (10.1)–(10.2) (pp. 95–96), Definition 9.4(3a), (3e), (3f)
(pp. 83–84), Proposition 9.2(3)–(4) (p. 77) and the remark before (9.78)
(p. 89): in the initial-link case of Proposition 9.2(3)–(4) one extracts
`1_{e₁ ∼in e₂}` from `1_L^ε` and bounds `I_{M_j} ∘ 1_{e₁ ∼in e₂}` instead.

The link factor of a qualified source, `QualifiedSourceInput.linkValue`, is in
both families a product over the original link identities of values in
`{1, ε^υ}`: the regular family reads the relaxed factor of Proposition 10.1
(threshold `ε^(1-υ)`, any boundary convention), the error family an admissible
witness of the relation (3.9) (threshold `ε`). This module bounds it by a
product, over ANY chosen finite set of links, of one function of the link
separation, the **link majorant**
`linkMajorant d ε s = 1` for `s ≤ ε^(1-υ)` (Definition 9.4's `nearThreshold`)
and `ε^υ` (Definition 9.4's `farThreshold`) otherwise:

* `linkValue_le_prod_linkMajorant`: `linkValue z ≤ ∏ l ∈ A, linkMajorant (dist_l z)`
  for every finite set `A` of link identities; the factors outside `A` are at
  most one and are dropped;
* `linkMajorant_le_near_add_far`: `linkMajorant s ≤ 1_{s ≤ ε^(1-υ)} + ε^υ`, the
  near event of Definition 9.4 plus the far gain of (3.9);
* `initialLinkDistance_bottom_configuration`: the separation of a link in the
  literal bottom-end configuration of an all-edge state is the distance of the
  positions of its two bottom ends.

Every statement holds for `0 < ε ≤ 1`; no constant depends on the link set.

## Nonclaims

No goodness reading, no node transfer and no integral bound is proved here:
the majorant is a pointwise statement about the source's link factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkMajorantB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open HardSphere.Proposition97Qualified
open scoped BigOperators

noncomputable section

variable {d : ℕ}

/-! ## The thresholds -/

/-- The relaxed threshold of Proposition 10.1 is Definition 9.4's near
threshold `ε^(1-υ)`. -/
theorem relaxedThreshold_eq_nearThreshold (d : ℕ) (epsilon : ℝ) :
    Section10.initialLinkRelaxedThreshold d epsilon = RawIncidence.nearThreshold d epsilon :=
  rfl

/-- The far value of (3.9) is Definition 9.4's far threshold `ε^υ`. -/
theorem farFactor_eq_farThreshold (d : ℕ) (epsilon : ℝ) :
    initialLinkFarFactor d epsilon = RawIncidence.farThreshold d epsilon :=
  rfl

theorem farThreshold_pos {epsilon : ℝ} (positive : 0 < epsilon) :
    0 < RawIncidence.farThreshold d epsilon :=
  initialLinkFarFactor_pos positive

theorem farThreshold_le_one {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    RawIncidence.farThreshold d epsilon ≤ 1 :=
  Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le

/-- `ε ≤ ε^(1-υ)` for `0 < ε ≤ 1`. -/
theorem epsilon_le_nearThreshold {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    epsilon ≤ RawIncidence.nearThreshold d epsilon := by
  change epsilon ≤ epsilon ^ (1 - initialLinkUpsilon d)
  calc epsilon = epsilon ^ (1 : ℝ) := (Real.rpow_one epsilon).symm
    _ ≤ epsilon ^ (1 - initialLinkUpsilon d) :=
      Real.rpow_le_rpow_of_exponent_ge positive small (by linarith [initialLinkUpsilon_pos d])

/-! ## The link majorant -/

/-- **The link majorant**: `1` when the separation is at most Definition 9.4's
near threshold `ε^(1-υ)`, the far value `ε^υ` of (3.9) otherwise. -/
def linkMajorant (d : ℕ) (epsilon separation : ℝ) : ℝ :=
  if separation ≤ RawIncidence.nearThreshold d epsilon then 1
  else RawIncidence.farThreshold d epsilon

theorem linkMajorant_pos {epsilon : ℝ} (positive : 0 < epsilon) (separation : ℝ) :
    0 < linkMajorant d epsilon separation := by
  unfold linkMajorant
  split_ifs
  · exact zero_lt_one
  · exact farThreshold_pos positive

theorem linkMajorant_le_one {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (separation : ℝ) : linkMajorant d epsilon separation ≤ 1 := by
  unfold linkMajorant
  split_ifs
  · exact le_rfl
  · exact farThreshold_le_one positive small

/-- The far value is a lower bound of the majorant. -/
theorem farThreshold_le_linkMajorant {epsilon : ℝ} (positive : 0 < epsilon)
    (small : epsilon ≤ 1) (separation : ℝ) :
    RawIncidence.farThreshold d epsilon ≤ linkMajorant d epsilon separation := by
  unfold linkMajorant
  split_ifs
  · exact farThreshold_le_one positive small
  · exact le_rfl

theorem measurable_linkMajorant (d : ℕ) (epsilon : ℝ) :
    Measurable (linkMajorant d epsilon) := by
  unfold linkMajorant
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- **The near/far split of the majorant**: at most the indicator of Definition
9.4's near event `s ≤ ε^(1-υ)` plus the far gain `ε^υ`. -/
theorem linkMajorant_le_near_add_far {epsilon : ℝ} (positive : 0 < epsilon) (separation : ℝ) :
    linkMajorant d epsilon separation ≤
      (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 separation +
        RawIncidence.farThreshold d epsilon := by
  have farNonnegative := (farThreshold_pos (d := d) positive).le
  unfold linkMajorant
  split_ifs with near
  · rw [Set.indicator_of_mem (show separation ∈ Set.Iic (RawIncidence.nearThreshold d epsilon)
      from near)]
    simp only [Pi.one_apply]
    linarith
  · rw [Set.indicator_of_notMem (show separation ∉ Set.Iic (RawIncidence.nearThreshold d epsilon)
      from near)]
    linarith

/-- The same split as extended nonnegative reals. -/
theorem ofReal_linkMajorant_le_near_add_far {epsilon : ℝ} (positive : 0 < epsilon)
    (separation : ℝ) :
    ENNReal.ofReal (linkMajorant d epsilon separation) ≤
      (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 separation +
        ENNReal.ofReal (RawIncidence.farThreshold d epsilon) := by
  have bound := linkMajorant_le_near_add_far (d := d) positive separation
  have indicatorNonnegative :
      0 ≤ (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator (1 : ℝ → ℝ) separation :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) separation
  calc ENNReal.ofReal (linkMajorant d epsilon separation)
      ≤ ENNReal.ofReal ((Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 separation +
          RawIncidence.farThreshold d epsilon) := ENNReal.ofReal_le_ofReal bound
    _ = ENNReal.ofReal ((Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 separation) +
          ENNReal.ofReal (RawIncidence.farThreshold d epsilon) :=
        ENNReal.ofReal_add indicatorNonnegative (farThreshold_pos positive).le
    _ = _ := by
        congr 1
        by_cases near : separation ∈ Set.Iic (RawIncidence.nearThreshold d epsilon)
        · rw [Set.indicator_of_mem near, Set.indicator_of_mem near]
          simp only [Pi.one_apply, ENNReal.ofReal_one]
        · rw [Set.indicator_of_notMem near, Set.indicator_of_notMem near, ENNReal.ofReal_zero]

/-! ## Each family's single link factor is below the majorant -/

/-- The regular relaxed factor of Proposition 10.1 (threshold `ε^(1-υ)`), at
either boundary convention, is at most the majorant. -/
theorem relaxedFactor_le_linkMajorant (convention : InitialLinkBoundaryConvention)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1) (separation : ℝ) :
    Section10.initialLinkRelaxedFactor convention d epsilon separation ≤
      linkMajorant d epsilon separation := by
  unfold linkMajorant
  split_ifs with near
  · exact Section10.initialLinkRelaxedFactor_le_one convention positive.le small
  · have far : Section10.initialLinkRelaxedThreshold d epsilon < separation := by
      rw [relaxedThreshold_eq_nearThreshold]
      exact lt_of_not_ge near
    rw [Section10.initialLinkRelaxedFactor_of_gt convention far, farFactor_eq_farThreshold]

/-- A value admitted by the printed relation (3.9) (threshold `ε`) is at most the
majorant (threshold `ε^(1-υ) ≥ ε`). -/
theorem le_linkMajorant_of_relation {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    {separation value : ℝ}
    (relation : InitialLinkDistanceFactorRelation d epsilon separation value) :
    value ≤ linkMajorant d epsilon separation := by
  rcases relation with ⟨close, rfl⟩ | ⟨_, rfl⟩
  · unfold linkMajorant
    rw [ite_eq_left (close.trans (epsilon_le_nearThreshold positive small))]
  · rw [farFactor_eq_farThreshold]
    exact farThreshold_le_linkMajorant positive small separation

/-! ## The whole link factor -/

-- A product over all indices of factors in `[0, 1]` is at most the product of
-- dominating factors over any sub-family.
private theorem prod_univ_le_prod_subset {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (A : Finset ι) (nonneg : ∀ i, 0 ≤ f i) (le_one : ∀ i, f i ≤ 1)
    (dominated : ∀ i ∈ A, f i ≤ g i) :
    ∏ i, f i ≤ ∏ i ∈ A, g i := by
  calc ∏ i, f i = (∏ i ∈ Finset.univ \ A, f i) * ∏ i ∈ A, f i :=
        (Finset.prod_sdiff (Finset.subset_univ A)).symm
    _ ≤ 1 * ∏ i ∈ A, f i :=
        mul_le_mul_of_nonneg_right
          (Finset.prod_le_one₀ (fun i _ => nonneg i) (fun i _ => le_one i))
          (Finset.prod_nonneg fun i _ => nonneg i)
    _ = ∏ i ∈ A, f i := one_mul _
    _ ≤ ∏ i ∈ A, g i := Finset.prod_le_prod₀ (fun i _ => nonneg i) dominated

/-- **The link factor of a qualified source is at most the product of the
majorants of any set of its links**, in both families. The links outside `A`
contribute at most one. -/
theorem linkValue_le_prod_linkMajorant {source : InitialGainMolecule} {family : Family}
    {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (A : Finset source.molecule.data.incidence.Link)
    (z : Boltzmann.Configuration d source.molecule.data.incidence.lineCount) :
    input.linkValue z ≤ ∏ link ∈ A, linkMajorant d epsilon
      (initialLinkDistance source.molecule.wellFormed input.labels z link) := by
  cases family with
  | regular =>
      unfold QualifiedSourceInput.linkValue
      exact prod_univ_le_prod_subset _ _ A
        (fun link => (Section10.initialLinkRelaxedFactor_pos (input.initialLinks link)
          positive).le)
        (fun link => Section10.initialLinkRelaxedFactor_le_one (input.initialLinks link)
          positive.le small)
        (fun link _ => relaxedFactor_le_linkMajorant (input.initialLinks link) positive small _)
  | error =>
      change input.initialLinks.value z ≤ _
      rcases input.initialLinks.satisfies z with ⟨contribution, allowed, valueEq⟩
      rw [valueEq]
      change ∏ link, contribution link ≤ _
      refine prod_univ_le_prod_subset _ _ A (fun link => ((allowed link).pos positive).le)
        (fun link => ?_) (fun link _ => le_linkMajorant_of_relation positive small (allowed link))
      exact (le_linkMajorant_of_relation positive small (allowed link)).trans
        (linkMajorant_le_one positive small _)

/-- The link factor of a qualified source is nonnegative, in both families. -/
theorem linkValue_nonneg {source : InitialGainMolecule} {family : Family} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (positive : 0 < epsilon)
    (z : Boltzmann.Configuration d source.molecule.data.incidence.lineCount) :
    0 ≤ input.linkValue z := by
  cases family with
  | regular =>
      unfold QualifiedSourceInput.linkValue
      exact Finset.prod_nonneg fun link _ =>
        (Section10.initialLinkRelaxedFactor_pos (input.initialLinks link) positive).le
  | error =>
      change 0 ≤ input.initialLinks.value z
      exact ((input.initialLinks.satisfies z).pos positive).le


/-! ## The separation of a link in the bottom-end configuration -/

/-- The separation of a link in the literal bottom-end configuration of an
all-edge state is the distance of the positions of its two bottom ends. -/
theorem initialLinkDistance_bottom_configuration {source : InitialGainMolecule}
    (labels : NormalizedLineLabeling source.molecule.data.incidence)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (link : source.molecule.data.incidence.Link)
    (first second : source.molecule.data.incidence.BottomEnd)
    (ends : source.molecule.data.links.linkEnds link = Sym2.mk first second) :
    initialLinkDistance source.molecule.wellFormed labels
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          source.molecule.wellFormed.lineEndWellFormed labels d
          (definition73BottomEndPhaseRestriction raw.1)) link =
      dist (raw.1 first.1).1 (raw.1 second.1).1 := by
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk source.molecule.wellFormed labels _ link first
    second ends]
  simp only [definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply,
    RawIncidence.LineEndWellFormed.bottomEndOf_lineOfEdge,
    definition73BottomEndPhaseRestriction_apply]
  rfl

end

end Boltzmann.Estimates.Section92ActualLinkMajorantB
