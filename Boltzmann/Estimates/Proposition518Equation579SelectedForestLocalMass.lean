module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedMajorantLocality
public import Boltzmann.Estimates.Proposition518InitialCloseUnionSpatialDensity

/-!
# Local-mass integration of the equation-(5.79) selected forest

## Source map

Definition 1.6(3) and equation (1.32), printed on pages 13--14, place the
particle carriers used in Proposition 5.18 in the layer-zero logarithmic cap
regime.  They motivate the later scalar absorption but are not used here to
construct a cap or a small-epsilon threshold.  This module starts instead
from a measurable normalized one-particle density and an explicitly supplied
`AESpatialDensityBound`.

The Penrose identity (5.20) supplies the finite selected output used in
equation (5.77).  The concrete Lean specification records each output as an
element of its certified range.  Such a witness exposes a ranked orientation:
every selected edge has a parent and a child, rank strictly increases toward
the child, and distinct edge identities have distinct children.  Integrating
a child of maximal rank therefore removes one genuine leaf.  The closed-ball
local-mass estimate contributes

```text
rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d)
```

per selected edge.  Iterating with Mathlib's finite-coordinate marginal
integral proves the corresponding power indexed by the literal selected-edge
cardinality.

Equations (5.77)--(5.79), printed on page 55, retain the non-strict selected
close product on `L2` and regroup branches by the exact carrier identity
`H0 = H1 union p(L2)`.  The final theorem takes that identity through the
existing premise `h0Candidate F = H0`, transports the ranked endpoints to the
literal `LabelConfiguration d H0.1`, and integrates the existing
`equation579H0SelectedCloseProduct`.  Coordinates in `H1` are not endpoints
of `L2`; their normalized density factors integrate to one.  This is a
pre-absorption analytic step only, intended for the corrected route toward
(5.81)--(5.82) on printed page 56.

## Representation boundary and nonclaims

The explicit unordered-edge representation and rooted Penrose selection are
Lean implementation data.  The certified range is not identified with the
type of all forests.  Extracting one preimage of a range witness is neither
unique nor canonical, although the resulting integral bound is independent
of that choice.

Only the selected non-strict close factor is integrated.  This module does
not integrate the allowed-edge factor or a complete signed branch, construct
a spatial-density estimate, construct a molecule or exact-Clause-C source,
use or construct a molecule `configurationMap`, construct a branch integral
certificate, sum over `H0`, `H1`, or outputs, prove the printed (5.81) or
(5.82), obtain an epsilon-rate threshold, prove Proposition 5.18, or prove
Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ}

/-- The closed position-neighbour indicator, already in the codomain used by
`lintegral`. -/
private noncomputable def closedPositionPairIndicator
    (epsilon : ℝ) (first second : Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  if dist first.1 second.1 ≤ epsilon then 1 else 0

private theorem measurable_closedPositionPairIndicator_left
    (epsilon : ℝ) (anchor : Boltzmann.PhasePoint d) :
    Measurable (fun moving : Boltzmann.PhasePoint d ↦
      closedPositionPairIndicator epsilon anchor moving) := by
  unfold closedPositionPairIndicator
  have hposition : Measurable
      (fun moving : Boltzmann.PhasePoint d ↦ moving.1) := measurable_fst
  apply Measurable.ite
  · exact measurableSet_le (measurable_const.dist hposition) measurable_const
  · exact measurable_const
  · exact measurable_const

private theorem measurable_closedPositionPairIndicator_pi
    {Vertex : Type*} [Fintype Vertex]
    (epsilon : ℝ) (parent child : Vertex)
    : Measurable (fun z : Vertex → Boltzmann.PhasePoint d ↦
        closedPositionPairIndicator epsilon (z parent) (z child)) := by
  unfold closedPositionPairIndicator
  have hparent : Measurable
      (fun z : Vertex → Boltzmann.PhasePoint d ↦ (z parent).1) :=
    measurable_fst.comp (measurable_pi_apply parent)
  have hchild : Measurable
      (fun z : Vertex → Boltzmann.PhasePoint d ↦ (z child).1) :=
    measurable_fst.comp (measurable_pi_apply child)
  apply Measurable.ite
  · exact measurableSet_le (hparent.dist hchild) measurable_const
  · exact measurable_const
  · exact measurable_const

/-- A one-coordinate closed-ball estimate in precisely the multiplicative
form needed to remove a forest leaf. -/
private theorem lintegral_density_mul_closedPositionPairIndicator_le
    {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hf : Measurable f) {rho : ℝ≥0∞}
    (hrho : AESpatialDensityBound f rho)
    (hd : 0 < d) (anchor : Boltzmann.PhasePoint d) (epsilon : ℝ) :
    (∫⁻ moving : Boltzmann.PhasePoint d,
        f moving * closedPositionPairIndicator epsilon anchor moving ∂volume) ≤
      rho * ((ENNReal.ofReal epsilon) ^ d *
        euclideanBallVolumeConstant d) := by
  let closeSet : Set (Boltzmann.PhasePoint d) :=
    {moving | dist anchor.1 moving.1 ≤ epsilon}
  have hclose : MeasurableSet closeSet := by
    unfold closeSet
    measurability
  have hpoint :
      (fun moving : Boltzmann.PhasePoint d ↦
          f moving * closedPositionPairIndicator epsilon anchor moving) =
        closeSet.indicator f := by
    funext moving
    by_cases h : dist anchor.1 moving.1 ≤ epsilon
    · simp [closedPositionPairIndicator, closeSet, h]
    · simp [closedPositionPairIndicator, closeSet, h]
  have hunion :=
    lintegral_initialCloseUnion_le_of_aeSpatialDensityBound
      hf hrho hd ({()} : Finset Unit)
      (fun _ ↦ anchor.1) epsilon
  have hunionSet :
      (⋃ i : {i // i ∈ ({()} : Finset Unit)},
          {moving : Boltzmann.PhasePoint d |
            dist moving.1 anchor.1 ≤ epsilon}) = closeSet := by
    ext moving
    simp [closeSet, dist_comm]
  rw [hunionSet] at hunion
  rw [hpoint, lintegral_indicator hclose]
  simpa using hunion

private noncomputable def forestChildCloseIntegrand
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (parent child : Edge → Vertex) (epsilon : ℝ)
    (edges : Finset Edge) (z : Vertex → Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  (∏ vertex ∈ edges.image child, f (z vertex)) *
    ∏ edge ∈ edges,
      closedPositionPairIndicator epsilon (z (parent edge)) (z (child edge))

private theorem measurable_forestChildCloseIntegrand
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    (parent child : Edge → Vertex) (epsilon : ℝ) (edges : Finset Edge) :
    Measurable (forestChildCloseIntegrand f parent child epsilon edges) := by
  unfold forestChildCloseIntegrand
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro vertex _
    exact hf.comp (measurable_pi_apply vertex)
  · apply Finset.measurable_prod
    intro edge _
    exact measurable_closedPositionPairIndicator_pi epsilon
      (parent edge) (child edge)

private theorem lmarginal_const_mul
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (vertices : Finset Vertex) (constant : ℝ≥0∞)
    {g : (Vertex → Boltzmann.PhasePoint d) → ℝ≥0∞}
    (hg : Measurable g) (z : Vertex → Boltzmann.PhasePoint d) :
    (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume) vertices
      (fun y ↦ constant * g y)) z =
      constant *
        (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume) vertices g) z := by
  unfold MeasureTheory.lmarginal
  rw [lintegral_const_mul]
  exact hg.comp measurable_updateFinset

/-- A maximal-rank child is a genuine leaf among all remaining oriented
edges.  This is the exact combinatorial fact used by the integral induction. -/
private theorem maxRankChild_ne_parent_of_mem
    {Vertex Edge : Type*}
    (rank : Vertex → ℕ) (parent child : Edge → Vertex)
    (hrank : ∀ edge, rank (parent edge) < rank (child edge))
    {edge : Edge} {edges : Finset Edge}
    (hmax : ∀ other ∈ edges,
      rank (child other) ≤ rank (child edge))
    {other : Edge} (hother : other ∈ edges) :
    child edge ≠ parent other := by
  intro heq
  have hstrict := hrank other
  rw [← heq] at hstrict
  exact (Nat.not_lt_of_ge (hmax other hother)) hstrict

private theorem forestChildCloseIntegrand_insert_update
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (rank : Vertex → ℕ) (parent child : Edge → Vertex)
    (hrank : ∀ edge, rank (parent edge) < rank (child edge))
    (hchild : Function.Injective child)
    (epsilon : ℝ) (edge : Edge) (edges : Finset Edge)
    (hedge : edge ∉ edges)
    (hmax : ∀ other ∈ edges,
      rank (child other) ≤ rank (child edge))
    (z : Vertex → Boltzmann.PhasePoint d)
    (moving : Boltzmann.PhasePoint d) :
    forestChildCloseIntegrand f parent child epsilon (insert edge edges)
        (Function.update z (child edge) moving) =
      forestChildCloseIntegrand f parent child epsilon edges z *
        (f moving * closedPositionPairIndicator epsilon
          (z (parent edge)) moving) := by
  have hchildNotMem : child edge ∉ edges.image child := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨other, hother, heq⟩
    apply hedge
    rw [hchild heq.symm]
    exact hother
  have hparentNe : child edge ≠ parent edge := by
    intro heq
    have := hrank edge
    rw [← heq] at this
    exact (Nat.lt_irrefl _) this
  have hotherChildNe : ∀ other ∈ edges, child edge ≠ child other := by
    intro other hother heq
    apply hedge
    rw [hchild heq]
    exact hother
  have hotherParentNe : ∀ other ∈ edges, child edge ≠ parent other := by
    intro other hother
    exact maxRankChild_ne_parent_of_mem rank parent child hrank hmax hother
  unfold forestChildCloseIntegrand
  rw [Finset.image_insert, Finset.prod_insert hchildNotMem,
    Finset.prod_insert hedge]
  simp only [Function.update_self]
  have hdensity :
      ∏ vertex ∈ edges.image child,
          f (Function.update z (child edge) moving vertex) =
        ∏ vertex ∈ edges.image child, f (z vertex) := by
    apply Finset.prod_congr rfl
    intro vertex hvertex
    rcases Finset.mem_image.mp hvertex with ⟨other, hother, rfl⟩
    simp [Ne.symm (hotherChildNe other hother)]
  have hedges :
      ∏ other ∈ edges,
          closedPositionPairIndicator epsilon
            (Function.update z (child edge) moving (parent other))
            (Function.update z (child edge) moving (child other)) =
        ∏ other ∈ edges,
          closedPositionPairIndicator epsilon
            (z (parent other)) (z (child other)) := by
    apply Finset.prod_congr rfl
    intro other hother
    simp [Ne.symm (hotherParentNe other hother),
      Ne.symm (hotherChildNe other hother)]
  rw [hdensity, hedges]
  simp only [Function.update, Ne.symm hparentNe]
  ac_rfl

/-- Leaf elimination for every finite ranked oriented forest edge family.
Only child injectivity and strict parent-to-child rank growth are used. -/
private theorem lmarginal_forestChildCloseIntegrand_le
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    {rho : ℝ≥0∞} (hrho : AESpatialDensityBound f rho)
    (hd : 0 < d) (rank : Vertex → ℕ)
    (parent child : Edge → Vertex)
    (hrank : ∀ edge, rank (parent edge) < rank (child edge))
    (hchild : Function.Injective child)
    (epsilon : ℝ) (edges : Finset Edge)
    (z : Vertex → Boltzmann.PhasePoint d) :
    (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
      (edges.image child)
      (forestChildCloseIntegrand f parent child epsilon edges)) z ≤
      (rho * ((ENNReal.ofReal epsilon) ^ d *
        euclideanBallVolumeConstant d)) ^ edges.card := by
  let localMass := rho * ((ENNReal.ofReal epsilon) ^ d *
    euclideanBallVolumeConstant d)
  induction edges using Finset.induction_on_max_value (rank ∘ child) with
  | empty =>
      simp [forestChildCloseIntegrand]
  | insert edge edges hedge hmax ih =>
      have hchildNotMem : child edge ∉ edges.image child := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨other, hother, heq⟩
        apply hedge
        rw [hchild heq.symm]
        exact hother
      have hmeasInsert := measurable_forestChildCloseIntegrand
        hf parent child epsilon (insert edge edges)
      have hinner : ∀ x : Vertex → Boltzmann.PhasePoint d,
          (∫⁻ moving : Boltzmann.PhasePoint d,
              forestChildCloseIntegrand f parent child epsilon
                (insert edge edges)
                (Function.update x (child edge) moving) ∂volume) ≤
            localMass *
              forestChildCloseIntegrand f parent child epsilon edges x := by
        intro x
        have hpoint : ∀ moving : Boltzmann.PhasePoint d,
            forestChildCloseIntegrand f parent child epsilon
                (insert edge edges)
                (Function.update x (child edge) moving) =
              forestChildCloseIntegrand f parent child epsilon edges x *
                (f moving * closedPositionPairIndicator epsilon
                  (x (parent edge)) moving) := by
          intro moving
          exact forestChildCloseIntegrand_insert_update f rank parent child hrank
            hchild epsilon edge edges hedge hmax x moving
        simp_rw [hpoint]
        rw [lintegral_const_mul]
        · have hlocal :=
            lintegral_density_mul_closedPositionPairIndicator_le
              hf hrho hd (x (parent edge)) epsilon
          simpa [localMass, mul_comm] using
            (mul_le_mul' (a := forestChildCloseIntegrand f parent child
                epsilon edges x) (b := forestChildCloseIntegrand f parent child
                epsilon edges x) le_rfl hlocal)
        · exact hf.mul
            (measurable_closedPositionPairIndicator_left epsilon
              (x (parent edge)))
      rw [Finset.image_insert,
        MeasureTheory.lmarginal_insert'
          (forestChildCloseIntegrand f parent child epsilon
            (insert edge edges)) hmeasInsert hchildNotMem]
      calc
        (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
            (edges.image child)
            (fun x ↦ ∫⁻ moving : Boltzmann.PhasePoint d,
              forestChildCloseIntegrand f parent child epsilon
                (insert edge edges)
                (Function.update x (child edge) moving) ∂volume)) z ≤
            (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
              (edges.image child)
              (fun x ↦ localMass *
                forestChildCloseIntegrand f parent child epsilon edges x)) z :=
          MeasureTheory.lmarginal_mono hinner z
        _ = localMass *
            (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
              (edges.image child)
              (forestChildCloseIntegrand f parent child epsilon edges)) z := by
          exact lmarginal_const_mul (edges.image child) localMass
            (measurable_forestChildCloseIntegrand hf parent child epsilon edges) z
        _ ≤ localMass * localMass ^ edges.card := mul_le_mul' le_rfl ih
        _ = localMass ^ (insert edge edges).card := by
          rw [Finset.card_insert_of_notMem hedge, pow_succ']

private noncomputable def genericProductDensity
    {Vertex : Type*} [Fintype Vertex]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (z : Vertex → Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  ∏ vertex, f (z vertex)

private noncomputable def forestOutsideDensity
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (child : Edge → Vertex) (edges : Finset Edge)
    (z : Vertex → Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  ∏ vertex ∈ Finset.univ \ edges.image child, f (z vertex)

private theorem measurable_genericProductDensity
    {Vertex : Type*} [Fintype Vertex]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (genericProductDensity (Vertex := Vertex) f) := by
  unfold genericProductDensity
  exact measurable_pi_prod hf

private theorem genericProductDensity_eq_child_mul_outside
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (child : Edge → Vertex) (edges : Finset Edge)
    (z : Vertex → Boltzmann.PhasePoint d) :
    genericProductDensity f z =
      (∏ vertex ∈ edges.image child, f (z vertex)) *
        forestOutsideDensity f child edges z := by
  have hsubset : edges.image child ⊆ (Finset.univ : Finset Vertex) := by
    exact Finset.subset_univ _
  have hsplit := Finset.prod_sdiff hsubset
    (f := fun vertex ↦ f (z vertex))
  unfold genericProductDensity forestOutsideDensity
  rw [← hsplit]
  exact mul_comm _ _

private theorem forestOutsideDensity_updateFinset
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (child : Edge → Vertex) (edges : Finset Edge)
    (z : Vertex → Boltzmann.PhasePoint d)
    (y : (vertex : edges.image child) → Boltzmann.PhasePoint d) :
    forestOutsideDensity f child edges
        (Function.updateFinset z (edges.image child) y) =
      forestOutsideDensity f child edges z := by
  unfold forestOutsideDensity
  apply Finset.prod_congr rfl
  intro vertex hvertex
  have hnot : vertex ∉ edges.image child := (Finset.mem_sdiff.mp hvertex).2
  simp [Function.updateFinset, hnot]

private theorem childDensity_updateFinset
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (child : Edge → Vertex) (edges : Finset Edge)
    (z : Vertex → Boltzmann.PhasePoint d)
    (y : (vertex : edges.image child) → Boltzmann.PhasePoint d) :
    (∏ vertex ∈ edges.image child,
        f (Function.updateFinset z (edges.image child) y vertex)) =
      ∏ vertex : {vertex // vertex ∈ edges.image child}, f (y vertex) := by
  have hattach := Finset.prod_attach (edges.image child)
    (fun vertex ↦
      f (Function.updateFinset z (edges.image child) y vertex))
  simpa [Function.updateFinset] using hattach.symm

/-- Marginalizing a product density over an arbitrary literal finite
coordinate subset leaves the complementary density and the exact power of
the one-particle mass. -/
private theorem lmarginal_genericProductDensity
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    (child : Edge → Vertex) (edges : Finset Edge)
    (z : Vertex → Boltzmann.PhasePoint d) :
    (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
      (edges.image child) (genericProductDensity f)) z =
      forestOutsideDensity f child edges z *
        (∫⁻ moving : Boltzmann.PhasePoint d, f moving ∂volume) ^
          (edges.image child).card := by
  unfold MeasureTheory.lmarginal
  have hpoint : ∀ y :
      (vertex : edges.image child) → Boltzmann.PhasePoint d,
      genericProductDensity f
          (Function.updateFinset z (edges.image child) y) =
        forestOutsideDensity f child edges z *
          ∏ vertex : {vertex // vertex ∈ edges.image child}, f (y vertex) := by
    intro y
    rw [genericProductDensity_eq_child_mul_outside f child edges,
      forestOutsideDensity_updateFinset f child edges z y,
      childDensity_updateFinset f child edges z y, mul_comm]
  simp_rw [hpoint]
  rw [lintegral_const_mul]
  · rw [← MeasureTheory.volume_pi, lintegral_pi_prod hf,
      Fintype.card_coe]
  · exact measurable_pi_prod hf

/-- Product density on a literal finite vertex carrier, multiplied by the
closed position-neighbour indicators of a supplied finite ranked edge family.
The parent and child maps remain explicit representation data. -/
noncomputable def equation579RankedForestCloseIntegrand
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (parent child : Edge → Vertex) (epsilon : ℝ)
    (edges : Finset Edge) (z : Vertex → Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  genericProductDensity f z *
    ∏ edge ∈ edges,
      closedPositionPairIndicator epsilon (z (parent edge)) (z (child edge))

private theorem measurable_equation579RankedForestCloseIntegrand
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    (parent child : Edge → Vertex) (epsilon : ℝ) (edges : Finset Edge) :
    Measurable (equation579RankedForestCloseIntegrand f parent child epsilon edges) := by
  unfold equation579RankedForestCloseIntegrand
  apply Measurable.mul (measurable_genericProductDensity hf)
  apply Finset.measurable_prod
  intro edge _
  exact measurable_closedPositionPairIndicator_pi epsilon
    (parent edge) (child edge)

private theorem equation579RankedForestCloseIntegrand_eq_child_mul_outside
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (parent child : Edge → Vertex) (epsilon : ℝ)
    (edges : Finset Edge) (z : Vertex → Boltzmann.PhasePoint d) :
    equation579RankedForestCloseIntegrand f parent child epsilon edges z =
      forestOutsideDensity f child edges z *
        forestChildCloseIntegrand f parent child epsilon edges z := by
  rw [equation579RankedForestCloseIntegrand, forestChildCloseIntegrand,
    genericProductDensity_eq_child_mul_outside f child edges]
  ac_rfl

private theorem lmarginal_equation579RankedForestCloseIntegrand_eq
    {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    (parent child : Edge → Vertex) (epsilon : ℝ)
    (edges : Finset Edge) (z : Vertex → Boltzmann.PhasePoint d) :
    (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
      (edges.image child)
      (equation579RankedForestCloseIntegrand f parent child epsilon edges)) z =
      forestOutsideDensity f child edges z *
        (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
          (edges.image child)
          (forestChildCloseIntegrand f parent child epsilon edges)) z := by
  unfold MeasureTheory.lmarginal
  have hpoint : ∀ y :
      (vertex : edges.image child) → Boltzmann.PhasePoint d,
      equation579RankedForestCloseIntegrand f parent child epsilon edges
          (Function.updateFinset z (edges.image child) y) =
        forestOutsideDensity f child edges z *
          forestChildCloseIntegrand f parent child epsilon edges
            (Function.updateFinset z (edges.image child) y) := by
    intro y
    rw [equation579RankedForestCloseIntegrand_eq_child_mul_outside,
      forestOutsideDensity_updateFinset f child edges z y]
  simp_rw [hpoint]
  rw [lintegral_const_mul]
  exact (measurable_forestChildCloseIntegrand hf parent child epsilon edges).comp
    measurable_updateFinset

/-- The carrier-generic forest local-mass theorem.  Its hypotheses are exactly
the two analytic inputs and the two orientation fields used by leaf
elimination; no graph support is silently enlarged or quotiented. -/
theorem lintegral_rankedForestCloseIntegrand_le
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    [DecidableEq Vertex] [DecidableEq Edge]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    (hmass : (∫⁻ moving : Boltzmann.PhasePoint d, f moving ∂volume) = 1)
    {rho : ℝ≥0∞} (hrho : AESpatialDensityBound f rho)
    (hd : 0 < d) (rank : Vertex → ℕ)
    (parent child : Edge → Vertex)
    (hrank : ∀ edge, rank (parent edge) < rank (child edge))
    (hchild : Function.Injective child) (epsilon : ℝ) :
    (∫⁻ z : Vertex → Boltzmann.PhasePoint d,
        equation579RankedForestCloseIntegrand f parent child epsilon Finset.univ z ∂volume) ≤
      (rho * ((ENNReal.ofReal epsilon) ^ d *
        euclideanBallVolumeConstant d)) ^ Fintype.card Edge := by
  let localMass := rho * ((ENNReal.ofReal epsilon) ^ d *
    euclideanBallVolumeConstant d)
  let target : (Vertex → Boltzmann.PhasePoint d) → ℝ≥0∞ :=
    fun z ↦ localMass ^ Fintype.card Edge * genericProductDensity f z
  have hmeasSource : Measurable
      (equation579RankedForestCloseIntegrand f parent child epsilon
        (Finset.univ : Finset Edge)) :=
    measurable_equation579RankedForestCloseIntegrand hf parent child epsilon Finset.univ
  have hmeasTarget : Measurable target :=
    measurable_const.mul (measurable_genericProductDensity hf)
  have hmarginal :
      MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
          ((Finset.univ : Finset Edge).image child)
          (equation579RankedForestCloseIntegrand f parent child epsilon Finset.univ) ≤
        MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
          ((Finset.univ : Finset Edge).image child) target := by
    intro z
    rw [lmarginal_equation579RankedForestCloseIntegrand_eq hf parent child epsilon Finset.univ z]
    calc
      forestOutsideDensity f child Finset.univ z *
          (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
            ((Finset.univ : Finset Edge).image child)
            (forestChildCloseIntegrand f parent child epsilon Finset.univ)) z ≤
          forestOutsideDensity f child Finset.univ z *
            localMass ^ Fintype.card Edge := by
        apply mul_le_mul' le_rfl
        simpa [localMass] using
          (lmarginal_forestChildCloseIntegrand_le hf hrho hd rank parent child
            hrank hchild epsilon (Finset.univ : Finset Edge) z)
      _ = localMass ^ Fintype.card Edge *
          forestOutsideDensity f child Finset.univ z := mul_comm _ _
      _ = (MeasureTheory.lmarginal (fun _ : Vertex ↦ volume)
          ((Finset.univ : Finset Edge).image child) target) z := by
        unfold target
        rw [lmarginal_const_mul
          ((Finset.univ : Finset Edge).image child)
          (localMass ^ Fintype.card Edge)
          (measurable_genericProductDensity hf) z]
        rw [lmarginal_genericProductDensity hf child Finset.univ z, hmass,
          one_pow, mul_one]
  have hintegralPi := MeasureTheory.lintegral_le_of_lmarginal_le
    ((Finset.univ : Finset Edge).image child)
      hmeasSource hmeasTarget hmarginal
  calc
    (∫⁻ z : Vertex → Boltzmann.PhasePoint d,
        equation579RankedForestCloseIntegrand f parent child epsilon Finset.univ z ∂volume) =
        ∫⁻ z : Vertex → Boltzmann.PhasePoint d,
          equation579RankedForestCloseIntegrand f parent child epsilon Finset.univ z
            ∂Measure.pi (fun _ : Vertex ↦ volume) := by
      rw [MeasureTheory.volume_pi]
    _ ≤ ∫⁻ z : Vertex → Boltzmann.PhasePoint d, target z
          ∂Measure.pi (fun _ : Vertex ↦ volume) := hintegralPi
    _ = ∫⁻ z : Vertex → Boltzmann.PhasePoint d, target z ∂volume := by
      rw [MeasureTheory.volume_pi]
    _ = localMass ^ Fintype.card Edge *
          (∫⁻ z : Vertex → Boltzmann.PhasePoint d,
            genericProductDensity f z ∂volume) := by
      unfold target
      rw [lintegral_const_mul]
      exact measurable_genericProductDensity hf
    _ = localMass ^ Fintype.card Edge := by
      rw [show (∫⁻ z : Vertex → Boltzmann.PhasePoint d,
          genericProductDensity f z ∂volume) = 1 by
        unfold genericProductDensity
        rw [lintegral_pi_prod hf, hmass, one_pow], mul_one]

open Boltzmann.Combinatorics Boltzmann.Molecule

/-- The selection-range witness exposes the ranked orientation that the
public acyclicity theorem otherwise hides. -/
noncomputable def equation579SelectedRankedForestCertificate
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    FiniteUndirectedMultigraph.RankedForestCertificate
      ((equation579UnorderedPenroseData H1).graphAt F.1.1) := by
  let witness := Finset.mem_image.mp F.1.2
  let G := Classical.choose witness
  have hselection := (Classical.choose_spec witness).2
  rw [← hselection]
  exact
    (equation579UnorderedPenroseData H1).selectionRankedForestCertificate
      (equation579UnorderedPenroseLambda H1) G

private abbrev Equation579SelectedOutput
    {s : ℕ} (H1 : PaperLabelSubset s) :=
  {output : Equation579UnorderedPenroseForest H1 //
    output ∈ (equation579UnorderedPenroseSpecification H1).range
      (equation579UnorderedPenrosePossibleEdges H1)}

private abbrev Equation579SelectedEdge
    {s : ℕ} (H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1) :=
  {edge : Equation579UnorderedPenroseEdge H1 //
    edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}

private theorem equation579SelectedParent_mem_retainedH0
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (edge : Equation579SelectedEdge H1 F) :
    ((equation579SelectedRankedForestCertificate H1 F).edgeParent edge).1 ∈
      H0.1 := by
  apply equation579UnorderedPenroseSelectedEdge_vertex_mem_H0_of_h0Candidate_eq
    H0 H1 F hretained edge
  have hconnect :=
    (equation579SelectedRankedForestCertificate H1 F).connects edge
  change edge.1.1 = Sym2.mk
    ((equation579SelectedRankedForestCertificate H1 F).edgeParent edge)
    ((equation579SelectedRankedForestCertificate H1 F).edgeChild edge)
      at hconnect
  rw [hconnect]
  exact Sym2.mem_mk_left _ _

private theorem equation579SelectedChild_mem_retainedH0
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (edge : Equation579SelectedEdge H1 F) :
    ((equation579SelectedRankedForestCertificate H1 F).edgeChild edge).1 ∈
      H0.1 := by
  apply equation579UnorderedPenroseSelectedEdge_vertex_mem_H0_of_h0Candidate_eq
    H0 H1 F hretained edge
  have hconnect :=
    (equation579SelectedRankedForestCertificate H1 F).connects edge
  change edge.1.1 = Sym2.mk
    ((equation579SelectedRankedForestCertificate H1 F).edgeParent edge)
    ((equation579SelectedRankedForestCertificate H1 F).edgeChild edge)
      at hconnect
  rw [hconnect]
  exact Sym2.mem_mk_right _ _

private noncomputable def equation579SelectedParentOnH0
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    Equation579SelectedEdge H1 F →
      {label : ℕ // label ∈ H0.1} :=
  fun edge ↦
    ⟨((equation579SelectedRankedForestCertificate H1 F).edgeParent edge).1,
      equation579SelectedParent_mem_retainedH0 H0 H1 F hretained edge⟩

private noncomputable def equation579SelectedChildOnH0
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    Equation579SelectedEdge H1 F →
      {label : ℕ // label ∈ H0.1} :=
  fun edge ↦
    ⟨((equation579SelectedRankedForestCertificate H1 F).edgeChild edge).1,
      equation579SelectedChild_mem_retainedH0 H0 H1 F hretained edge⟩

private noncomputable def equation579SelectedRankOnH0
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (label : {label : ℕ // label ∈ H0.1}) : ℕ :=
  if hlabel : label.1 ∈ H1.1 then 0
  else
    (equation579SelectedRankedForestCertificate H1 F).rank
      ⟨label.1,
        (Finset.mem_powerset.mp H0.2) label.2,
        hlabel⟩

private theorem equation579SelectedRankOnH0_decreases
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    ∀ edge,
      equation579SelectedRankOnH0 H0 H1 F
          (equation579SelectedParentOnH0 H0 H1 F hretained edge) <
        equation579SelectedRankOnH0 H0 H1 F
          (equation579SelectedChildOnH0 H0 H1 F hretained edge) := by
  intro edge
  unfold equation579SelectedRankOnH0
    equation579SelectedParentOnH0 equation579SelectedChildOnH0
  simp only [dite_eq_right
    ((equation579SelectedRankedForestCertificate H1 F).edgeParent edge).2.2,
    dite_eq_right
      ((equation579SelectedRankedForestCertificate H1 F).edgeChild edge).2.2]
  exact (equation579SelectedRankedForestCertificate H1 F).rank_decreases edge

private theorem equation579SelectedChildOnH0_injective
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    Function.Injective
      (equation579SelectedChildOnH0 H0 H1 F hretained) := by
  intro first second heq
  apply (equation579SelectedRankedForestCertificate H1 F).edgeChild_injective
  apply Subtype.ext
  simpa [equation579SelectedChildOnH0] using congrArg Subtype.val heq

private theorem equation579H0SelectedEdge_eq_parent_child
    {s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (edge : Equation579SelectedEdge H1 F) :
    equation579H0SelectedEdge H0 H1 F hretained edge =
      Sym2.mk
        (equation579SelectedParentOnH0 H0 H1 F hretained edge)
        (equation579SelectedChildOnH0 H0 H1 F hretained edge) := by
  let cert := equation579SelectedRankedForestCertificate H1 F
  let P : PaperComplementLabel s H1.1 → Prop :=
    fun vertex ↦ vertex.1 ∈ H0.1
  let embed : ∀ vertex, P vertex → {label : ℕ // label ∈ H0.1} :=
    fun vertex hvertex ↦ ⟨vertex.1, hvertex⟩
  have hedgeProof : ∀ vertex ∈ edge.1.1, P vertex := by
    intro vertex hvertex
    exact equation579UnorderedPenroseSelectedEdge_vertex_mem_H0_of_h0Candidate_eq
      H0 H1 F hretained edge vertex hvertex
  have horientedProof : ∀ vertex ∈ Sym2.mk
      (cert.edgeParent edge) (cert.edgeChild edge), P vertex := by
    have hconnect := cert.connects edge
    change edge.1.1 = Sym2.mk (cert.edgeParent edge) (cert.edgeChild edge)
      at hconnect
    rw [← hconnect]
    exact hedgeProof
  let original : {pair : Sym2 (PaperComplementLabel s H1.1) //
      ∀ vertex ∈ pair, P vertex} := ⟨edge.1.1, hedgeProof⟩
  let oriented : {pair : Sym2 (PaperComplementLabel s H1.1) //
      ∀ vertex ∈ pair, P vertex} :=
    ⟨Sym2.mk (cert.edgeParent edge) (cert.edgeChild edge), horientedProof⟩
  have hpairs : original = oriented := by
    apply Subtype.ext
    exact cert.connects edge
  have hmapped := congrArg
    (fun pair ↦ pair.1.pmap embed pair.2) hpairs
  change edge.1.1.pmap embed hedgeProof =
    Sym2.mk
      (equation579SelectedParentOnH0 H0 H1 F hretained edge)
      (equation579SelectedChildOnH0 H0 H1 F hretained edge)
  calc
    edge.1.1.pmap embed hedgeProof =
        original.1.pmap embed original.2 := by rfl
    _ = oriented.1.pmap embed oriented.2 := hmapped
    _ = _ := by
      dsimp [oriented]
      rw [Sym2.pmap_pair]
      rfl

private theorem equation579H0SelectedEdgeDistance_eq_parent_child
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : LabelConfiguration d H0.1)
    (edge : Equation579SelectedEdge H1 F) :
    equation579H0SelectedEdgeDistance H0 H1 F hretained z edge =
      dist
        (Boltzmann.position
          (z (equation579SelectedParentOnH0 H0 H1 F hretained edge)))
        (Boltzmann.position
          (z (equation579SelectedChildOnH0 H0 H1 F hretained edge))) := by
  unfold equation579H0SelectedEdgeDistance
  rw [equation579H0SelectedEdge_eq_parent_child
    H0 H1 F hretained edge]
  rfl

private theorem
    closedPositionPairIndicator_eq_ofReal_selectedIndicator
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : LabelConfiguration d H0.1) (epsilon : ℝ)
    (edge : Equation579SelectedEdge H1 F) :
    closedPositionPairIndicator epsilon
        (z (equation579SelectedParentOnH0 H0 H1 F hretained edge))
        (z (equation579SelectedChildOnH0 H0 H1 F hretained edge)) =
      ENNReal.ofReal (penroseEventIndicator
        (equation579H0SelectedEdgeDistance H0 H1 F hretained z edge ≤
          epsilon)) := by
  rw [equation579H0SelectedEdgeDistance_eq_parent_child
    H0 H1 F hretained z edge]
  unfold closedPositionPairIndicator
  by_cases h : dist
      (Boltzmann.position
        (z (equation579SelectedParentOnH0 H0 H1 F hretained edge)))
      (Boltzmann.position
        (z (equation579SelectedChildOnH0 H0 H1 F hretained edge))) ≤ epsilon
  · unfold Boltzmann.position at h ⊢
    simp [h, penroseEventIndicator]
  · unfold Boltzmann.position at h ⊢
    simp [h, penroseEventIndicator]

private theorem equation579H0SelectedCloseProduct_eq_distanceProduct
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : LabelConfiguration d H0.1) (epsilon : ℝ) :
    equation579H0SelectedCloseProduct H0 H1 F hretained z epsilon =
      ∏ edge : Equation579SelectedEdge H1 F,
        penroseEventIndicator
          (equation579H0SelectedEdgeDistance H0 H1 F hretained z edge ≤
            epsilon) := by
  rfl

private theorem
    equation579RankedForestCloseIntegrand_eq_productDensity_mul_selectedClose
    {d s : ℕ} (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (H0 H1 : PaperLabelSubset s)
    (F : Equation579SelectedOutput H1)
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : LabelConfiguration d H0.1) (epsilon : ℝ) :
    equation579RankedForestCloseIntegrand f
        (equation579SelectedParentOnH0 H0 H1 F hretained)
        (equation579SelectedChildOnH0 H0 H1 F hretained)
        epsilon Finset.univ z =
      (∏ label, f (z label)) *
        ENNReal.ofReal
          (equation579H0SelectedCloseProduct H0 H1 F hretained z epsilon) := by
  unfold equation579RankedForestCloseIntegrand genericProductDensity
  congr 1
  rw [equation579H0SelectedCloseProduct_eq_distanceProduct]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro edge _
    exact
      closedPositionPairIndicator_eq_ofReal_selectedIndicator
        H0 H1 F hretained z epsilon edge
  · intro edge _
    by_cases h : equation579H0SelectedEdgeDistance
        H0 H1 F hretained z edge ≤ epsilon
    · simp [penroseEventIndicator, h]
    · simp [penroseEventIndicator, h]

/-- Exact selected-forest local-mass estimate for every retained branch.

The carrier is the supplied literal `H0`; `hretained` preserves the exact
identity `H0 = H1 union particleSupport F`.  Vertices in `H1` are not inserted
into the selected graph.  They occur only as normalized product-density
coordinates and therefore cost exactly one under integration. -/
theorem lintegral_equation579H0SelectedCloseProduct_le
    {d s : ℕ}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    (hmass : (∫⁻ moving : Boltzmann.PhasePoint d, f moving ∂volume) = 1)
    {rho : ℝ≥0∞} (hrho : AESpatialDensityBound f rho)
    (hd : 0 < d) (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (epsilon : ℝ) :
    (∫⁻ z : LabelConfiguration d H0.1,
        (∏ label, f (z label)) *
          ENNReal.ofReal
            (equation579H0SelectedCloseProduct
              H0 H1 F hretained z epsilon) ∂volume) ≤
      (rho * ((ENNReal.ofReal epsilon) ^ d *
        euclideanBallVolumeConstant d)) ^
        ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
  have hforest := lintegral_rankedForestCloseIntegrand_le
    hf hmass hrho hd (equation579SelectedRankOnH0 H0 H1 F)
      (equation579SelectedParentOnH0 H0 H1 F hretained)
      (equation579SelectedChildOnH0 H0 H1 F hretained)
      (equation579SelectedRankOnH0_decreases H0 H1 F hretained)
      (equation579SelectedChildOnH0_injective H0 H1 F hretained) epsilon
  simp_rw [equation579RankedForestCloseIntegrand_eq_productDensity_mul_selectedClose]
    at hforest
  simpa [Fintype.card_coe] using hforest

#print axioms equation579RankedForestCloseIntegrand
#print axioms lintegral_rankedForestCloseIntegrand_le
#print axioms equation579SelectedRankedForestCertificate
#print axioms lintegral_equation579H0SelectedCloseProduct_le

end

end Boltzmann.Estimates
