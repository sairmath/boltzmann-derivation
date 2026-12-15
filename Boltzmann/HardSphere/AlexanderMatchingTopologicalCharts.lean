module

public import Boltzmann.HardSphere.AlexanderMatchingOpenEmbedding
public import Boltzmann.HardSphere.AlexanderOrdinaryMatchingWindow
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# An actual topological chart atlas for the ordinary collision quotient

The model is the existing finite-dimensional real configuration space,
with its existing topology. For each nonempty genuine matching chronology
domain of horizon `2 * δ`, fixed-center evaluation is the proved open
embedding into the existing ordinary collision quotient. Its chart sends
the actual center value back to its literal initial configuration.

We use Mathlib's open-embedding extension of the ordinary open inclusion
of the chronology domain into configuration space. The resulting chart's
source is exactly the actual centered image and its target is exactly the
genuine chronology domain. An explicit member of that domain supplies the
nonemptiness required for the total off-source functions of a partial
homeomorphism; no domain-nonemptiness certificate is assumed globally.

Every ordinary quotient point is covered by the existing constructive
matching-window theorem, including empty matchings and tied disjoint
contacts. The atlas and a choice of chart at each point consequently give
an actual `ChartedSpace` value on the unchanged quotient topology.

This is only topological chart data. It neither replaces the quotient
topology nor asserts Hausdorff separation, a smooth transition theorem,
or a full smooth-flow/manifold result. The charted-space value is explicit
and opt-in, so no global instance selection is changed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology
open Boltzmann.Kinetic

/-- The actual inverse-centered matching chart, extended only as a total
function outside its open source. `witness` is an actual point of the
genuine chronology domain and supplies its nonemptiness, not an assumed
inverse, image, regularity or trajectory-realization property. -/
def matchingTopologicalChart
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (Boltzmann.Configuration d N) := by
  letI : Nonempty (matchingChronologyDomain (d := d) ε (2 * δ) M) := ⟨witness⟩
  let inclusion : OpenPartialHomeomorph (matchingChronologyDomain ε (2 * δ) M)
      (Boltzmann.Configuration d N) :=
    (isOpen_matchingChronologyDomain ε (2 * δ) M).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : matchingChronologyDomain ε (2 * δ) M → Boltzmann.Configuration d N)
  exact inclusion.lift_openEmbedding (isOpenEmbedding_matchingCenteredQuotientEvaluation hε hδ M)

/-- The chart source is precisely the actual fixed-center image, not a
supplied open neighborhood or a saturation assumption. -/
theorem matchingTopologicalChart_source
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    (matchingTopologicalChart hε hδ M witness).source =
      range (matchingCenteredQuotientEvaluation hε hδ M) := by
  simp only [matchingTopologicalChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, image_univ]

/-- The chart target is exactly the existing open Euclidean matching
chronology domain, with all its literal full-window geometric tests. -/
theorem matchingTopologicalChart_target
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    (matchingTopologicalChart hε hδ M witness).target =
      matchingChronologyDomain ε (2 * δ) M := by
  simp only [matchingTopologicalChart, OpenPartialHomeomorph.lift_openEmbedding_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe_subtype, Set.ofPred_mem_eq]

/-- On the genuine centered image the chart is the exact initial anchor,
not a selected outgoing representative or an abstract coordinate witness. -/
theorem matchingTopologicalChart_apply_center
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness V : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    matchingTopologicalChart hε hδ M witness
      (matchingCenteredQuotientEvaluation hε hδ M V) =
      (V : Boltzmann.Configuration d N) := by
  simp only [matchingTopologicalChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]

/-- The chart inverse on its exact Euclidean target is the actual
fixed-center physical candidate evaluated in the unchanged quotient. -/
theorem matchingTopologicalChart_symm_apply
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness V : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    (matchingTopologicalChart hε hδ M witness).symm (V : Boltzmann.Configuration d N) =
      matchingCenteredQuotientEvaluation hε hδ M V := by
  have member : matchingCenteredQuotientEvaluation hε hδ M V ∈
      (matchingTopologicalChart hε hδ M witness).source := by
    rw [matchingTopologicalChart_source]
    exact ⟨V, rfl⟩
  have inverse := (matchingTopologicalChart hε hδ M witness).left_inv member
  rw [matchingTopologicalChart_apply_center] at inverse
  exact inverse

/-- The atlas consists only of the actual matching charts constructed
above, for positive half-horizons and actual members of their domains.
No arbitrary local homeomorphism is inserted to complete the cover. -/
def alexanderMatchingAtlas
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Set (OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (Boltzmann.Configuration d N)) :=
  {e | ∃ m : ℕ, ∃ M : CollisionLabelMatching N m, ∃ δ : ℝ, ∃ hδ : 0 < δ,
    ∃ witness : matchingChronologyDomain ε (2 * δ) M,
      e = matchingTopologicalChart hε hδ M witness}

/-- Constructive matching-window coverage and actual centered evaluation
cover every point of the full ordinary collision quotient by this atlas.
The free anchor, active matching and incoming representative are obtained
from the existing source theorem, not supplied as coverage assumptions. -/
theorem exists_alexanderMatchingAtlas_chart
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : AlexanderCollisionQuotient d N ε hε) :
    ∃ e ∈ alexanderMatchingAtlas hε, q ∈ e.source := by
  obtain ⟨z, _incoming, represents, m, M, δ, hδ, _carrier, domain, _roots, actual⟩ :=
    exists_matchingWindow_of_ordinaryQuotient hε q
  let W : matchingChronologyDomain ε (2 * δ) M :=
    ⟨configurationFreeTransport (-δ) z.1.1, domain⟩
  have sameOrdinary : matchingOrdinaryConfigurationAt M W ⟨δ, hδ.le, by linarith⟩ = z := by
    apply Subtype.ext
    apply Subtype.ext
    exact actual
  have centered : matchingCenteredQuotientEvaluation hε hδ M W = q := by
    change alexanderCollisionQuotientMk hε
      (matchingOrdinaryConfigurationAt M W ⟨δ, hδ.le, by linarith⟩) = q
    rw [sameOrdinary]
    exact represents
  refine ⟨matchingTopologicalChart hε hδ M W, ⟨m, M, δ, hδ, W, rfl⟩, ?_⟩
  rw [matchingTopologicalChart_source]
  exact ⟨W, centered⟩

/-- An explicit topological charted-space structure on the existing
ordinary collision quotient, modelled on the actual real configuration
space. All atlas members and their covering property are proved above.
Use this value locally as an instance when desired; it asserts no smooth
compatibility or separation property and changes no underlying topology. -/
@[reducible]
def alexanderMatchingChartedSpace
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ChartedSpace (Boltzmann.Configuration d N) (AlexanderCollisionQuotient d N ε hε) where
  atlas := alexanderMatchingAtlas hε
  chartAt q := Classical.choose (exists_alexanderMatchingAtlas_chart hε q)
  mem_chart_source q := (Classical.choose_spec (exists_alexanderMatchingAtlas_chart hε q)).2
  chart_mem_atlas q := (Classical.choose_spec (exists_alexanderMatchingAtlas_chart hε q)).1

end Boltzmann.HardSphere
