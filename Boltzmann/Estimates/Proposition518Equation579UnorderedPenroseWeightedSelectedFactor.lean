module

public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenrosePhysicalFactors
public import Boltzmann.Molecule.InitialLinkBoundaryConvention

/-!
# Weighted selected factor for the concrete unordered Penrose output

Equation (5.72) on printed page 54 defines the weighted initial-link relation
with overlapping non-strict near and far branches.  Equation (5.77) on
printed page 55 supplies the selected close product retained for a fixed
Penrose output in (5.79).  For one certified output of the concrete unordered
Penrose specification, this module bounds that selected close product almost
everywhere by the product of `initialLinkDistanceFactor` on exactly the same
selected-edge subtype.  The caller may independently choose either equality
convention on every selected edge.

The proof first uses the `.near` convention, for which each non-strict close
indicator is bounded pointwise by its weighted factor, and then transports
the finite product to the caller's conventions almost everywhere.  This
qualifier is essential: the two printed branches overlap at exact contact,
so arbitrary deterministic equality conventions need not agree pointwise.
Positive epsilon makes each fixed contact sphere null, and finiteness of the
selected carrier transports this fact to the product.  `Finset.prod_attach`
identifies the finset product with the subtype product without changing edge
multiplicities.  Empty selected carriers, dimension zero, and zero particle
number are retained; the theorem adds no dimension, `epsilon < 1`,
nonoverlap, or positive-particle-number premise.

The paper writes position variables `x` in (5.72) and phase variables `z` in
(5.77).  Lean evaluates the position projection of a full
`PaperConfiguration`; this is an explicit representation choice and does not
resolve that notation ambiguity.  The right-hand side is only the weighted
product on the selected concrete edges.  It is not a
`Molecule.initialLinkFactor`, and this module constructs no molecule data,
well-formed link carrier, normalized labeling, or transport between molecule
and paper configurations.  It does not select the paper's `L2`, prove a
no-isolated or singleton statement, or identify the selected carrier with a
paper initial-link carrier.  It does not include the allowed-far product or
the complete Penrose multiplier, nor any sign, retained tensor, external,
cross, or ambient factor; choose `H` or `H0`; or sum over outputs or retained
subsets.  No individual cumulant identity, full signed equation (5.79),
measurability or integral estimate, Proposition 5.18 bound, `B0` estimate,
epsilon threshold, zero-time estimate, or Theorem 1 conclusion is proved.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false

private theorem paperConfigurationContactSet_volume_zero
    {d s : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (first second : PaperParticleLabel s) :
    volume
      {z : PaperConfiguration d s |
        dist (Boltzmann.position (z first))
          (Boltzmann.position (z second)) = epsilon} = 0 := by
  let firstFin := paperParticleLabelEquivFin s first
  let secondFin := paperParticleLabelEquivFin s second
  let contact : Set (Boltzmann.Configuration d s) :=
    {z |
      dist (Boltzmann.position (z firstFin))
        (Boltzmann.position (z secondFin)) = epsilon}
  have hcontactMeasurable : MeasurableSet contact := by
    unfold contact Boltzmann.position
    measurability
  have hcontactZero : volume contact = 0 := by
    exact Boltzmann.Statistical.configurationContactSet_volume_zero
      hepsilon firstFin secondFin
  have hpreimage :
      {z : PaperConfiguration d s |
        dist (Boltzmann.position (z first))
          (Boltzmann.position (z second)) = epsilon} =
        paperConfigurationToConfiguration ⁻¹' contact := by
    ext z
    change
      (dist (Boltzmann.position (z first))
          (Boltzmann.position (z second)) = epsilon) ↔
        dist
            (Boltzmann.position
              (paperConfigurationToConfiguration z firstFin))
            (Boltzmann.position
              (paperConfigurationToConfiguration z secondFin)) = epsilon
    rw [paperConfigurationToConfiguration_apply,
      paperConfigurationToConfiguration_apply]
    have hfirst : finToPaperParticleLabel firstFin = first := by
      dsimp [firstFin]
      exact (paperParticleLabelEquivFin s).symm_apply_apply first
    have hsecond : finToPaperParticleLabel secondFin = second := by
      dsimp [secondFin]
      exact (paperParticleLabelEquivFin s).symm_apply_apply second
    rw [hfirst, hsecond]
  rw [hpreimage,
    (measurePreserving_paperConfigurationToConfiguration d s).measure_preimage
      hcontactMeasurable.nullMeasurableSet,
    hcontactZero]

private theorem equation579UnorderedPenroseEdgeContactSet_volume_zero
    {d s : ℕ} {H1 : PaperLabelSubset s} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (edge : Equation579UnorderedPenroseEdge H1) :
    volume
      {z : PaperConfiguration d s |
        equation579UnorderedPenroseEdgeDistance z edge = epsilon} = 0 := by
  rcases edge with ⟨edge, hedge⟩
  induction edge using Sym2.inductionOn with
  | _ first second =>
      change volume
        {z : PaperConfiguration d s |
          dist (Boltzmann.position (z ⟨first.1, first.2.1⟩))
            (Boltzmann.position (z ⟨second.1, second.2.1⟩)) = epsilon} = 0
      exact paperConfigurationContactSet_volume_zero hepsilon
        ⟨first.1, first.2.1⟩ ⟨second.1, second.2.1⟩

private theorem equation579UnorderedPenroseInitialLinkFactor_boundary_ae_eq
    {d s : ℕ} {H1 : PaperLabelSubset s} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (first second : InitialLinkBoundaryConvention)
    (edge : Equation579UnorderedPenroseEdge H1) :
    (fun z : PaperConfiguration d s ↦
      initialLinkDistanceFactor first d epsilon
        (equation579UnorderedPenroseEdgeDistance z edge)) =ᵐ[volume]
      (fun z : PaperConfiguration d s ↦
        initialLinkDistanceFactor second d epsilon
          (equation579UnorderedPenroseEdgeDistance z edge)) := by
  have hnot :
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        equation579UnorderedPenroseEdgeDistance z edge ≠ epsilon :=
    measure_eq_zero_iff_ae_notMem.mp
      (equation579UnorderedPenroseEdgeContactSet_volume_zero hepsilon edge)
  filter_upwards [hnot] with z hz
  exact initialLinkDistanceFactorRelation_unique_of_ne hz
    (initialLinkDistanceFactor_satisfies_printed_relation first d epsilon _)
    (initialLinkDistanceFactor_satisfies_printed_relation second d epsilon _)

private theorem equation579UnorderedPenroseSelectedInitialLinkProduct_boundary_ae_eq
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (first second :
      {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
          InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (fun z : PaperConfiguration d s ↦
      ∏ edge :
          {edge : Equation579UnorderedPenroseEdge H1 //
            edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
        initialLinkDistanceFactor (first edge) d epsilon
          (equation579UnorderedPenroseEdgeDistance z edge.1)) =ᵐ[volume]
      (fun z : PaperConfiguration d s ↦
        ∏ edge :
            {edge : Equation579UnorderedPenroseEdge H1 //
              edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
          initialLinkDistanceFactor (second edge) d epsilon
            (equation579UnorderedPenroseEdgeDistance z edge.1)) := by
  classical
  let selected :=
    {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}
  have hall :
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        ∀ edge ∈ (Finset.univ : Finset selected),
          initialLinkDistanceFactor (first edge) d epsilon
              (equation579UnorderedPenroseEdgeDistance z edge.1) =
            initialLinkDistanceFactor (second edge) d epsilon
              (equation579UnorderedPenroseEdgeDistance z edge.1) := by
    apply (Finset.eventually_all (Finset.univ : Finset selected)).2
    intro edge _
    exact equation579UnorderedPenroseInitialLinkFactor_boundary_ae_eq
      hepsilon (first edge) (second edge) edge.1
  filter_upwards [hall] with z hz
  apply Finset.prod_congr rfl
  intro edge hedge
  exact hz edge hedge

private theorem equation579UnorderedPenroseCloseFactor_le_initialLinkFactor_near
    {d s : ℕ} {H1 : PaperLabelSubset s}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (z : PaperConfiguration d s)
    (edge : Equation579UnorderedPenroseEdge H1) :
    penroseEventIndicator
        (equation579UnorderedPenroseCloseEvent z epsilon edge) ≤
      initialLinkDistanceFactor .near d epsilon
        (equation579UnorderedPenroseEdgeDistance z edge) := by
  rcases lt_trichotomy
      (equation579UnorderedPenroseEdgeDistance z edge) epsilon with
    hlt | heq | hgt
  · simp [equation579UnorderedPenroseCloseEvent,
      penroseEventIndicator, hlt, hlt.le]
  · subst epsilon
    simp [equation579UnorderedPenroseCloseEvent, penroseEventIndicator]
  · have hnle :
        ¬ equation579UnorderedPenroseEdgeDistance z edge ≤ epsilon :=
      not_le_of_gt hgt
    simp [equation579UnorderedPenroseCloseEvent,
      penroseEventIndicator, hgt, hnle,
      (initialLinkFarFactor_pos hepsilon).le]

/-- For any deterministic equality convention on the concrete selected-edge
subtype, the selected non-strict close product is almost everywhere bounded
by the corresponding weighted equation-(5.72) product. -/
theorem equation579UnorderedPenroseSelectedCloseProduct_ae_le_weightedSelectedFactor
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (boundary :
      {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
          InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      (∏ edge ∈
          (equation579UnorderedPenroseSpecification H1).selected F.1,
        penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge)) ≤
        ∏ edge :
            {edge : Equation579UnorderedPenroseEdge H1 //
              edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
          initialLinkDistanceFactor (boundary edge) d epsilon
            (equation579UnorderedPenroseEdgeDistance z edge.1) := by
  classical
  have hae :=
    equation579UnorderedPenroseSelectedInitialLinkProduct_boundary_ae_eq
      (d := d) H1 F (fun _ ↦ .near) boundary hepsilon
  filter_upwards [hae] with z hz
  rw [← hz, ← Finset.prod_attach]
  apply Finset.prod_le_prod₀
  · intro edge _
    by_cases hclose : equation579UnorderedPenroseCloseEvent z epsilon edge.1
    · simp [penroseEventIndicator, hclose]
    · simp [penroseEventIndicator, hclose]
  · intro edge _
    exact equation579UnorderedPenroseCloseFactor_le_initialLinkFactor_near
      hepsilon z edge.1

end

end Boltzmann.Estimates
