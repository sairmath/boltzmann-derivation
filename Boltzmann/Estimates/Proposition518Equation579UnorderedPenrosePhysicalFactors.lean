module

public import Boltzmann.Estimates.Proposition518Equation579FixedPenroseCoverage
public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseConstruction
public import Boltzmann.Statistical.ContactBoundary

/-!
# Physical factors for the concrete unordered Penrose output

Proposition 5.18 defines the initial-link factor in (5.72) and the non-strict
far and close relations in (5.73) on printed page 54.  On printed page 55,
(5.76) separates the retained labels, (5.77) applies the Penrose identity on
the complement, and (5.78)--(5.79) retain for each output the sign, selected
close factors, and allowed far factors.

The earlier unordered construction fixed the complement vertices, all
non-diagonal unordered edges, the complete possible-edge finset, the Penrose
specification, and its certified output type.  This module now supplies the
physical position distance and the two printed non-strict events on that
exact edge carrier.  For one certified concrete output, the final theorem
identifies the finite Penrose multiplier almost everywhere with the exact
signed product of its selected-close and allowed-far factors.  There are no
abstract edge, forest, possible-set, realization, or specification inputs.

The almost-everywhere qualifier is essential.  The finite Penrose algebra
contains the strict Boolean complement of the non-strict close event.  At
exact contact this complement is zero while the paper's non-strict far event
is one, so the corresponding pointwise identity is false.  Positive epsilon
makes every fixed contact sphere null; finiteness of the concrete allowed set
then transports the equality to the complete product without changing either
printed relation.

This checkpoint preserves the implementation choice of unordered pairs, the
noncanonical edge order, the internal truncation-disabling threshold, and the
literal selection range.  It does not prove that the paper chose this
representation or that every forest occurs, select a paper `L2`, or resolve
the no-isolated/singleton issue.  The paper uses position variables `x` on
printed page 54 and phase variables `z` on printed page 55; Lean deliberately
uses the position projection of a full `PaperConfiguration` and does not
resolve that notation ambiguity.  It does not identify these factors with a
`Molecule.initialLinkFactor`, construct the external, cross, or tensor factors
of (5.79), choose the unsubscripted carrier `H`, or combine `H1` with a paper
`H0`.  No signed sum over outputs or retained subsets, individual cumulant
identity, Proposition 5.18 estimate, zero-time bound, or Theorem 1 conclusion
is proved.  The statement is valid for the supplied fixed output, including
empty finite carriers, and inserts no dimension or positive-particle-number
premise beyond the paper caller's later requirements.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory Metric
open scoped BigOperators

noncomputable section

set_option autoImplicit false

private def equation579UnorderedPenrosePhase
    {d s : ℕ} {H1 : PaperLabelSubset s}
    (z : PaperConfiguration d s)
    (label : PaperComplementLabel s H1.1) : Boltzmann.PhasePoint d :=
  z ⟨label.1, label.2.1⟩

private def equation579UnorderedPenrosePairDistance
    {d s : ℕ} {H1 : PaperLabelSubset s}
    (z : PaperConfiguration d s)
    (edge : Sym2 (PaperComplementLabel s H1.1)) : ℝ :=
  Sym2.lift
    ⟨fun first second ↦
        dist
          (Boltzmann.position (equation579UnorderedPenrosePhase z first))
          (Boltzmann.position (equation579UnorderedPenrosePhase z second)),
      fun first second ↦
        dist_comm
          (Boltzmann.position (equation579UnorderedPenrosePhase z first))
          (Boltzmann.position (equation579UnorderedPenrosePhase z second))⟩ edge

/-- Physical position separation of one concrete unordered complement edge. -/
def equation579UnorderedPenroseEdgeDistance
    {d s : ℕ} {H1 : PaperLabelSubset s}
    (z : PaperConfiguration d s)
    (edge : Equation579UnorderedPenroseEdge H1) : ℝ :=
  equation579UnorderedPenrosePairDistance z edge.1

/-- The non-strict close event printed for selected edges in (5.77). -/
def equation579UnorderedPenroseCloseEvent
    {d s : ℕ} {H1 : PaperLabelSubset s}
    (z : PaperConfiguration d s) (epsilon : ℝ)
    (edge : Equation579UnorderedPenroseEdge H1) : Prop :=
  equation579UnorderedPenroseEdgeDistance z edge ≤ epsilon

/-- The non-strict far event printed for allowed edges in (5.77). -/
def equation579UnorderedPenrosePrintedFarEvent
    {d s : ℕ} {H1 : PaperLabelSubset s}
    (z : PaperConfiguration d s) (epsilon : ℝ)
    (edge : Equation579UnorderedPenroseEdge H1) : Prop :=
  epsilon ≤ equation579UnorderedPenroseEdgeDistance z edge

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

private theorem equation579UnorderedPenrosePairContactSet_volume_zero
    {d s : ℕ} {H1 : PaperLabelSubset s} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (edge : Sym2 (PaperComplementLabel s H1.1)) :
    volume
      {z : PaperConfiguration d s |
        equation579UnorderedPenrosePairDistance z edge = epsilon} = 0 := by
  induction edge using Sym2.inductionOn with
  | _ first second =>
      simpa [equation579UnorderedPenrosePairDistance,
        equation579UnorderedPenrosePhase] using
        (paperConfigurationContactSet_volume_zero hepsilon
          (⟨first.1, first.2.1⟩ : PaperParticleLabel s)
          (⟨second.1, second.2.1⟩ : PaperParticleLabel s))

private theorem equation579UnorderedPenroseEdgeContactSet_volume_zero
    {d s : ℕ} {H1 : PaperLabelSubset s} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (edge : Equation579UnorderedPenroseEdge H1) :
    volume
      {z : PaperConfiguration d s |
        equation579UnorderedPenroseEdgeDistance z edge = epsilon} = 0 := by
  simpa [equation579UnorderedPenroseEdgeDistance] using
    (equation579UnorderedPenrosePairContactSet_volume_zero
      (d := d) hepsilon edge.1)

private theorem equation579UnorderedPenroseCloseComplement_ae_eq_printedFar
    {d s : ℕ} {H1 : PaperLabelSubset s} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (edge : Equation579UnorderedPenroseEdge H1) :
    (fun z : PaperConfiguration d s ↦
      1 - penroseEventIndicator
        (equation579UnorderedPenroseCloseEvent z epsilon edge)) =ᵐ[volume]
      (fun z : PaperConfiguration d s ↦
        penroseEventIndicator
          (equation579UnorderedPenrosePrintedFarEvent z epsilon edge)) := by
  have hnot :
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        z ∉ {z : PaperConfiguration d s |
          equation579UnorderedPenroseEdgeDistance z edge = epsilon} :=
    measure_eq_zero_iff_ae_notMem.mp
      (equation579UnorderedPenroseEdgeContactSet_volume_zero hepsilon edge)
  filter_upwards [hnot] with z hz
  have hne :
      equation579UnorderedPenroseEdgeDistance z edge ≠ epsilon := by
    simpa using hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnfar :
        ¬ epsilon ≤ equation579UnorderedPenroseEdgeDistance z edge :=
      not_le_of_gt hlt
    simp [equation579UnorderedPenroseCloseEvent,
      equation579UnorderedPenrosePrintedFarEvent, penroseEventIndicator,
      hlt.le, hnfar]
  · have hnclose :
        ¬ equation579UnorderedPenroseEdgeDistance z edge ≤ epsilon :=
      not_le_of_gt hgt
    simp [equation579UnorderedPenroseCloseEvent,
      equation579UnorderedPenrosePrintedFarEvent, penroseEventIndicator,
      hgt.le, hnclose]

private theorem
    equation579UnorderedPenroseAllowedProduct_ae_eq_printedFarProduct
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (fun z : PaperConfiguration d s ↦
      ∏ edge ∈ penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1)
          ((equation579UnorderedPenroseSpecification H1).selected F.1)
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
        (1 - penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge))) =ᵐ[volume]
      (fun z : PaperConfiguration d s ↦
        ∏ edge ∈ penroseAllowedSet
            (equation579UnorderedPenrosePossibleEdges H1)
            ((equation579UnorderedPenroseSpecification H1).selected F.1)
            ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
          penroseEventIndicator
            (equation579UnorderedPenrosePrintedFarEvent z epsilon edge)) := by
  classical
  let allowed := penroseAllowedSet
    (equation579UnorderedPenrosePossibleEdges H1)
    ((equation579UnorderedPenroseSpecification H1).selected F.1)
    ((equation579UnorderedPenroseSpecification H1).forbidden F.1)
  have hall :
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        ∀ edge ∈ allowed,
          (1 - penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent z epsilon edge)) =
            penroseEventIndicator
              (equation579UnorderedPenrosePrintedFarEvent z epsilon edge) := by
    apply (Finset.eventually_all allowed).2
    intro edge _
    exact equation579UnorderedPenroseCloseComplement_ae_eq_printedFar
      hepsilon edge
  filter_upwards [hall] with z hz
  apply Finset.prod_congr rfl
  intro edge hedge
  exact hz edge hedge

/-- For the concrete unordered specification and one certified output, the
finite Penrose multiplier is almost everywhere the exact signed product of
the paper's non-strict selected-close and allowed-far factors. -/
theorem equation579UnorderedPenroseFixedMultiplier_ae_eq_printedPhysicalFactors
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (fun z : PaperConfiguration d s ↦
      equation579FixedPenroseMultiplier H1.1.card
        (equation579UnorderedPenrosePossibleEdges H1)
        (equation579UnorderedPenroseSpecification H1) F
        (equation579UnorderedPenroseCloseEvent z epsilon)) =ᵐ[volume]
      (fun z : PaperConfiguration d s ↦
        (-1 : ℝ) ^
            (H1.1.card +
              ((equation579UnorderedPenroseSpecification H1).selected
                F.1).card) *
          (∏ edge ∈
              (equation579UnorderedPenroseSpecification H1).selected F.1,
            penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent z epsilon edge)) *
        ∏ edge ∈ penroseAllowedSet
            (equation579UnorderedPenrosePossibleEdges H1)
            ((equation579UnorderedPenroseSpecification H1).selected F.1)
            ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
          penroseEventIndicator
            (equation579UnorderedPenrosePrintedFarEvent z epsilon edge)) := by
  have hallowed :=
    equation579UnorderedPenroseAllowedProduct_ae_eq_printedFarProduct
      (d := d) H1 F hepsilon
  filter_upwards [hallowed] with z hz
  unfold equation579FixedPenroseMultiplier
  rw [hz]

end

end Boltzmann.Estimates
