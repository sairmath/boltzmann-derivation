module

public import Boltzmann.Estimates.Proposition518Equation580SupportBridge
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Paper-label carriers for equation (5.80)

The sentence preceding (5.80) fixes `H1 subset [s]` and defines a specific
neighbor set `K subset [s+1:s+n]`.  This module keeps both paper carriers
literal and one-based:

* an `H1` label is a natural number equipped with membership in `H1`;
* a tail label is a natural number in `Finset.Icc (s + 1) (s + n)`.

In particular, the retained carrier is not silently replaced by `Fin`.  The
tail interval has an explicit equivalence with `Fin n`, including when
`n = 0`; the inverse sends `i` to the printed label `s + 1 + i`.  Private
coordinate lemmas verify that these choices are exactly the `Fin.castAdd` and
`Fin.natAdd` coordinates of `Statistical.appendConfiguration`.

There was no prior tracked object for the source's specific set `K`, so
`equation580PaperNeighborSet` is the minimal source boundary introduced here.
It is the set defined in the prose before (5.80), not an arbitrary set named
`K` in the sum on the right-hand side of (5.80).  The map and cardinality
bridges below identify it with the generic canonical-tail neighbor set.

The final theorem specializes the support-aware packing result.  It does not
yet prove that the selected `K` has right-hand indicator product equal to one,
embed that term in the full sum over `K`, assemble the zero/nonzero pointwise
cases of (5.80), or prove Proposition 5.18.  The position-valued boundary
follows the existing conservative candidate interpretation and does not
resolve equation (5.73)'s `z` versus spatial-position notation ambiguity.  No
forest, cumulant, (5.81)--(5.82), or zero-time-rate conclusion is claimed.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The literal natural-number subtype of labels in `H1 subset [s]`. -/
abbrev Equation580RetainedLabel {s : ℕ} (H1 : PaperLabelSubset s) :=
  {label : ℕ // label ∈ H1.1}

/-- The literal one-based tail-label interval `[s+1:s+n]`. -/
abbrev Equation580TailLabel (s n : ℕ) :=
  {label : ℕ // label ∈ Finset.Icc (s + 1) (s + n)}

private def equation580RetainedLabelEquivPaperSubtype
    {s : ℕ} (H1 : PaperLabelSubset s) :
    Equation580RetainedLabel H1 ≃
      {label : PaperParticleLabel s // label.1 ∈ H1.1} where
  toFun label :=
    ⟨⟨label.1, (Finset.mem_powerset.mp H1.2) label.2⟩, label.2⟩
  invFun label := ⟨label.1.1, label.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact reindexing of `[s+1:s+n]` by canonical zero-based tail
coordinates.  It is valid without a nonemptiness assumption on the interval. -/
def equation580TailLabelEquivFin (s n : ℕ) :
    Equation580TailLabel s n ≃ Fin n where
  toFun label := ⟨label.1 - (s + 1), by
    have hlabel := Finset.mem_Icc.mp label.2
    omega⟩
  invFun index := ⟨s + 1 + index.1, by
    apply Finset.mem_Icc.mpr
    omega⟩
  left_inv label := by
    apply Subtype.ext
    have hlabel := Finset.mem_Icc.mp label.2
    simp only
    omega
  right_inv index := by
    apply Fin.ext
    simp only
    omega

private theorem equation580TailLabelEquivFin_apply
    {s n : ℕ} (label : Equation580TailLabel s n) :
    (equation580TailLabelEquivFin s n label).1 = label.1 - (s + 1) :=
  rfl

private theorem equation580TailLabelEquivFin_symm_apply
    {s n : ℕ} (index : Fin n) :
    ((equation580TailLabelEquivFin s n).symm index).1 =
      s + 1 + index.1 :=
  rfl

private def equation580RetainedPosition
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    Equation580RetainedLabel H1 → Boltzmann.Position d :=
  fun label ↦ Boltzmann.position (restrictPaperConfiguration H1 z label)

private def equation580TailPosition
    {d s n : ℕ} (zTail : Boltzmann.Configuration d n) :
    Equation580TailLabel s n → Boltzmann.Position d :=
  fun label ↦ Boltzmann.position
    (zTail (equation580TailLabelEquivFin s n label))

private theorem equation580RetainedPosition_eq_appendConfiguration
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n)
    (label : Equation580RetainedLabel H1) :
    equation580RetainedPosition H1 z label =
      Boltzmann.position
        (appendConfiguration (paperConfigurationToConfiguration z) zTail
          (Fin.castAdd n
            (paperParticleLabelEquivFin s
              ((equation580RetainedLabelEquivPaperSubtype H1 label).1)))) := by
  unfold equation580RetainedPosition restrictPaperConfiguration
  rw [appendConfiguration_castAdd, paperConfigurationToConfiguration_apply]
  apply congrArg Boltzmann.position
  apply congrArg z
  change ((equation580RetainedLabelEquivPaperSubtype H1 label).1) =
    (paperParticleLabelEquivFin s).symm
      (paperParticleLabelEquivFin s
        ((equation580RetainedLabelEquivPaperSubtype H1 label).1))
  exact ((paperParticleLabelEquivFin s).symm_apply_apply
    ((equation580RetainedLabelEquivPaperSubtype H1 label).1)).symm

private theorem equation580TailPosition_eq_appendConfiguration
    {d s n : ℕ} (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (label : Equation580TailLabel s n) :
    equation580TailPosition zTail label =
      Boltzmann.position
        (appendConfiguration (paperConfigurationToConfiguration z) zTail
          (Fin.natAdd s (equation580TailLabelEquivFin s n label))) := by
  simp [equation580TailPosition]

/-- The specific tail-neighbor set `K` defined in the prose immediately before
(5.80), on the literal paper tail interval. -/
noncomputable def equation580PaperNeighborSet
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    Finset (Equation580TailLabel s n) := by
  classical
  exact Finset.univ.filter fun tailLabel ↦
    ∃ retainedLabel : Equation580RetainedLabel H1,
      dist (equation580RetainedPosition H1 z retainedLabel)
        (equation580TailPosition zTail tailLabel) ≤ epsilon

/-- Reindexing the literal paper set `K` by `[s+1:s+n] equiv Fin n` gives the
generic neighbor set on canonical tail coordinates. -/
theorem equation580PaperNeighborSet_map_eq_retainedTailNeighborSet
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    (equation580PaperNeighborSet H1 z zTail epsilon).map
        (equation580TailLabelEquivFin s n).toEmbedding =
      retainedTailNeighborSet
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun index : Fin n ↦ Boltzmann.position (zTail index)) epsilon := by
  classical
  ext index
  simp only [Finset.mem_map, equation580PaperNeighborSet,
    Finset.mem_filter, Finset.mem_univ, true_and, retainedTailNeighborSet]
  constructor
  · rintro ⟨label, hlabel, rfl⟩
    simpa [equation580RetainedPosition, equation580TailPosition] using hlabel
  · intro hindex
    refine ⟨(equation580TailLabelEquivFin s n).symm index, ?_, ?_⟩
    · simpa [equation580RetainedPosition, equation580TailPosition] using hindex
    · exact (equation580TailLabelEquivFin s n).apply_symm_apply index

/-- The generic canonical-tail neighbor set and the literal paper set `K`
have exactly the same cardinality. -/
theorem retainedTailNeighborSet_card_eq_equation580PaperNeighborSet_card
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    (retainedTailNeighborSet
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun index : Fin n ↦ Boltzmann.position (zTail index)) epsilon).card =
      (equation580PaperNeighborSet H1 z zTail epsilon).card := by
  rw [← equation580PaperNeighborSet_map_eq_retainedTailNeighborSet]
  exact Finset.card_map _

/-- Exact specialization of the support-aware packing theorem to
`H1 subset [s]` and the literal tail interval `[s+1:s+n]`. -/
theorem three_mul_initialLinkUpsilon_mul_H1_card_le_equation580PaperNeighborSet_card_of_support
    {d s n : ℕ} (hd : 0 < d) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (zTail : Boltzmann.Configuration d n)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hnonoverlap :
      retainedPairwiseNonoverlapIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel)) epsilon ≠ 0)
    (hcoverage :
      retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon ≠ 0) :
    3 * Boltzmann.Molecule.initialLinkUpsilon d * H1.1.card ≤
      (equation580PaperNeighborSet H1 z zTail epsilon).card := by
  have hgeneric :=
    three_mul_initialLinkUpsilon_mul_retained_card_le_neighborSet_card_of_support
      hd
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel)))
        hepsilon hnonoverlap hcoverage
  simpa [equation580PaperNeighborSet, retainedTailNeighborSet,
    equation580RetainedPosition, equation580TailPosition] using hgeneric

end

end Boltzmann.Estimates
