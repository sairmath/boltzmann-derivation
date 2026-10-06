module

public import Boltzmann.Molecule.Definition812CutStarCarrier

/-!
# Exact ordinary-cut integration carriers and variable volumes

Locked source: arXiv:2408.07818v3, Definition 8.3(1), Definition 8.12(2),
and the carrier/prefactor step of Proposition 8.14, printed pages 68--73.
The existing actual cut, relining and standalone component naming are used.
Its paper interpretation here is the C-only case, not the general O-segment
surgery of Definition 8.3(2). Algebraic carrier lemmas may require less than
C-only input; they do not identify that construction with the general cut.

Original integrated edges, inherited fixed parameters, empty edges, signed
real atom clocks and integer epsilon exponents are retained. A crossing
bond has exactly one integrated free copy; its fixed copy reads the same
phase and is NOT independently integrated. Ordinary Lebesgue coordinate
volume is not the singular contact distribution. No full operator Fubini,
whole-time-domain factorization, physical acceptance or Proposition 8.14
closure is asserted. See docs/CUT_INTEGRATION_CARRIERS_C540.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MeasureTheory

noncomputable section

variable (M : RawIncidence) (A : Finset M.Atom) (hpath : M.LinePathWellFormed)

/-- Original integrated phases reindexed by the actual cut's E-star map.
Fixed copies are NOT additional integrated coordinates. -/
def toyCutStarPhaseMeasurableEquiv (d : ℕ) :
    Definition73StarPhaseConfiguration d M ≃ᵐ
      Definition73StarPhaseConfiguration d (M.toyCutIncidence A) :=
  MeasurableEquiv.piCongrLeft (fun _ : Definition73StarEdge (M.toyCutIncidence A) =>
    Boltzmann.PhasePoint d) (M.toyCutStarEdgeEquiv A hpath).symm

/-- The constructed phase chart evaluates the same original integrated edge. -/
theorem toyCutStarPhaseMeasurableEquiv_apply (d : ℕ)
    (phase : Definition73StarPhaseConfiguration d M)
    (edge : Definition73StarEdge (M.toyCutIncidence A)) :
    M.toyCutStarPhaseMeasurableEquiv A hpath d phase edge =
      phase (M.toyCutStarEdgeEquiv A hpath edge) := by
  have evaluate := MeasurableEquiv.piCongrLeft_apply_apply
    (M.toyCutStarEdgeEquiv A hpath).symm
    (β := fun _ => Boltzmann.PhasePoint d) phase (M.toyCutStarEdgeEquiv A hpath edge)
  simpa only [toyCutStarPhaseMeasurableEquiv, Equiv.symm_apply_apply] using evaluate

/-- This is exact ordinary product phase volume, including inherited fixed
ends and empty carriers. It is NOT a singular contact-measure assertion. -/
theorem measurePreserving_toyCutStarPhaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (M.toyCutStarPhaseMeasurableEquiv A hpath d) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : Definition73StarEdge (M.toyCutIncidence A) => Boltzmann.PhasePoint d)
    (M.toyCutStarEdgeEquiv A hpath).symm

/-- The fixed cut block reads the SAME original glued phase. In particular
a newly fixed crossing end depends on its retained free integration variable. -/
def toyCutFixedPhaseReader (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d M)
    (phase : Definition73StarPhaseConfiguration d M) :
    Definition73FixedPhaseConfiguration d (M.toyCutIncidence A) :=
  fun edge => definition73GlueFixedPhase d M fixed phase
    (M.toyCutEdgeEquiv A edge.val).val.1

/-- New fixed-parameter readings are jointly measurable in the original
integrated block,with the original fixed block held fixed. -/
theorem measurable_toyCutFixedPhaseReader (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    Measurable (M.toyCutFixedPhaseReader A d fixed) := by
  apply measurable_pi_lambda
  intro edge
  exact (measurable_pi_apply _).comp (measurable_definition73GlueFixedPhase d M fixed)

/-- Exact Definition-8.12 edge copying: gluing the dependent fixed block
to the reindexed integrated block reads every SAME original phase. -/
theorem toyCut_glueFixedPhase (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d M)
    (phase : Definition73StarPhaseConfiguration d M) :
    definition73GlueFixedPhase d (M.toyCutIncidence A)
        (M.toyCutFixedPhaseReader A d fixed phase)
        (M.toyCutStarPhaseMeasurableEquiv A hpath d phase) =
      fun edge => definition73GlueFixedPhase d M fixed phase
        (M.toyCutEdgeEquiv A edge).val.1 := by
  funext edge
  by_cases star : edge ∈ (M.toyCutIncidence A).starEdges
  · let integrated : Definition73StarEdge (M.toyCutIncidence A) := ⟨edge, star⟩
    rw [definition73GlueFixedPhase_apply_star d (M.toyCutIncidence A) _ _ integrated,
      M.toyCutStarPhaseMeasurableEquiv_apply A hpath]
    exact (definition73GlueFixedPhase_apply_star d M fixed phase
      (M.toyCutStarEdgeEquiv A hpath integrated)).symm
  · let parameter : Definition73FixedEdge (M.toyCutIncidence A) :=
      ⟨edge, ((M.toyCutIncidence A).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
    exact definition73GlueFixedPhase_apply_fixed d (M.toyCutIncidence A) _ _ parameter

/-- The actual cut reader on a glued original state is exactly the derived
cut gluing, and retains every signed original atom clock without change. -/
theorem toyCutAssociatedVariables_glueFixedPhase (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d M)
    (phase : Definition73StarPhaseConfiguration d M) (times : M.Atom → ℝ) :
    M.toyCutAssociatedVariables A d (definition73GlueFixedPhase d M fixed phase, times) =
      (definition73GlueFixedPhase d (M.toyCutIncidence A)
        (M.toyCutFixedPhaseReader A d fixed phase)
        (M.toyCutStarPhaseMeasurableEquiv A hpath d phase), times) := by
  rw [M.toyCut_glueFixedPhase A hpath]
  rfl

include hpath

/-- The whole cut has exactly the original E-star count,proved through the
actual carrier equivalence,not used to invent that equivalence. -/
theorem toyCut_starEdges_card : (M.toyCutIncidence A).starEdges.card = M.starEdges.card := by
  simpa only [fintypeCard_definition73StarEdge] using
    Fintype.card_congr (M.toyCutStarEdgeEquiv A hpath)

/-- All atoms are retained by the whole cut;the literal integer exponent
therefore stays unchanged,also for a source with fixed ends. -/
theorem toyCut_associatedEpsilonExponent (d : ℕ) :
    definition73AssociatedEpsilonExponent d (M.toyCutIncidence A) =
      definition73AssociatedEpsilonExponent d M := by
  unfold definition73AssociatedEpsilonExponent
  rw [M.toyCut_starEdges_card A hpath]
  rfl

/-- Original real epsilon normalization is unchanged for every real epsilon.
This equality requires no positivity or arbitrary cancellation of zero. -/
theorem toyCut_associatedEpsilonFactor (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d (M.toyCutIncidence A) epsilon =
      definition73AssociatedEpsilonFactor d M epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [M.toyCut_associatedEpsilonExponent A hpath]

end
end Boltzmann.Molecule.RawIncidence
