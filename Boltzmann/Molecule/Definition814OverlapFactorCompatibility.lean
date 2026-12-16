module

public import Boltzmann.Molecule.Definition814DiracCopyChain

/-!
# Proposition 8.14: compatibility with the original O-vector factors

Locked source: arXiv:2408.07818v3, equation (7.4), printed page 64;
Definition 8.3(2b) and Remark 8.7, printed pages 68--70; equations
(8.5)--(8.6), printed page 73.

The already constructed one-phase translated residual Diracs are identified
with the two serial phase factors of the ORIGINAL O-vector kernel, on the
same ordered pair of phase coordinates. Reversing one residual's subtraction
order is justified by a genuine measurable reflection and by preservation of
the original position/velocity product volume. It gives the same unit Dirac
measure, not merely the same support.

This is a local vector-factor identity. It does not identify the full radial
contact distribution or incoming flux with these vector factors, construct
general-cut output edges, or assert the actual Definition 8.12(3) variable
assignment. Real event time, real diameter, and dimension are arbitrary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Reversing the subtraction order is an actual phase-space involution. -/
theorem involutive_definition814ReversedSerialResidual
    (parent : PhasePoint d) :
    Function.Involutive (fun child : PhasePoint d => parent - child) := by
  intro child
  exact sub_sub_self parent child

/-- The reversed literal residual preserves the original phase volume,
proved componentwise on position and velocity, without a scalar Jacobian
substitution or a new invariant-volume instance on the phase product. -/
theorem measurePreserving_definition814ReversedSerialResidual
    (parent : PhasePoint d) :
    MeasurePreserving (fun child : PhasePoint d => parent - child)
      volume volume := by
  have normalization : MeasurePreserving
      (Prod.map (fun x : Position d => parent.1 - x)
        (fun v : Velocity d => parent.2 - v))
      (volume : Measure (PhasePoint d)) volume :=
    (Measure.measurePreserving_sub_left (volume : Measure (Position d)) parent.1).prod
      (Measure.measurePreserving_sub_left (volume : Measure (Velocity d)) parent.2)
  convert normalization using 1
  funext child
  rfl

/-- The independently specified reversed residual Dirac on the SAME child
phase coordinate, before evaluation or comparison with the forward factor. -/
def definition814ReversedSerialResidualDirac (parent : PhasePoint d) :
    Measure (PhasePoint d) :=
  (Measure.dirac (0 : PhasePoint d)).comap
    (fun child : PhasePoint d => parent - child)

/-- Exact unit-mass normalization by the genuine measurable reflection. -/
theorem definition814ReversedSerialResidualDirac_eq_dirac
    (parent : PhasePoint d) :
    definition814ReversedSerialResidualDirac parent = Measure.dirac parent := by
  let reflection : PhasePoint d ≃ᵐ PhasePoint d :=
    MeasurableEquiv.subLeft parent
  change (Measure.dirac (0 : PhasePoint d)).comap reflection =
    Measure.dirac parent
  rw [← reflection.map_symm, Measure.map_dirac' reflection.symm.measurable]
  congr 1
  change -(0 : PhasePoint d) + parent = parent
  simp only [neg_zero, zero_add]

/-- Either subtraction orientation gives the same measure on the original
child phase carrier, including dimension zero. -/
theorem definition814ReversedSerialResidualDirac_eq_serialResidualDirac
    (parent : PhasePoint d) :
    definition814ReversedSerialResidualDirac parent =
      definition814SerialResidualDirac parent := by
  rw [definition814ReversedSerialResidualDirac_eq_dirac,
    definition814SerialResidualDirac_eq_dirac]

/-- Evaluation of the reversed literal factor on every nonnegative test. -/
theorem lintegral_definition814ReversedSerialResidualDirac
    (parent : PhasePoint d) (Q : PhasePoint d → ℝ≥0∞) :
    ∫⁻ child, Q child ∂definition814ReversedSerialResidualDirac parent =
      Q parent := by
  rw [definition814ReversedSerialResidualDirac_eq_dirac]
  exact lintegral_dirac parent Q

/-- The original O-vector kernel is EXACTLY the product of the two literal
one-phase residual Diracs. The original ordered incoming/outgoing pair
carrier is unchanged, and no additional phase-density factor appears. -/
theorem definition73VectorDiracKernel_overlap_eq_serialResidual_product
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73VectorDiracKernel .O epsilon p =
      (definition814SerialResidualDirac p.2.1).prod
        (definition814SerialResidualDirac p.2.2) := by
  rw [definition814SerialResidualDirac_eq_dirac,
    definition814SerialResidualDirac_eq_dirac, Measure.dirac_prod_dirac]
  rfl

/-- One may reverse the first serial factor without changing the original
ordered O-vector measure. This is only a local orientation identity. -/
theorem definition73VectorDiracKernel_overlap_eq_reversed_left_product
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73VectorDiracKernel .O epsilon p =
      (definition814ReversedSerialResidualDirac p.2.1).prod
        (definition814SerialResidualDirac p.2.2) := by
  rw [definition814ReversedSerialResidualDirac_eq_serialResidualDirac]
  exact definition73VectorDiracKernel_overlap_eq_serialResidual_product epsilon p

/-- One may reverse the second serial factor independently, retaining the
same ordered pair and the same original O-vector kernel. -/
theorem definition73VectorDiracKernel_overlap_eq_reversed_right_product
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73VectorDiracKernel .O epsilon p =
      (definition814SerialResidualDirac p.2.1).prod
        (definition814ReversedSerialResidualDirac p.2.2) := by
  rw [definition814ReversedSerialResidualDirac_eq_serialResidualDirac]
  exact definition73VectorDiracKernel_overlap_eq_serialResidual_product epsilon p

/-- The two literal residual factors give the exact iterated integral of
the original O-vector kernel, for every nonnegative test, with no integrable
or regular-contact premise. This does not integrate the radial/time factor. -/
theorem lintegral_definition73VectorDiracKernel_overlap_serialResidual
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d))
    (Q : PhasePoint d × PhasePoint d → ℝ≥0∞) :
    ∫⁻ outgoing, Q outgoing ∂definition73VectorDiracKernel .O epsilon p =
      ∫⁻ first, ∫⁻ second, Q (first, second)
        ∂definition814SerialResidualDirac p.2.2
        ∂definition814SerialResidualDirac p.2.1 := by
  rw [lintegral_definition73VectorDiracKernel]
  simp_rw [lintegral_definition814SerialResidualDirac]
  rfl

end

end Boltzmann.Molecule
