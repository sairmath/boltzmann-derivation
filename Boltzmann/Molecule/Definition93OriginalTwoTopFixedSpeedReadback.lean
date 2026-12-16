module

public import Boltzmann.Molecule.Definition93OriginalTwoTopFixedPairVolume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Original two-top fixed endpoint speeds

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the fixed endpoint support needed for uniform
coefficients in the original two-fixed-TOP source estimates.

The original fixed labels remain exactly F.top0 and G.top1. A nonzero
actual retained-top real integral supplies one original Q-nonzero state
which also satisfies the actual kernel's simultaneous fixed-top readback.
The two original endpoint speed bounds on that SAME state therefore bound
the supplied fixed phases. Only these two support bounds are required;
the caller may obtain them from the paper's original all-edge support.

No measurability, L1, pointwise norm bound, finite source mass, ambient-AE
restriction or additional readback premise is used. No bond, two-atom
exhaustiveness, atom kind, dimension or radius positivity is needed for
this necessary support implication. The original labels and fixed flags
are not changed. This is not an analytic gain, a global physical source
identification or a closure of Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopFixedSpeedReadback

open MeasureTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume

/-- One original Q-support state with the ACTUAL retained-top readback
bounds both literal supplied endpoints whenever the signed integral is
nonzero. No integrability or separate equality cutoff is assumed. -/
theorem fixed_top_endpoint_speeds_of_integral_ne_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (R : ℝ)
    (support : ∀ state, Q state ≠ 0 →
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ R ∧
        ‖(state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ≤ R)
    (nonzero : (∫ state, Q state ∂retainedFixedTopKernel schedule
      wellFormed.linePathWellFormed presentations epsilon fixed) ≠ 0) :
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    ‖(fixed fixedF).2‖ ≤ R ∧ ‖(fixed fixedG).2‖ ≤ R := by
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  have often := frequently_ae_ne_zero_of_integral_ne_zero nonzero
  have readback := retainedFixedTopKernel_ae_readback
    schedule wellFormed.linePathWellFormed presentations epsilon fixed
  obtain ⟨state, qNonzero, fixedReadback⟩ := (often.and_eventually readback).exists
  have firstRead := congrFun fixedReadback fixedF
  change state.1 ((presentations F).topEdgeAtSlot 0) = fixed fixedF at firstRead
  have lastRead := congrFun fixedReadback fixedG
  change state.1 ((presentations G).topEdgeAtSlot 1) = fixed fixedG at lastRead
  have speeds := support state qNonzero
  change ‖(fixed fixedF).2‖ ≤ R ∧ ‖(fixed fixedG).2‖ ≤ R
  simpa only [firstRead, lastRead] using speeds

end Boltzmann.Molecule.OriginalTwoTopFixedSpeedReadback
