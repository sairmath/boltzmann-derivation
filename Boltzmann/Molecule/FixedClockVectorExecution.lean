module

public import Boltzmann.Molecule.FixedClockVectorAtomKernel
public import Boltzmann.Molecule.Definition73DescendantKernelRecursion
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Literal finite vector-Dirac composition as one deterministic execution


At fixed original signed clocks and real diameter, every local vector
factor is the existing normalized vector-Dirac kernel on shared edges.
The actual forward list, including its empty case, is exactly the Dirac
at the literal fold of those updates. This proves the whole finite
normalization and arbitrary-source image formula, not merely its support.

Only vector factors are included: no radial contact, flux, time-domain
indicator, epsilon prefactor or fixed-top disintegration is inserted.
The C normal still depends on the current incoming phases and time; it
is neither fixed in advance nor asserted unit. No global Delta or
physical Q identification follows from this finite vector construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedClockVectorExecution

open Classical MeasureTheory ProbabilityTheory FixedClockVectorAtomKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Execute the literal original atom list in its displayed forward order,
updating shared phases and the original signed clock at each atom. -/
def vectorForwardState
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atoms : List M.Atom)
    (initial : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  atoms.foldl (fun state atom =>
    fixedClockVectorUpdate presentations epsilon times atom state) initial

/-- The whole finite vector execution is measurable in the original state. -/
theorem measurable_vectorForwardState
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atoms : List M.Atom) :
    Measurable (vectorForwardState (d := d) presentations epsilon times atoms) := by
  induction atoms using List.reverseRecOn with
  | nil => exact measurable_id
  | append_singleton atoms atom ih =>
      change Measurable (fun initial : Definition73AllEdgeRealAssociatedVariables d M =>
        vectorForwardState presentations epsilon times (atoms ++ [atom]) initial)
      simp only [vectorForwardState, List.foldl_append, List.foldl]
      exact (measurable_fixedClockVectorUpdate presentations epsilon times atom).comp ih

/-- The finite product of actual vector-Dirac update kernels has exactly
the deterministic full-execution law; there is no hidden Jacobian or mass. -/
theorem forwardVectorKernel_eq_deterministic
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atoms : List M.Atom) :
    definition73ForwardKernelComposition
        (atoms.map (fixedClockVectorAtomKernel (d := d) presentations epsilon times)) =
      Kernel.deterministic (vectorForwardState presentations epsilon times atoms)
        (measurable_vectorForwardState presentations epsilon times atoms) := by
  induction atoms using List.reverseRecOn with
  | nil => rfl
  | append_singleton atoms atom ih =>
      rw [List.map_append, List.map_singleton,
        definition73ForwardKernelComposition_append_singleton, ih,
        fixedClockVectorAtomKernel_eq_deterministic,
        Kernel.deterministic_comp_deterministic]
      congr 1
      funext initial
      simp only [vectorForwardState, List.foldl_append, List.foldl, Function.comp_apply]

/-- Integrating the exact finite vector product evaluates the SAME complete
observable at its literal execution, including arbitrary nonnegative tests. -/
theorem lintegral_forwardVectorKernel
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atoms : List M.Atom)
    (initial : Definition73AllEdgeRealAssociatedVariables d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) :
    (∫⁻ final, Q final ∂definition73ForwardKernelComposition
      (atoms.map (fixedClockVectorAtomKernel presentations epsilon times)) initial) =
      Q (vectorForwardState presentations epsilon times atoms initial) := by
  rw [forwardVectorKernel_eq_deterministic]
  exact Kernel.lintegral_deterministic _

/-- Composing any original-state source with the actual finite vector
kernel is exactly its image under the literal execution map. -/
theorem forwardVectorKernel_comp_measure
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atoms : List M.Atom)
    (source : Measure (Definition73AllEdgeRealAssociatedVariables d M)) :
    definition73ForwardKernelComposition
        (atoms.map (fixedClockVectorAtomKernel presentations epsilon times)) ∘ₘ source =
      source.map (vectorForwardState presentations epsilon times atoms) := by
  rw [forwardVectorKernel_eq_deterministic]
  exact Measure.deterministic_comp_eq_map
    (measurable_vectorForwardState presentations epsilon times atoms)

end

end Boltzmann.Molecule.FixedClockVectorExecution
