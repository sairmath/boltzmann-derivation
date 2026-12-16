module

public import Boltzmann.HardSphere.Remark513Equation532UpperBoundedFiniteFibers

/-!
# Definition-5.7 particle-count bound for the equation-(5.32) upper sum

Every component of a Definition-5.7 error representative contains a root
particle line.  The component carrier therefore injects into the root-line
carrier.  Every component contains at most `Lambda` exact deleted clusters,
and every such cluster contains at most `Lambda` particle lines.  Combining
these three finite-fiber counts gives the paper bound

`|M|_p <= s * Lambda * Lambda`.

The proof uses the exact edge-based deleted-cluster and complete-component
carriers, so isolated empty ends and atom-free particle lines are included.
It requires no positivity hypothesis on `s` or `Lambda`; empty and impossible
branches are handled by the same injections and fiber bounds.

The final theorem lifts the representative bound through the literal
Definition-5.11 quotient.  A corollary feeds it to the existing bounded-fiber
criterion, leaving only finiteness of normalized fixed-particle-count classes
up to the proved bound.  No representative enumeration or bridge to the
signed Definition-4.8 series is assumed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-- A finite map whose fibers all have cardinality at most `bound` has source
cardinality at most the target cardinality times `bound`. -/
private theorem card_le_card_mul_of_fiber_le
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (bound : ℕ)
    (fiber_le : ∀ b : β, Fintype.card {a : α // f a = b} ≤ bound) :
    Fintype.card α ≤ Fintype.card β * bound := by
  classical
  calc
    Fintype.card α =
        Fintype.card (Σ b : β, {a : α // f a = b}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = ∑ b : β, Fintype.card {a : α // f a = b} :=
      Fintype.card_sigma
    _ ≤ ∑ _b : β, bound := by
      exact Finset.sum_le_sum fun b _hb ↦ fiber_le b
    _ = Fintype.card β * bound := by simp

/-- The representative-level form of the Definition-5.7 count bound.

This helper is private because the public paper index is the Definition-5.11
class, not a chosen labeled representative. -/
private theorem definition57ExactFError_particleLineNumber_le
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s) :
    M.1.data.incidence.particleLineNumber ≤
      s * parameters.Lambda * parameters.Lambda := by
  classical
  letI : Fintype (Definition57ExactComponent M.1) := Fintype.ofFinite _
  let componentRoot : Definition57ExactComponent M.1 →
      RootLine M.1.data.layers := fun component =>
    ⟨Classical.choose (M.2.1.2.2.2.1 component),
      (Classical.choose_spec (M.2.1.2.2.2.1 component)).1⟩
  have componentRoot_owner (component : Definition57ExactComponent M.1) :
      definition57ExactComponentOfLine M.1 (componentRoot component).1 =
        component :=
    (Classical.choose_spec (M.2.1.2.2.2.1 component)).2
  have componentRoot_injective : Function.Injective componentRoot := by
    intro first second equal
    rw [← componentRoot_owner first, ← componentRoot_owner second,
      congrArg Subtype.val equal]
  have component_card_le_root_card :
      Fintype.card (Definition57ExactComponent M.1) ≤
        Fintype.card (RootLine M.1.data.layers) :=
    Fintype.card_le_of_injective componentRoot componentRoot_injective
  have component_card_le_s :
      Fintype.card (Definition57ExactComponent M.1) ≤ s := by
    calc
      Fintype.card (Definition57ExactComponent M.1) ≤
          Fintype.card (RootLine M.1.data.layers) :=
        component_card_le_root_card
      _ = M.1.data.layers.rootLineNumber :=
        fintypeCard_rootLine M.1.data.layers
      _ = (M.1.labels.rootLabelSet M.1.data.layers).card := by
        rw [LineLabeling.card_rootLabelSet]
      _ = (Finset.Icc 1 s).card :=
        congrArg Finset.card M.2.1.2.2.1
      _ = s := by simp
  have cluster_fiber_card_le (component : Definition57ExactComponent M.1) :
      Fintype.card {cluster : Definition57ExactCluster M.1 //
        definition57ExactComponentOfCluster M.1 cluster = component} ≤
          parameters.Lambda := by
    have card_eq : Fintype.card {cluster : Definition57ExactCluster M.1 //
        definition57ExactComponentOfCluster M.1 cluster = component} =
        definition57ExactComponentClusterNumber M.1 component := by
      rw [Fintype.card_subtype]
      rfl
    rw [card_eq]
    exact M.2.2.1 component
  have cluster_card_le :
      Fintype.card (Definition57ExactCluster M.1) ≤
        Fintype.card (Definition57ExactComponent M.1) * parameters.Lambda :=
    card_le_card_mul_of_fiber_le
      (definition57ExactComponentOfCluster M.1) parameters.Lambda
      cluster_fiber_card_le
  have line_fiber_card_le (cluster : Definition57ExactCluster M.1) :
      Fintype.card {line : M.1.data.incidence.Line //
        definition57ExactClusterOfLine M.1 line = cluster} ≤
          parameters.Lambda := by
    have card_eq : Fintype.card {line : M.1.data.incidence.Line //
        definition57ExactClusterOfLine M.1 line = cluster} =
        definition57ExactClusterParticleNumber M.1 cluster := by
      rw [Fintype.card_subtype]
      rfl
    rw [card_eq]
    exact (M.2.1.2.2.2.2.1 cluster).1
  have line_card_le :
      Fintype.card M.1.data.incidence.Line ≤
        Fintype.card (Definition57ExactCluster M.1) * parameters.Lambda :=
    card_le_card_mul_of_fiber_le
      (definition57ExactClusterOfLine M.1) parameters.Lambda
      line_fiber_card_le
  calc
    M.1.data.incidence.particleLineNumber =
        Fintype.card M.1.data.incidence.Line :=
      (fintypeCard_line M.1.data.incidence).symm
    _ ≤ Fintype.card (Definition57ExactCluster M.1) * parameters.Lambda :=
      line_card_le
    _ ≤ (Fintype.card (Definition57ExactComponent M.1) *
          parameters.Lambda) * parameters.Lambda :=
      Nat.mul_le_mul_right parameters.Lambda cluster_card_le
    _ ≤ (s * parameters.Lambda) * parameters.Lambda :=
      Nat.mul_le_mul_right parameters.Lambda
        (Nat.mul_le_mul_right parameters.Lambda component_card_le_s)

/-- Every Definition-5.11 exact-error class has at most
`s * Lambda * Lambda` intrinsic particle lines.

This is the quotient-level form of the Definition-5.7 particle-count bound
used for the class sum in equations (5.32)--(5.37). -/
theorem definition537Definition511FErrorParticleCount_le
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s) :
    definition537Definition511FErrorParticleCount definition511Class ≤
      s * parameters.Lambda * parameters.Lambda := by
  refine Quotient.inductionOn definition511Class ?_
  intro representative
  exact definition57ExactFError_particleLineNumber_le representative

/-- Fixed-particle-count fiber finiteness up to the proved Definition-5.7
bound is the only remaining combinatorial premise needed to make the complete
Definition-5.11 exact-error quotient finite. -/
theorem definition511FError_finite_of_particleCount_fibers
    {parameters : Definition57Parameters} {ell s : ℕ}
    (fiberFinite : ∀ (p : ℕ),
      p ≤ s * parameters.Lambda * parameters.Lambda → Finite
        {definition511Class : Definition511FError parameters ell s //
          definition537Definition511FErrorParticleCount
            definition511Class = p}) :
    Finite (Definition511FError parameters ell s) :=
  definition511FError_finite_of_bounded_particleCount_fibers
    (s * parameters.Lambda * parameters.Lambda)
    definition537Definition511FErrorParticleCount_le fiberFinite

end

end Boltzmann.HardSphere
