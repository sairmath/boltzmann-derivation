module

public import Boltzmann.HardSphere.ExactDefinition57AtRootClasses

/-!
# Full particle count for an exact regular source with arbitrary roots

Source: complete components and clusters in Definitions 3.10--3.13,
printed pages 28--30; Definition 5.7(3), printed page 41; and the source
particle-count bound in the proof of Proposition 5.16, printed pages 49--51,
of the locked v3 paper.

Each complete component chooses an actual root, injectively by its owner.
Explicit complete cluster and particle-line fibers give the full count,
including atom-free lines. Keeping the strict component bound as Lambda - 1
proves the sharper bound |H| * (Lambda - 1) * Lambda, including Lambda = 0
and Lambda = 1 without adding positivity assumptions. This supplies no
enumeration or quotient identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem definition57ExactRegularCard_le_card_mul_of_fiber_le
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (bound : ℕ)
    (fiber_le : ∀ b : β, Fintype.card {a : α // f a = b} ≤ bound) :
    Fintype.card α ≤ Fintype.card β * bound := by
  classical
  calc
    Fintype.card α =
        Fintype.card (Σ b : β, {a : α // f a = b}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = ∑ b : β, Fintype.card {a : α // f a = b} := Fintype.card_sigma
    _ ≤ ∑ _b : β, bound := Finset.sum_le_sum fun b _hb ↦ fiber_le b
    _ = Fintype.card β * bound := by simp

/-- The exact regular source bounds all particle lines, including empty
carriers and atom-free lines.  Keeping the strict component bound as
`Lambda - 1` makes the degenerate `Lambda = 1` case explicit. -/
theorem definition57ExactFAtRoot_particleLineNumber_le
    {parameters : Definition57Parameters} {ell : ℕ} {H : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell H) :
    M.1.data.incidence.particleLineNumber ≤
      H.card * (parameters.Lambda - 1) * parameters.Lambda := by
  classical
  letI : Fintype (Definition57ExactComponent M.1) := Fintype.ofFinite _
  let componentRoot : Definition57ExactComponent M.1 →
      RootLine M.1.data.layers := fun component ↦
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
  have component_card_le :
      Fintype.card (Definition57ExactComponent M.1) ≤ H.card := by
    calc
      Fintype.card (Definition57ExactComponent M.1) ≤
          Fintype.card (RootLine M.1.data.layers) :=
        Fintype.card_le_of_injective componentRoot componentRoot_injective
      _ = M.1.data.layers.rootLineNumber := fintypeCard_rootLine M.1.data.layers
      _ = (M.1.labels.rootLabelSet M.1.data.layers).card := by
        rw [LineLabeling.card_rootLabelSet]
      _ = H.card := congrArg Finset.card M.2.1.2.2.1
  have cluster_fiber_card_le (component : Definition57ExactComponent M.1) :
      Fintype.card {cluster : Definition57ExactCluster M.1 //
        definition57ExactComponentOfCluster M.1 cluster = component} ≤
          parameters.Lambda - 1 := by
    have card_eq : Fintype.card {cluster : Definition57ExactCluster M.1 //
        definition57ExactComponentOfCluster M.1 cluster = component} =
        definition57ExactComponentClusterNumber M.1 component := by
      rw [Fintype.card_subtype]
      rfl
    rw [card_eq]
    have hstrict := M.2.2 component
    omega
  have cluster_card_le :
      Fintype.card (Definition57ExactCluster M.1) ≤
        Fintype.card (Definition57ExactComponent M.1) * (parameters.Lambda - 1) :=
    definition57ExactRegularCard_le_card_mul_of_fiber_le
      (definition57ExactComponentOfCluster M.1) (parameters.Lambda - 1)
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
    definition57ExactRegularCard_le_card_mul_of_fiber_le
      (definition57ExactClusterOfLine M.1) parameters.Lambda line_fiber_card_le
  calc
    M.1.data.incidence.particleLineNumber =
        Fintype.card M.1.data.incidence.Line :=
      (fintypeCard_line M.1.data.incidence).symm
    _ ≤ Fintype.card (Definition57ExactCluster M.1) * parameters.Lambda :=
      line_card_le
    _ ≤ (Fintype.card (Definition57ExactComponent M.1) *
          (parameters.Lambda - 1)) * parameters.Lambda :=
      Nat.mul_le_mul_right parameters.Lambda cluster_card_le
    _ ≤ (H.card * (parameters.Lambda - 1)) * parameters.Lambda :=
      Nat.mul_le_mul_right parameters.Lambda
        (Nat.mul_le_mul_right (parameters.Lambda - 1) component_card_le)

end

end Boltzmann.HardSphere
