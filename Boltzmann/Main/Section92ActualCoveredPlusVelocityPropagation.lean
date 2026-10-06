module

public import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusVelocityTail
public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Molecule.ActualDescendantEnergyTelescoping
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Source-side velocity propagation for the actual covered PLUS payload

Locked arXiv:2408.07818v3, the repeated use of local energy conservation
in Proposition 9.8 (printed90--94). Collisions conserve kinetic energy:
at a C-atom the strict radial contact makes the contact normal unit and
equation (1.14) preserves the energy sum; at an O-atom the serial output
copies both incoming phases. Hence every original edge energy is bounded
by the total original bottom-end energy, and a velocity above the
literal cap on ANY edge forces an original bottom-end velocity above the
explicit ratio `1 / sqrt(lineCount)`. The original bottom-end count
equals the line count of the actual source, which is controlled by the
layer cap and fixed before epsilon.

This is the source-side readback consumed as the explicit `propagation`
hypothesis of HUB's published
`actual_covered_plus_velocity_tail_le_weighted`
(`Section92ActualCoveredOriginalPlusVelocityTail.lean`). The support is
read from the same covered PLUS payload (its nonzero points satisfy the
original regular contact condition at every original atom); no new
premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredPlusVelocityPropagation

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open ActualDescendantEnergyTelescoping
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- The explicit propagation ratio: one over the square root of the
original line count, which equals the original bottom-end count of the
actual source. It depends only on the molecule's line count, which is
controlled by the layer cap and fixed before epsilon. -/
def coveredPlusVelocityPropagationRatio (source : InitialGainMolecule) : ℝ :=
  1 / Real.sqrt (source.molecule.data.incidence.lineCount : ℝ)

/-- The ratio is positive once the source has an original line. -/
theorem coveredPlusVelocityPropagationRatio_pos
    (source : InitialGainMolecule)
    (positive : 1 ≤ source.molecule.data.incidence.lineCount) :
    0 < coveredPlusVelocityPropagationRatio source := by
  unfold coveredPlusVelocityPropagationRatio
  positivity

/-- The payload's nonzero points satisfy the original regular contact
condition at every original atom, read from the same qualified support. -/
theorem coveredPlusPayload_ne_zero_regularContact
    (input : QualifiedSourceInput source family d p.epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (nonzero : Section92ActualCoveredOriginalPlusSource.coveredPlusPayload
      p hd two f0 finite input raw ≠ 0)
    (atom : source.molecule.data.incidence.Atom) :
    raw ∈ (input.presentations atom).definition73RegularContactStateSet p.epsilon := by
  have mem : raw ∈ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full).symm ⁻¹' input.support) := by
    by_contra absent
    exact nonzero (Set.indicator_of_notMem absent _)
  have condition := mem.2 atom
  rwa [(definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    input.full).apply_symm_apply raw] at condition

/-- Every original edge energy is bounded by the total original
bottom-end energy on the same state, from the simultaneous local energy
equalities and the descendant telescope. -/
theorem edge_velocity_energy_le_bottom_sum
    (input : QualifiedSourceInput source family d p.epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (contact : ∀ atom : source.molecule.data.incidence.Atom,
      raw ∈ (input.presentations atom).definition73RegularContactStateSet p.epsilon)
    (edge : source.molecule.data.incidence.Edge) :
    ‖(raw.1 edge).2‖ ^ 2 ≤
      ∑ bottom ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 bottom).2‖ ^ 2 := by
  let M := source.molecule.data.incidence
  let velocity : M.Edge → Velocity d := fun e => (raw.1 e).2
  have localEnergy : ∀ atom : M.Atom,
      ‖velocity ((input.presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((input.presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
      ‖velocity ((input.presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((input.presentations atom).topEdgeAtSlot 1)‖ ^ 2 := by
    intro atom
    exact ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (input.presentations atom) p.epsilon raw (contact atom)
  obtain ⟨entry, rfl⟩ :=
    (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
      source.molecule.wellFormed.linePathWellFormed input.presentations).surjective edge
  cases entry with
  | inl bottom =>
      simp only [RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inl]
      exact Finset.single_le_sum (s := M.bottomEndEdges)
        (f := fun e => ‖velocity e‖ ^ 2) (fun _ _ => sq_nonneg _) bottom.2
  | inr atomSlot =>
      obtain ⟨atom, slot⟩ := atomSlot
      simp only [RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inr]
      have slotLe : ‖velocity ((input.presentations atom).topEdgeAtSlot slot)‖ ^ 2 ≤
          ‖velocity ((input.presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖velocity ((input.presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 := by
        have split : ∀ slot : Fin 2,
            ‖velocity ((input.presentations atom).topEdgeAtSlot slot)‖ ^ 2 ≤
              ‖velocity ((input.presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((input.presentations atom).topEdgeAtSlot 1)‖ ^ 2 := by
          rw [Fin.forall_fin_two]
          exact ⟨le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)⟩
        exact (split slot).trans_eq (localEnergy atom).symm
      have pair := (incoming_energy_and_relative_speed_le_bottom_boundary M
        source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.parentAcyclic
        input.presentations velocity localEnergy atom).1
      exact slotLe.trans (pair.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)))

/-- The source-side velocity propagation premise for HUB's high-velocity
tail, with the explicit ratio. On the same payload support, a velocity
above the literal cap on any original edge forces an original bottom-end
velocity above the ratio times the cap. -/
theorem covered_plus_velocity_propagation
    (input : QualifiedSourceInput source family d p.epsilon)
    (Cv : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (nonzero : Section92ActualCoveredOriginalPlusSource.coveredPlusPayload
      p hd two f0 finite input raw ≠ 0)
    (high : ∃ edge : source.molecule.data.incidence.Edge,
      |Real.log p.epsilon| ^ Cv < ‖(raw.1 edge).2‖) :
    ∃ bottom : source.molecule.data.incidence.BottomEnd,
      coveredPlusVelocityPropagationRatio source * |Real.log p.epsilon| ^ Cv <
        ‖(raw.1 bottom.val).2‖ := by
  obtain ⟨edge, large⟩ := high
  have contact : ∀ atom : source.molecule.data.incidence.Atom,
      raw ∈ (input.presentations atom).definition73RegularContactStateSet p.epsilon :=
    fun atom => coveredPlusPayload_ne_zero_regularContact p hd two f0 finite input raw nonzero atom
  have bound := edge_velocity_energy_le_bottom_sum p input raw contact edge
  let M := source.molecule.data.incidence
  set X := |Real.log p.epsilon| ^ Cv with hX
  have Xnonneg : 0 ≤ X := Real.rpow_nonneg (abs_nonneg _) _
  have cardEq : M.bottomEndEdges.card = M.lineCount := by
    simpa only [Identity.card] using
      RawIncidence.card_bottomEndEdges M source.molecule.wellFormed.lineEndWellFormed
  by_contra noBottom
  push Not at noBottom
  by_cases lineZero : M.lineCount = 0
  · have empty : M.bottomEndEdges = ∅ := by
      rw [← Finset.card_eq_zero, cardEq, lineZero]
    rw [empty, Finset.sum_empty] at bound
    have zero : ‖(raw.1 edge).2‖ = 0 := by nlinarith [sq_nonneg ‖(raw.1 edge).2‖]
    rw [zero] at large
    exact absurd (Xnonneg.trans_lt large) (lt_irrefl 0)
  · have linePos : 0 < M.lineCount := Nat.pos_of_ne_zero lineZero
    have sumBound : ∑ bottom ∈ M.bottomEndEdges, ‖(raw.1 bottom).2‖ ^ 2 ≤ X ^ 2 := by
      calc
        _ ≤ ∑ bottom ∈ M.bottomEndEdges,
            (coveredPlusVelocityPropagationRatio source * X) ^ 2 := by
          apply Finset.sum_le_sum
          intro bottom member
          exact pow_le_pow_left₀ (norm_nonneg _) (noBottom ⟨bottom, member⟩) 2
        _ = M.bottomEndEdges.card * (coveredPlusVelocityPropagationRatio source * X) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = X ^ 2 := by
          rw [cardEq, coveredPlusVelocityPropagationRatio, mul_pow, div_pow, one_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), one_div,
            mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr lineZero)]
    nlinarith [large, bound, sumBound, sq_nonneg ‖(raw.1 edge).2‖]

end

end Boltzmann.Estimates.Section92ActualCoveredPlusVelocityPropagation
