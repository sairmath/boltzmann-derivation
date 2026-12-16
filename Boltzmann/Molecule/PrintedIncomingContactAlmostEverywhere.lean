module

public import Boltzmann.Molecule.Definition73IncomingGrazingNullity
public import Boltzmann.Molecule.Definition715LocalContactIdentity

/-!
# The printed weak incoming contact is strictly incoming almost everywhere


Locked Proposition9.1(1), equation(9.3), printed75--77. The printed normal
is the literal epsilon-inverse relative position at contact, and the
printed incoming inequality is non-strict. The existing actual incoming
phase-volume grazing-null theorem removes precisely the equality case,
at ALL real times simultaneously. The existing strictly incoming radial
injectivity gives uniqueness. Zero relative velocity is included in the
null-set proof, not excluded by a new hypothesis.

This compares the two events on the SAME ordinary pair-phase volume.
It is not an ambient-AE restriction to a singular source, a physical
history assertion, a measure identity inferred from support, or a new
definition of the paper's Delta. Actual fixed-reader transports remain
separate. No test function, support, source law or external reference
assumption enters this geometric bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PrintedIncomingContactAlmostEverywhere

open Classical MeasureTheory
open scoped InnerProductSpace

noncomputable section

/-- Outside the actual ordinary grazing-null set, the unique weak contact
of printed (9.3) exists exactly when the original strict source has contact. -/
theorem ae_unique_printed_contact_iff_strict
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ phases : PhasePoint d × PhasePoint d ∂volume,
      (∃! time : ℝ,
        ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon ∧
          ⟪phases.1.2 - phases.2.2,
            epsilon⁻¹ • (phases.1.1 - phases.2.1 +
              time • (phases.1.2 - phases.2.2))⟫_ℝ ≤ 0) ↔
      ∃ time ∈ definition73IncomingTimes
          (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2),
        ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon := by
  have noGrazing := measure_eq_zero_iff_ae_notMem.mp
    (volume_definition73IncomingGrazingPhasePair hd he)
  filter_upwards [noGrazing] with phases outside
  have incoming (time : ℝ)
      (radius : ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon) :
      ⟪phases.1.2 - phases.2.2,
        epsilon⁻¹ • (phases.1.1 - phases.2.1 +
          time • (phases.1.2 - phases.2.2))⟫_ℝ ≤ 0 ↔
        time ∈ definition73IncomingTimes
          (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) := by
    have nonzero : ⟪phases.1.2 - phases.2.2,
        phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)⟫_ℝ ≠ 0 := by
      intro zero
      apply outside
      exact ⟨time, radius, by rw [real_inner_comm]; exact zero⟩
    rw [real_inner_smul_right]
    simp only [definition73IncomingTimes, Set.mem_ofPred_eq]
    constructor
    · intro weak
      have nonpos : ⟪phases.1.2 - phases.2.2,
          phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)⟫_ℝ ≤ 0 := by
        by_contra contrary
        exact (not_lt_of_ge weak) (mul_pos (inv_pos.mpr he) (lt_of_not_ge contrary))
      exact lt_of_le_of_ne nonpos nonzero
    · intro strict
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr he.le) strict.le
  constructor
  · rintro ⟨time, contact, _unique⟩
    exact ⟨time, (incoming time contact.1).mp contact.2, contact.1⟩
  · rintro ⟨time, strict, radius⟩
    refine ⟨time, ⟨radius, (incoming time radius).mpr strict⟩, ?_⟩
    intro other contact
    exact definition715_strictIncomingContact_time_unique phases
      ((incoming other contact.1).mp contact.2) contact.1 strict radius

end

end Boltzmann.Molecule.PrintedIncomingContactAlmostEverywhere
