module

public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Exact finite-coordinate equivalence of admissible closed histories

The existing unconstrained `finiteLabelHistoryEquiv` restricts to the ACTUAL
admissible-history subtypes: an existential full admissible extension is
reindexed using genuine trajectory-conjugacy transport.  Neither a target
extension nor target admissibility is assumed.  The data map reads only the
same closed prefix, preserves epsilon and terminal exactly, and has the literal
inverse-coordinate formula and inverse coherence.

The restriction bridge concerns actual conjugate full trajectories.  It does
not show that prescribed topological reduction or its outgoing germs depend
only on a closed history, and makes no selected-oracle or uniqueness claim.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem historyIsAdmissible_reindex
    {d n n' : ℕ} (e : Fin n ≃ Fin n') {epsilon : ℝ} {t : ℝ≥0}
    {history : TrajectoryHistory d n t}
    (hhistory : HistoryIsAdmissible epsilon t history) :
    HistoryIsAdmissible epsilon t (finiteLabelHistoryEquiv e t history) := by
  obtain ⟨gamma, hgamma, hrestrict⟩ := hhistory
  have hconj : TrajectoryConjugate gamma (finiteLabelTrajectoryEquiv e gamma) e := by
    intro s i
    change gamma s i = gamma s (e.symm (e i))
    rw [e.symm_apply_apply]
  refine ⟨finiteLabelTrajectoryEquiv e gamma,
    hconj.admissibleTrajectory_map hgamma, ?_⟩
  rw [← hrestrict]
  rfl

/-- The actual admissible-history spaces correspond under a finite-coordinate
equivalence, at exactly the same epsilon and closed-prefix terminal. -/
def admissibleHistoryEquiv {d n n' : ℕ} (e : Fin n ≃ Fin n')
    (epsilon : ℝ) (t : ℝ≥0) :
    AdmissibleHistory d n epsilon t ≃ AdmissibleHistory d n' epsilon t :=
  Equiv.subtypeEquiv (finiteLabelHistoryEquiv e t) (fun history => by
    constructor
    · exact historyIsAdmissible_reindex e
    · intro htarget
      have hsource := historyIsAdmissible_reindex e.symm htarget
      have hinverse : finiteLabelHistoryEquiv e.symm t
          (finiteLabelHistoryEquiv e t history) = history := by
        funext s i
        change history s (e.symm (e i)) = history s i
        rw [e.symm_apply_apply]
      exact hinverse ▸ hsource)

/-- The map reads the same time of the supplied history at the inverse label. -/
theorem admissibleHistoryEquiv_apply {d n n' : ℕ} (e : Fin n ≃ Fin n')
    (epsilon : ℝ) (t : ℝ≥0) (history : AdmissibleHistory d n epsilon t)
    (s : HistoryTime t) (j : Fin n') :
    (admissibleHistoryEquiv e epsilon t history).1 s j = history.1 s (e.symm j) := rfl

/-- Reversing the equivalence is exactly reindexing by the inverse labels. -/
theorem admissibleHistoryEquiv_symm {d n n' : ℕ} (e : Fin n ≃ Fin n')
    (epsilon : ℝ) (t : ℝ≥0) :
    (admissibleHistoryEquiv (d := d) e epsilon t).symm =
      admissibleHistoryEquiv e.symm epsilon t := by
  apply Equiv.ext
  intro history
  apply Subtype.ext
  rfl

/-- Restricting a genuinely conjugate full trajectory commutes with the actual
history equivalence.  Target full admissibility is derived from the source. -/
theorem admissibleHistoryEquiv_restrict_of_conjugate
    {d n n' : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} (h : TrajectoryConjugate gamma gamma' e)
    (hgamma : AdmissibleTrajectory epsilon gamma) (t : ℝ≥0) :
    admissibleHistoryEquiv e epsilon t (admissibleHistoryOfTrajectory gamma hgamma t) =
      admissibleHistoryOfTrajectory gamma' (h.admissibleTrajectory_map hgamma) t := by
  apply Subtype.ext
  funext s j
  change gamma s.1 (e.symm j) = gamma' s.1 j
  simpa only [e.apply_symm_apply] using h s.1 (e.symm j)

end

end Boltzmann.HardSphere
