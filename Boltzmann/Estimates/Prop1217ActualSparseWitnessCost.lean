module

public import Boltzmann.Estimates.Prop1217ActualGoodWitness
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

/-!
# Polynomial witness cost and bounded-slot actual witness codes

A fully specified original goodness witness has only finitely many clause,
atom and port choices, with an explicit polynomial cardinality. Encode at
most k selected actual good steps by k optional step/witness slots. The
entire code family has polynomial^k size. Unlike selecting witnesses for
every atom, this permits a logarithmic cost proportional to rho once k is
chosen proportional to rho. Selection and validity are proved separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private def witnessEquiv (M : RawIncidence) : q1217GoodWitness M ≃
    (Fin 5 × Fin 6) × (M.Atom × M.Atom × M.Atom) × (M.Port × M.Port × M.Port) where
  toFun w := ((w.kind, w.branch), (w.first, w.second, w.third), (w.fixed, w.left, w.right))
  invFun code := ⟨code.1.1, code.1.2, code.2.1.1, code.2.1.2.1, code.2.1.2.2,
    code.2.2.1, code.2.2.2.1, code.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact polynomial size of the original finite clause-witness carrier. -/
theorem q1217_good_witness_card (M : RawIncidence) :
    Fintype.card (q1217GoodWitness M) = 30 * M.atomCount ^ 3 * M.portCount ^ 3 := by
  rw [Fintype.card_congr (witnessEquiv M)]
  simp only [Fintype.card_prod, Fintype.card_fin, Identity.card]
  ring

/-- At most k actual steps with one literal fixed witness per occupied
slot. Distinctness and validity are properties of these concrete codes. -/
abbrev q1217ActualSparseWitnessCode {M : RawIncidence} (T : M.proposition1217Tally) (k : ℕ) :=
  Fin k → Option (T.steps.toFinset × q1217GoodWitness M)

/-- Exact count of all bounded-slot original step/witness codes. -/
theorem q1217_actual_sparse_witness_code_card {M : RawIncidence}
    (T : M.proposition1217Tally) (k : ℕ) :
    Fintype.card (q1217ActualSparseWitnessCode T k) =
      (T.steps.length * (30 * M.atomCount ^ 3 * M.portCount ^ 3) + 1) ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, List.toFinset_card_of_nodup T.toproposition1217Run.steps_nodup,
    q1217_good_witness_card]

/-- The actual run laws replace the step length by the number of starting
atoms in the quantitative bounded-slot family cost. -/
theorem q1217_actual_sparse_witness_code_cost {M : RawIncidence}
    (T : M.proposition1217Tally) (k : ℕ) :
    Fintype.card (q1217ActualSparseWitnessCode T k) ≤
      (T.start.card * (30 * M.atomCount ^ 3 * M.portCount ^ 3) + 1) ^ k := by
  rw [q1217_actual_sparse_witness_code_card]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (q1217_tally_steps_length_le T)) 1) k

end Boltzmann.HardSphere
