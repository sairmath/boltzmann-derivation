module

public import Boltzmann.Molecule.Cutting.Section15FinalScaleGrowth

/-!
# Numerical recurrence and threshold implications in Proposition 15.1

Source: arXiv:2408.07818v3, pages185–186. Scale index n is printed K_(n+1).
These scalar implications do not provide a growth chain, collision history,
or actual cutting counts. Their rank/size/collision inequalities must be
proved independently on the original carriers before any application.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere

theorem section15FinalScale_positive (d : ℕ) (dimension : 2 ≤ d) (n : ℕ) :
    1 ≤ section15FinalScale d n := by
  induction n with
  | zero =>
      have base := section15FinalD_base_le d dimension
      simpa only [section15FinalScale] using (show 1 ≤ section15FinalD d from by omega)
  | succ n ih =>
      have step := section15FinalScaleNext_ge_double d (section15FinalScale d n) dimension ih
      change 1 ≤ section15FinalScaleNext d (section15FinalScale d n)
      omega

theorem section15FinalScale_succ_ge_double (d : ℕ) (dimension : 2 ≤ d) (n : ℕ) :
    2 * section15FinalScale d n ≤ section15FinalScale d (n + 1) :=
  section15FinalScaleNext_ge_double d _ dimension (section15FinalScale_positive d dimension n)

theorem section15FinalScale_strictMono (d : ℕ) (dimension : 2 ≤ d) :
    StrictMono (section15FinalScale d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have positive := section15FinalScale_positive d dimension n
  have step := section15FinalScale_succ_ge_double d dimension n
  omega

theorem section15FinalScale_ge_geometric (d : ℕ) (dimension : 2 ≤ d) (n : ℕ) :
    section15FinalD d * 2 ^ n ≤ section15FinalScale d n := by
  induction n with
  | zero => simp [section15FinalScale]
  | succ n ih =>
      have step := section15FinalScale_succ_ge_double d dimension n
      rw [pow_succ]
      nlinarith

theorem section15FinalScale_ge_D (d : ℕ) (dimension : 2 ≤ d) (n : ℕ) :
    section15FinalD d ≤ section15FinalScale d n :=
  (section15FinalScale_strictMono d dimension).monotone (Nat.zero_le n)

/-- The printed |X| >= K_(j+1)/20 follows without changing either constant. -/
theorem section15FinalScale_rank_jump (d k : ℕ) (dimension : 2 ≤ d)
    (positive : 1 ≤ k) (rank size : ℝ)
    (rankSmall : rank < k)
    (rankJump : (section15FinalScaleNext d k : ℝ) ≤ rank + 10 * size) :
    (section15FinalScaleNext d k : ℝ) / 20 ≤ size := by
  have double : 2 * (k : ℝ) ≤ (section15FinalScaleNext d k : ℝ) := by
    exact_mod_cast section15FinalScaleNext_ge_double d k dimension positive
  linarith

/-- A side carrying at least half of X has the exact printed /40 lower bound. -/
theorem section15FinalScale_large_side (d k : ℕ) (dimension : 2 ≤ d)
    (positive : 1 ≤ k) (rank size side : ℝ)
    (rankSmall : rank < k)
    (rankJump : (section15FinalScaleNext d k : ℝ) ≤ rank + 10 * size)
    (half : size ≤ 2 * side) :
    (section15FinalScaleNext d k : ℝ) / 40 ≤ side := by
  have bound := section15FinalScale_rank_jump d k dimension positive rank size rankSmall rankJump
  linarith

/-- Scalar inversion of the original G bound; no trajectory statement is assumed. -/
theorem section15FinalScale_connection_gt_particle (d k conn : ℕ)
    (dimension : 2 ≤ d) (positive : 1 ≤ k) (size : ℝ)
    (large : (section15FinalScaleNext d k : ℝ) / 40 ≤ size)
    (collision : size ≤ moleculeCollisionBound conn) :
    section15FinalScaleParticle d k < conn := by
  by_contra h
  have monotone := section15_moleculeCollisionBound_mono (Nat.le_of_not_gt h)
  have strict := section15FinalScaleNext_gt_forty_G d k dimension positive
  linarith

/-- The strict large-connection threshold printed on page186. -/
theorem section15FinalScale_connection_gt (d k conn : ℕ)
    (dimension : 2 ≤ d) (positive : 1 ≤ k) (size : ℝ)
    (large : (section15FinalScaleNext d k : ℝ) / 40 ≤ size)
    (collision : size ≤ moleculeCollisionBound conn) :
    section15FinalD d * k < conn :=
  (section15FinalScaleParticle_ge d k dimension positive).trans_lt
    (section15FinalScale_connection_gt_particle d k conn dimension positive size large collision)

/-- First-crossing arithmetic for an independently constructed rank sequence.
The output includes that every preceding index is strictly below its scale. -/
theorem section15FinalScale_first_crossing (d : ℕ) (rank : ℕ → ℕ) (n : ℕ)
    (initial : rank 0 < section15FinalScale d 0)
    (terminal : section15FinalScale d n ≤ rank n) :
    ∃ j < n, (∀ i ≤ j, rank i < section15FinalScale d i) ∧
      section15FinalScale d (j + 1) ≤ rank (j + 1) := by
  have existsHit : ∃ t, section15FinalScale d t ≤ rank t := ⟨n, terminal⟩
  let t := Nat.find existsHit
  have hit : section15FinalScale d t ≤ rank t := Nat.find_spec existsHit
  have bound : t ≤ n := Nat.find_min' existsHit terminal
  have positive : 0 < t := by
    by_contra h
    have zero : t = 0 := by omega
    rw [zero] at hit
    omega
  refine ⟨t - 1, by omega, ?_, ?_⟩
  · intro i hi
    exact Nat.lt_of_not_ge (Nat.find_min existsHit (by omega : i < t))
  · simpa only [Nat.sub_add_cancel positive] using hit

end Boltzmann.Molecule
