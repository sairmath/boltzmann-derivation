module

public import Mathlib

/-!
# Phase-space conventions

This file fixes the labeled Euclidean phase-space representation used by the
M0 prototypes. The definitions follow the ambient spaces in paper Section 1.1.
They do not yet freeze the measure-theoretic realization of every paper object.
-/

@[expose] public section

namespace Boltzmann

/-- Position space in dimension `d`. -/
abbrev Position (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Velocity space in dimension `d`. -/
abbrev Velocity (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A one-particle phase point `z = (x, v)`. -/
abbrev PhasePoint (d : ℕ) := Position d × Velocity d

/-- A labeled `N`-particle phase-space configuration. -/
abbrev Configuration (d N : ℕ) := Fin N → PhasePoint d

/-- The position component of a phase point. -/
def position {d : ℕ} (z : PhasePoint d) : Position d := z.1

/-- The velocity component of a phase point. -/
def velocity {d : ℕ} (z : PhasePoint d) : Velocity d := z.2

/-- Paper Definition 1.1's pairwise non-overlap condition. -/
def Nonoverlap {d N : ℕ} (ε : ℝ) (z : Configuration d N) : Prop :=
  ∀ i j, i ≠ j → ε ≤ dist (position (z i)) (position (z j))

/-- The labeled non-overlap domain `D_N^ε` from paper Definition 1.1. -/
def nonoverlapSet (d N : ℕ) (ε : ℝ) : Set (Configuration d N) :=
  {z | Nonoverlap ε z}

/-- The labeled non-overlap domain is Borel measurable. -/
theorem measurableSet_nonoverlapSet (d N : ℕ) (ε : ℝ) :
    MeasurableSet (nonoverlapSet d N ε) := by
  unfold nonoverlapSet Nonoverlap position
  measurability

/-- The labeled non-overlap domain is closed. -/
theorem isClosed_nonoverlapSet (d N : ℕ) (ε : ℝ) :
    IsClosed (nonoverlapSet d N ε) := by
  unfold nonoverlapSet Nonoverlap
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _hij => ?_
  unfold position
  have hi : Continuous (fun z : Configuration d N => (z i).1) :=
    (continuous_apply i).fst
  have hj : Continuous (fun z : Configuration d N => (z j).1) :=
    (continuous_apply j).fst
  exact isClosed_le continuous_const (hi.dist hj)

end Boltzmann
