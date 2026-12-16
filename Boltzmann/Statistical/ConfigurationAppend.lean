module

public import Boltzmann.Basic.Measure

/-!
# Configuration concatenation and relabeling

Equation (1.11) evaluates an `(s+n)`-particle density at a configuration made
from `s` retained phase points and `n` integrated phase points.  This file
fixes that concatenation map.  It also records the independent permutation
action on labeled configurations used to state density symmetry.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory

/-- Concatenate two labeled configurations without changing the order inside
either block. -/
def appendConfiguration {d s n : ℕ}
    (z : Boltzmann.Configuration d s) (zTail : Boltzmann.Configuration d n) :
    Boltzmann.Configuration d (s + n) :=
  Fin.append z zTail

@[simp]
theorem appendConfiguration_castAdd {d s n : ℕ}
    (z : Boltzmann.Configuration d s) (zTail : Boltzmann.Configuration d n)
    (i : Fin s) :
    appendConfiguration z zTail (Fin.castAdd n i) = z i := by
  simp [appendConfiguration]

@[simp]
theorem appendConfiguration_natAdd {d s n : ℕ}
    (z : Boltzmann.Configuration d s) (zTail : Boltzmann.Configuration d n)
    (i : Fin n) :
    appendConfiguration z zTail (Fin.natAdd s i) = zTail i := by
  simp [appendConfiguration]

/-- Configuration concatenation as a bijection between a pair of blocks and
the combined labeled configuration. -/
def configurationAppendEquiv (d s n : ℕ) :
    (Boltzmann.Configuration d s × Boltzmann.Configuration d n) ≃
      Boltzmann.Configuration d (s + n) :=
  Fin.appendEquiv s n

@[simp]
theorem configurationAppendEquiv_apply (d s n : ℕ)
    (z : Boltzmann.Configuration d s × Boltzmann.Configuration d n) :
    configurationAppendEquiv d s n z = appendConfiguration z.1 z.2 :=
  rfl

/-- Relabel a configuration by precomposition with a permutation. -/
def relabelConfiguration {d N : ℕ} (σ : Equiv.Perm (Fin N))
    (z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  fun i => z (σ i)

@[simp]
theorem relabelConfiguration_apply {d N : ℕ} (σ : Equiv.Perm (Fin N))
    (z : Boltzmann.Configuration d N) (i : Fin N) :
    relabelConfiguration σ z i = z (σ i) :=
  rfl

@[simp]
theorem relabelConfiguration_refl {d N : ℕ}
    (z : Boltzmann.Configuration d N) :
    relabelConfiguration (Equiv.refl (Fin N)) z = z := by
  rfl

@[simp]
theorem relabelConfiguration_trans {d N : ℕ}
    (σ τ : Equiv.Perm (Fin N)) (z : Boltzmann.Configuration d N) :
    relabelConfiguration σ (relabelConfiguration τ z) =
      relabelConfiguration (σ.trans τ) z := by
  rfl

@[simp]
theorem relabelConfiguration_symm {d N : ℕ} (σ : Equiv.Perm (Fin N))
    (z : Boltzmann.Configuration d N) :
    relabelConfiguration σ.symm (relabelConfiguration σ z) = z := by
  funext i
  exact congrArg z (σ.apply_symm_apply i)

/-- Relabeling as a measurable equivalence. -/
def configurationRelabelMeasurableEquiv {d N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Boltzmann.Configuration d N ≃ᵐ Boltzmann.Configuration d N :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin N => Boltzmann.PhasePoint d) σ.symm

@[simp]
theorem configurationRelabelMeasurableEquiv_apply {d N : ℕ}
    (σ : Equiv.Perm (Fin N)) (z : Boltzmann.Configuration d N) :
    configurationRelabelMeasurableEquiv σ z = relabelConfiguration σ z :=
  by
    funext i
    simp [configurationRelabelMeasurableEquiv, relabelConfiguration,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Relabeling is measurable. -/
theorem measurable_relabelConfiguration {d N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Measurable (relabelConfiguration (d := d) σ) := by
  unfold relabelConfiguration
  fun_prop

/-- Relabeling preserves the exact labeled product Lebesgue volume. -/
theorem measurePreserving_relabelConfiguration {d N : ℕ}
    (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (relabelConfiguration (d := d) σ) := by
  refine (@MeasureTheory.volume_measurePreserving_piCongrLeft _ _ _ _
    (fun _ : Fin N => Boltzmann.PhasePoint d) σ.symm (fun _ => inferInstance)
    (fun _ => inferInstance)).congr
      (measurable_relabelConfiguration σ) ?_
  filter_upwards [] with z
  exact configurationRelabelMeasurableEquiv_apply σ z

/-- The non-overlap condition is invariant under particle relabeling. -/
theorem nonoverlap_relabelConfiguration_iff {d N : ℕ} {ε : ℝ}
    (σ : Equiv.Perm (Fin N)) (z : Boltzmann.Configuration d N) :
    Boltzmann.Nonoverlap ε (relabelConfiguration σ z) ↔
      Boltzmann.Nonoverlap ε z := by
  constructor
  · intro h i j hij
    simpa using h (σ.symm i) (σ.symm j) (by
      intro hEq
      exact hij (by simpa using congrArg σ hEq))
  · intro h i j hij
    exact h (σ i) (σ j) (σ.injective.ne hij)

end Boltzmann.Statistical
