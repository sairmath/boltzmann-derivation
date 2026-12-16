module

public import Boltzmann.Kinetic.CollisionSpatialIncrement
public import Boltzmann.Main.TheoremOneDecreasingWeight
public import Mathlib.MeasureTheory.Group.Measure

/-!
# A genuine uniform essential bound for actual spatial translation increments

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and 188--189,
the source weighted essential bound and spatial-translation route toward
Appendix A. An actual phase-space spatial translation preserves null sets.
The original and translated weighted source factors are simultaneously
bounded at AE phase points, separately for every chosen displacement.

The positive finite Maxwellian factor first proves that both original
density values are finite at those points. The exact real-to-ENNReal
inverse then gives the actual translation-increment bound by twice A.
No totalization of an infinite density to zero is used in that comparison.

This proves a non-circular preliminary bound in weighted phase essential
supremum, independent of any ordinary Bol-norm finiteness. It does not
prove a Lipschitz modulus, uniqueness, evolved spatial continuity, or an
ordinary/essential supremum equivalence. The shift is arbitrary, and no
density measurability or representation regularity is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {b A : ℝ} {f : NonnegativePhaseDensity d}

/-- The actual weighted spatial translation increment is bounded at AE
phase points by twice the source essential bound, for every chosen shift. -/
theorem ae_maxwellianWeight_mul_spatialDensityIncrement_le_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f z)
      volume ≤ ENNReal.ofReal A) (h : Boltzmann.Position d) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      maxwellianWeight b z * ENNReal.ofReal |spatialDensityIncrement f h z.1 z.2| ≤
        2 * ENNReal.ofReal A := by
  have hbase : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      maxwellianWeight b z * f z ≤ ENNReal.ofReal A :=
    (ENNReal.ae_le_essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f z)).mono
      (fun _ hz ↦ hz.trans bound)
  have hshift : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      maxwellianWeight b z * f (z.1 + h, z.2) ≤ ENNReal.ofReal A := by
    have hprod := hbase
    rw [Boltzmann.phasePoint_volume_eq_prod] at hprod ⊢
    have transported := (MeasureTheory.QuasiMeasurePreserving.prodMap
      (measurePreserving_add_right
        (volume : Measure (Boltzmann.Position d)) h).quasiMeasurePreserving
      (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure (Boltzmann.Velocity d)))).ae hprod
    simpa only [Prod.map, id_eq, maxwellianWeight] using transported
  filter_upwards [hbase, hshift] with z hzbase hzshift
  have hweight : maxwellianWeight b z ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hfiniteBase : f z ≠ ⊤ := by
    intro htop
    have hproduct : maxwellianWeight b z * f z = ⊤ :=
      ENNReal.mul_eq_top.mpr (Or.inl ⟨hweight, htop⟩)
    exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hzbase) hproduct
  have hfiniteShift : f (z.1 + h, z.2) ≠ ⊤ := by
    intro htop
    have hproduct : maxwellianWeight b z * f (z.1 + h, z.2) = ⊤ :=
      ENNReal.mul_eq_top.mpr (Or.inl ⟨hweight, htop⟩)
    exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hzshift) hproduct
  have hincrement : ENNReal.ofReal |spatialDensityIncrement f h z.1 z.2| ≤
      f (z.1 + h, z.2) + f z := by
    have habs : |(f (z.1 + h, z.2)).toReal - (f z).toReal| ≤
        (f (z.1 + h, z.2)).toReal + (f z).toReal := by
      simpa only [sub_zero, zero_sub, abs_neg, ENNReal.abs_toReal] using
        abs_sub_le (f (z.1 + h, z.2)).toReal 0 (f z).toReal
    calc
      _ ≤ ENNReal.ofReal ((f (z.1 + h, z.2)).toReal + (f z).toReal) :=
        ENNReal.ofReal_le_ofReal habs
      _ = _ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hfiniteShift, ENNReal.ofReal_toReal hfiniteBase]
  calc
    _ ≤ maxwellianWeight b z * (f (z.1 + h, z.2) + f z) := mul_le_mul' le_rfl hincrement
    _ = maxwellianWeight b z * f (z.1 + h, z.2) + maxwellianWeight b z * f z := mul_add _ _ _
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal A := add_le_add hzshift hzbase
    _ = _ := by ring

/-- The actual weighted translation difference has a uniformly finite
essential bound, with no ordinary Bol-norm or propagated-modulus premise. -/
theorem essSup_maxwellianWeight_mul_spatialDensityIncrement_le_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f z)
      volume ≤ ENNReal.ofReal A) (h : Boltzmann.Position d) :
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * ENNReal.ofReal |spatialDensityIncrement f h z.1 z.2|) volume ≤
        2 * ENNReal.ofReal A :=
  essSup_le_of_ae_le _ (ae_maxwellianWeight_mul_spatialDensityIncrement_le_of_essSup bound h)

end

end Boltzmann.Kinetic

namespace Boltzmann.Main

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual source bound at twice beta yields the same uniform bound
for translation increments at the explicit decreasing weight, at each physical time. -/
theorem theoremOneDecreasingWeight_spatialDensityIncrement_essSup
    {d : ℕ} {beta T A : ℝ} {f : TimeDependentDensity d}
    (hbeta : 0 < beta) (hT : 0 ≤ T) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (h : Boltzmann.Position d) :
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
        ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|) volume ≤
          2 * ENNReal.ofReal A :=
  essSup_maxwellianWeight_mul_spatialDensityIncrement_le_of_essSup
    (theoremOneDecreasingWeight_essSup hbeta hT bound ht) h

end

end Boltzmann.Main
