module

public import Boltzmann.Molecule.IsolatedOSimplePairOrientation
public import Boltzmann.Molecule.Definition73FixedPhaseFiber

/-!
# Fixed and integrated coordinates for one O simple-pair convention change


Remark 7.7 and Definitions 7.3/8.2--8.3, printed pages 64--70. The exact
end-decoration exchange has separate measurable fixed and star charts. The
fixed parameter remains a parameter; only the original star measure is
pushed through its chart. The complete glued phase tuple is the original
tuple with the designated two readers exchanged, and is literally unchanged
on their copy locus. Every other reader, including empty ends, is retained.

The last two theorems prove the image-measure and SAME-Q identities from
AE copies on the ORIGINAL star measure. They do not infer a singular law
from support, transfer ambient AE facts, assert a fixed-fiber disintegration,
or identify the unrestricted Delta. Actual regular-source or vector-source
applications must supply their already proved original copy equation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IsolatedOSimplePairPhaseCharts

open Classical MeasureTheory IsolatedOSimplePairOrientation
open scoped ENNReal

noncomputable section

/-- Reindex the actual fixed parameters through the two-edge transposition. -/
def fixedPhaseChart (d : ℕ) (M : RawIncidence) (fixedEdge freeEdge : M.Edge) :
    Definition73FixedPhaseConfiguration d M ≃ᵐ
      Definition73FixedPhaseConfiguration d (exchange M fixedEdge freeEdge) :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
    (fixedEdgeEquiv M fixedEdge freeEdge)

/-- Reindex the actual integrated variables, without integrating fixed ends. -/
def starPhaseChart (d : ℕ) (M : RawIncidence) (fixedEdge freeEdge : M.Edge) :
    Definition73StarPhaseConfiguration d M ≃ᵐ
      Definition73StarPhaseConfiguration d (exchange M fixedEdge freeEdge) :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
    (starEdgeEquiv M fixedEdge freeEdge)

/-- The fixed chart reads precisely the corresponding original parameter. -/
theorem fixedPhaseChart_apply (d : ℕ) (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) (fixed : Definition73FixedPhaseConfiguration d M)
    (edge : Definition73FixedEdge M) :
    fixedPhaseChart d M fixedEdge freeEdge fixed
      (fixedEdgeEquiv M fixedEdge freeEdge edge) = fixed edge :=
  MeasurableEquiv.piCongrLeft_apply_apply _ _ _

/-- The star chart reads precisely the corresponding original variable. -/
theorem starPhaseChart_apply (d : ℕ) (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) (star : Definition73StarPhaseConfiguration d M)
    (edge : Definition73StarEdge M) :
    starPhaseChart d M fixedEdge freeEdge star
      (starEdgeEquiv M fixedEdge freeEdge edge) = star edge :=
  MeasurableEquiv.piCongrLeft_apply_apply _ _ _

/-- The exact finite-star volume changes with scalar one. This does not
assert ambient volume preservation on a fixed slice. -/
theorem measurePreserving_starPhaseChart (d : ℕ) (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) :
    MeasurePreserving (starPhaseChart d M fixedEdge freeEdge) := by
  exact volume_measurePreserving_piCongrLeft (fun _ => PhasePoint d)
    (starEdgeEquiv M fixedEdge freeEdge)

/-- Gluing commutes with both actual coordinate charts and the SAME raw
two-edge transposition. No equality of phase values is assumed here. -/
theorem glue_charts (d : ℕ) (M : RawIncidence) (fixedEdge freeEdge : M.Edge)
    (fixed : Definition73FixedPhaseConfiguration d M)
    (star : Definition73StarPhaseConfiguration d M) :
    definition73GlueFixedPhase d (exchange M fixedEdge freeEdge)
        (fixedPhaseChart d M fixedEdge freeEdge fixed)
        (starPhaseChart d M fixedEdge freeEdge star) =
      fun edge => definition73GlueFixedPhase d M fixed star
        (Equiv.swap fixedEdge freeEdge edge) := by
  funext targetEdge
  obtain ⟨edge, rfl⟩ := (Equiv.swap fixedEdge freeEdge).surjective targetEdge
  rw [Equiv.swap_apply_self]
  by_cases integrated : edge ∈ M.starEdges
  · let sourceEdge : Definition73StarEdge M := ⟨edge, integrated⟩
    calc
      _ = starPhaseChart d M fixedEdge freeEdge star
          (starEdgeEquiv M fixedEdge freeEdge sourceEdge) :=
        definition73GlueFixedPhase_apply_star d _ _ _
          (starEdgeEquiv M fixedEdge freeEdge sourceEdge)
      _ = star sourceEdge := starPhaseChart_apply d M fixedEdge freeEdge star sourceEdge
      _ = _ := (definition73GlueFixedPhase_apply_star d M fixed star sourceEdge).symm
  · let sourceEdge : Definition73FixedEdge M :=
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp integrated⟩
    calc
      _ = fixedPhaseChart d M fixedEdge freeEdge fixed
          (fixedEdgeEquiv M fixedEdge freeEdge sourceEdge) :=
        definition73GlueFixedPhase_apply_fixed d _ _ _
          (fixedEdgeEquiv M fixedEdge freeEdge sourceEdge)
      _ = fixed sourceEdge := fixedPhaseChart_apply d M fixedEdge freeEdge fixed sourceEdge
      _ = _ := (definition73GlueFixedPhase_apply_fixed d M fixed star sourceEdge).symm

/-- On the original serial-copy locus, ALL glued phase readers are unchanged. -/
theorem glue_charts_of_copy (d : ℕ) (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) (fixed : Definition73FixedPhaseConfiguration d M)
    (star : Definition73StarPhaseConfiguration d M)
    (copy : definition73GlueFixedPhase d M fixed star fixedEdge =
      definition73GlueFixedPhase d M fixed star freeEdge) :
    definition73GlueFixedPhase d (exchange M fixedEdge freeEdge)
        (fixedPhaseChart d M fixedEdge freeEdge fixed)
        (starPhaseChart d M fixedEdge freeEdge star) =
      definition73GlueFixedPhase d M fixed star := by
  rw [glue_charts]
  funext edge
  by_cases atFixed : edge = fixedEdge
  · subst edge
    simpa only [Equiv.swap_apply_left] using copy.symm
  by_cases atFree : edge = freeEdge
  · subst edge
    simpa only [Equiv.swap_apply_right] using copy
  rw [Equiv.swap_apply_of_ne_of_ne atFixed atFree]

/-- Exact image-law identity for the pushed original star measure. Only
copies under that SAME measure are used; no target law is assumed. -/
theorem map_glue_charts_of_ae_copy (d : ℕ) (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) (fixed : Definition73FixedPhaseConfiguration d M)
    (μ : Measure (Definition73StarPhaseConfiguration d M))
    (copies : ∀ᵐ star ∂μ, definition73GlueFixedPhase d M fixed star fixedEdge =
      definition73GlueFixedPhase d M fixed star freeEdge) :
    (μ.map (starPhaseChart d M fixedEdge freeEdge)).map
        (definition73GlueFixedPhase d (exchange M fixedEdge freeEdge)
          (fixedPhaseChart d M fixedEdge freeEdge fixed)) =
      μ.map (definition73GlueFixedPhase d M fixed) := by
  rw [Measure.map_map (measurable_definition73GlueFixedPhase d _ _)
    (starPhaseChart d M fixedEdge freeEdge).measurable]
  apply Measure.map_congr
  filter_upwards [copies] with star copy
  exact glue_charts_of_copy d M fixedEdge freeEdge fixed star copy

/-- The SAME arbitrary nonnegative all-edge test on the exact transformed
fixed fiber. The measurable bijection removes any measurability premise on Q. -/
theorem lintegral_glue_charts_of_ae_copy (d : ℕ) (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) (fixed : Definition73FixedPhaseConfiguration d M)
    (μ : Measure (Definition73StarPhaseConfiguration d M))
    (copies : ∀ᵐ star ∂μ, definition73GlueFixedPhase d M fixed star fixedEdge =
      definition73GlueFixedPhase d M fixed star freeEdge)
    (Q : Definition73AllEdgePhaseConfiguration d M → ℝ≥0∞) :
    (∫⁻ star, Q (definition73GlueFixedPhase d (exchange M fixedEdge freeEdge)
        (fixedPhaseChart d M fixedEdge freeEdge fixed) star)
      ∂μ.map (starPhaseChart d M fixedEdge freeEdge)) =
      ∫⁻ star, Q (definition73GlueFixedPhase d M fixed star) ∂μ := by
  rw [lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [copies] with star copy
  exact congrArg Q (glue_charts_of_copy d M fixedEdge freeEdge fixed star copy)

end

end Boltzmann.Molecule.IsolatedOSimplePairPhaseCharts
