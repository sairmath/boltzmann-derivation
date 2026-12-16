module

public import Boltzmann.Molecule.Definition73ResidualDiracCompactTransfer
public import Boltzmann.Molecule.Definition73FixedPhaseFiber

/-!
# Nonfull joint coordinates retain every original fixed-end parameter

Locked source: Definition 7.3(4), Remark 7.4 and the Proposition 7.5
fixed-bottom construction, printed pages 64--67. The established exact
star/fixed phase partition is promoted to a homeomorphism, then real atom
times are retained literally. Thus all-edge/time coordinates are equivalent
to (original star/time variables, ALL original fixed parameters), without
fullness, omitted fixed ends, or additional coordinates.

The measure in these coordinates is the pushforward of the EXISTING
scheduled REGULAR joint measure. It is not independent volume on all edges,
nor a product with fixed-parameter volume. Continuity and compact support
pull back through the proved homeomorphism. The existing compact all-edge
L1 theorem therefore gives genuine integrability and the original-bottom
residual-Dirac integral formula, without the full-only chart assumption.

These are JOINT tests of star/time variables and retained fixed labels.
No pointwise fixed-parameter conditional density, locally finite fixed
marginal, unrestricted Delta, or full Proposition 7.5 is asserted.
Arbitrary real epsilon, natural dimensions and empty carriers remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullFixedCoordinateTransfer

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The inverse of the EXISTING exact star/fixed partition is literal
restriction to both original edge subtypes. -/
theorem starFixedPhaseMeasurableEquiv_symm_apply
    (phases : Definition73AllEdgePhaseConfiguration d M) :
    (definition73StarFixedPhaseMeasurableEquiv d M).symm phases =
      (definition73RestrictStarPhase d M phases,
        definition73RestrictFixedPhase d M phases) := rfl

/-- Continuity of exact all-edge reconstruction from star and fixed blocks.
Only literal coordinate evaluations occur; no fullness is needed. -/
theorem continuous_starFixedPhaseMeasurableEquiv :
    Continuous (definition73StarFixedPhaseMeasurableEquiv d M) := by
  apply continuous_pi
  intro edge
  by_cases star : edge ∈ M.starEdges
  · have values :
        (fun input : Definition73StarPhaseConfiguration d M ×
            Definition73FixedPhaseConfiguration d M =>
          definition73StarFixedPhaseMeasurableEquiv d M input edge) =
        (fun input => input.1 ⟨edge, star⟩) := by
      funext input
      exact definition73GlueFixedPhase_apply_star d M input.2 input.1 ⟨edge, star⟩
    rw [values]
    fun_prop
  · have fixed : edge ∈ M.fixedEndEdges :=
      (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star
    have values :
        (fun input : Definition73StarPhaseConfiguration d M ×
            Definition73FixedPhaseConfiguration d M =>
          definition73StarFixedPhaseMeasurableEquiv d M input edge) =
        (fun input => input.2 ⟨edge, fixed⟩) := by
      funext input
      exact definition73GlueFixedPhase_apply_fixed d M input.2 input.1 ⟨edge, fixed⟩
    rw [values]
    fun_prop

/-- Both literal restrictions are continuous in the original finite-product
topologies, including empty star or fixed carriers. -/
theorem continuous_starFixedPhaseMeasurableEquiv_symm :
    Continuous (definition73StarFixedPhaseMeasurableEquiv d M).symm := by
  change Continuous (fun phases : Definition73AllEdgePhaseConfiguration d M =>
    ((fun edge : Definition73StarEdge M => phases edge.1),
      fun edge : Definition73FixedEdge M => phases edge.1))
  fun_prop

/-- Topological upgrade of the existing measurable equivalence; the
underlying exact star/fixed reconstruction is unchanged. -/
def starFixedPhaseHomeomorph :
    (Definition73StarPhaseConfiguration d M ×
      Definition73FixedPhaseConfiguration d M) ≃ₜ
        Definition73AllEdgePhaseConfiguration d M where
  toEquiv := (definition73StarFixedPhaseMeasurableEquiv d M).toEquiv
  continuous_toFun := continuous_starFixedPhaseMeasurableEquiv
  continuous_invFun := continuous_starFixedPhaseMeasurableEquiv_symm

/-- Preserve the exact existing star/fixed phase chart and every real atom
time. The displayed direction retains ALL original fixed labels as the
second block, not as an independently integrated replacement measure. -/
def nonfullFixedCoordinateMeasurableEquiv :
    Definition73AllEdgeRealAssociatedVariables d M ≃ᵐ
      (Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M) where
  toEquiv :=
    { toFun := fun state =>
        ((((definition73StarFixedPhaseMeasurableEquiv d M).symm state.1).1, state.2),
          ((definition73StarFixedPhaseMeasurableEquiv d M).symm state.1).2)
      invFun := fun input =>
        (definition73StarFixedPhaseMeasurableEquiv d M (input.1.1, input.2), input.1.2)
      left_inv := fun state => by
        apply Prod.ext
        · exact (definition73StarFixedPhaseMeasurableEquiv d M).apply_symm_apply state.1
        · rfl
      right_inv := fun input => by
        change
          ((((definition73StarFixedPhaseMeasurableEquiv d M).symm
            (definition73StarFixedPhaseMeasurableEquiv d M (input.1.1, input.2))).1,
              input.1.2),
            ((definition73StarFixedPhaseMeasurableEquiv d M).symm
              (definition73StarFixedPhaseMeasurableEquiv d M (input.1.1, input.2))).2) = input
        simp only [(definition73StarFixedPhaseMeasurableEquiv d M).symm_apply_apply,
          Prod.mk.eta] }
  measurable_toFun :=
    (((definition73StarFixedPhaseMeasurableEquiv d M).symm.measurable.comp
      measurable_fst).fst.prodMk measurable_snd).prodMk
        ((definition73StarFixedPhaseMeasurableEquiv d M).symm.measurable.comp measurable_fst).snd
  measurable_invFun :=
    ((definition73StarFixedPhaseMeasurableEquiv d M).measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)

/-- Freeze the forward reader as the literal two restrictions and the
unchanged real atom-time tuple. -/
theorem nonfullFixedCoordinateMeasurableEquiv_apply
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    nonfullFixedCoordinateMeasurableEquiv state =
      ((definition73RestrictStarPhase d M state.1, state.2),
        definition73RestrictFixedPhase d M state.1) := rfl

/-- The inverse is exactly the pre-existing fixed-parameter gluing map,
with the complete real-time function unchanged. -/
theorem nonfullFixedCoordinateMeasurableEquiv_symm_apply
    (input : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) :
    (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input =
      (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2) := rfl

theorem continuous_nonfullFixedCoordinateMeasurableEquiv :
    Continuous (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)) := by
  change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
    ((((definition73StarFixedPhaseMeasurableEquiv d M).symm state.1).1, state.2),
      ((definition73StarFixedPhaseMeasurableEquiv d M).symm state.1).2))
  exact ((continuous_starFixedPhaseMeasurableEquiv_symm.comp continuous_fst).fst.prodMk
    continuous_snd).prodMk
      (continuous_starFixedPhaseMeasurableEquiv_symm.comp continuous_fst).snd

theorem continuous_nonfullFixedCoordinateMeasurableEquiv_symm :
    Continuous (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm := by
  change Continuous (fun input : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M =>
    (definition73StarFixedPhaseMeasurableEquiv d M (input.1.1, input.2), input.1.2))
  exact (continuous_starFixedPhaseMeasurableEquiv.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)

/-- Genuine homeomorphism with the exact same functions as the measurable
chart. Compact support, not just measurability, can now be transported. -/
def nonfullFixedCoordinateHomeomorph :
    Definition73AllEdgeRealAssociatedVariables d M ≃ₜ
      (Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M) where
  toEquiv := (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).toEquiv
  continuous_toFun := continuous_nonfullFixedCoordinateMeasurableEquiv
  continuous_invFun := continuous_nonfullFixedCoordinateMeasurableEquiv_symm

/-- A compact joint test in original star/time and retained fixed labels
has compact support under the exact all-edge reader. -/
theorem hasCompactSupport_nonfullFixedCoordinatePullback
    {Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ} (hQ : HasCompactSupport Q) :
    HasCompactSupport (fun state => Q
      (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M) state)) :=
  hQ.comp_homeomorph nonfullFixedCoordinateHomeomorph

/-- The actual scheduled joint measure, reexpressed without fullness and
without discarding any original fixed label. No product measure on the
fixed block, conditional density, or epsilon factor is inserted. -/
def nonfullFixedRegularJointMeasure
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measure (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) :=
  (schedule.definition73ScheduledRegularJointMeasure presentations epsilon).map
    nonfullFixedCoordinateMeasurableEquiv

/-- No information in the actual regular joint measure is lost: exact
inverse coordinate transport recovers the existing all-edge measure. -/
theorem nonfullFixedRegularJointMeasure_map_inverse
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon).map
      (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm =
        schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  rw [nonfullFixedRegularJointMeasure, Measure.map_map
    (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm.measurable
    (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).measurable]
  simp only [Function.comp_def, MeasurableEquiv.symm_apply_apply]
  change Measure.map id
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) = _
  exact Measure.map_id

/-- The transported measure also has the exact independent residual-Dirac
construction. Only original bottom volume is used upstream; retaining a
fixed coordinate here does not make it an independent input variable. -/
theorem nonfullFixedRegularJointMeasure_eq_residual_map
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon =
      (schedule.definition73ResidualDiracJointHistoryMeasure hpath presentations epsilon).map
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.trans
          nonfullFixedCoordinateMeasurableEquiv) := by
  rw [nonfullFixedRegularJointMeasure,
    ← schedule.definition73ResidualDiracJointHistoryMeasure_map_inverse
      hpath presentations epsilon]
  exact Measure.map_map (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).measurable
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable

/-- Genuine real L1 for every continuous compact JOINT test of original
star/time variables and ALL retained fixed parameters, without fullness.
The proof uses the actual all-edge compact theorem, not ambient volume. -/
theorem integrable_nonfullFixedRegularJointMeasure_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    Integrable Q (nonfullFixedRegularJointMeasure schedule presentations epsilon) := by
  have pullback := integrable_definition73ScheduledRegularJointMeasure_compact
    schedule hpath presentations epsilon
    (fun state => Q (nonfullFixedCoordinateMeasurableEquiv state))
    (hQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv)
    (hasCompactSupport_nonfullFixedCoordinatePullback hcompact)
  exact (integrable_map_equiv nonfullFixedCoordinateMeasurableEquiv Q).mpr pullback

/-- Exact compact real integral in the retained-parameter coordinates:
ordinary volume is on ALL ORIGINAL BOTTOM phases, followed by the actual
residual-Dirac fiber. There is no independent fixed-end-volume assertion. -/
theorem integral_nonfullFixedRegularJointMeasure_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    (∫ input, Q input ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs, Q (nonfullFixedCoordinateMeasurableEquiv
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs)))
          ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  rw [nonfullFixedRegularJointMeasure, integral_map_equiv]
  exact integral_definition73ScheduledRegularJointMeasure_compact
    schedule hpath presentations epsilon _
    (hQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv)
    (hasCompactSupport_nonfullFixedCoordinatePullback hcompact)

end
end Boltzmann.Molecule.NonfullFixedCoordinateTransfer
