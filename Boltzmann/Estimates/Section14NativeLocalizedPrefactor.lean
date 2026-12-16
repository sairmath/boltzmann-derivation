module

public import Boltzmann.Estimates.Section14LocalizedVelocityClock
public import Boltzmann.Molecule.Section14RootSegmentRecoveredSource

/-!
# The constructed localization pieces on the actual regularized measure

The same original velocity/clock prefactor survives Point 4 by the proved
native recovery map on every fixed-root input. Actual localized support
removes the cutoff implication, so the resulting estimate is ready for
integration and the subsequent Section 14.3 cut-subcase bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration Boltzmann.Estimates
open scoped BigOperators ENNReal
noncomputable section

variable (p : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M
    (M.section14RootLine member.2.2.2.1) = HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
private abbrev inputBoundary := M.section14RootBoundary member.2.2.2.1 connected hasAtom
local notation "Source" => inputBoundary p M member connected hasAtom

private abbrev inputRoot := M.section14RootSegmentFixedTop member.2.2.2.1 connected hasAtom
local notation "Root" => inputRoot p M member connected hasAtom

/-- Original T data provide one common prefactor for every compensated
localized piece on the native regularized source at every fixed phase. -/
theorem section14_exactT_regularized_localized_prefactor
    (presentations : (Source).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {beta T : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    (speed : ℝ) (speedNonnegative : 0 ≤ speed) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (p.recollisionCap : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ (d : ℕ) (schedule : (Source).data.incidence.Definition73AtomLinearization)
        (epsilon : ℝ), 0 < epsilon →
        ∀ (previous : ℕ) (V : Finset (Source).data.incidence.Edge),
          V ⊆ (Source).data.incidence.bottomEndEdges →
          ∀ q : Definition73AllEdgeRealAssociatedVariables d (Source).data.incidence → ℝ≥0∞,
            (∀ state, q state ≤ ∏ edge : (Source).data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
              (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta previous - (beta / (100000 * (p.L : ℝ))) / 2
                else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
            (∀ state, q state ≠ 0 → ∀ edge, ‖(state.1 edge).2‖ ≤ speed) →
            ∀ phase : PhasePoint d,
            ∀ᵐ state ∂retainedFixedTopKernel (Section14RootSegment.schedule (Root) schedule)
              (Section14RootSegment.incidence_linePathWellFormed (Root) (Source).wellFormed.linePathWellFormed
                (Source).wellFormed.parentAcyclic) (Section14RootSegment.presentations (Root) presentations)
              epsilon (fun _ => phase),
              ENNReal.ofReal (∏ atom : (Source).data.incidence.Atom,
                (1 + ‖((Section14RootSegment.stateRecover (Root) state).1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
                  ((Section14RootSegment.stateRecover (Root) state).1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) *
                (ENNReal.ofReal (Real.exp (Boltzmann.layerBeta p.L beta (previous + 1) * ‖phase.2‖ ^ 2)) *
                  q (Section14RootSegment.stateRecover (Root) state)) ≤
                ENNReal.ofReal B * ENNReal.ofReal
                  (Real.exp (-(beta / (40 * p.L)) * ‖phase.2‖ ^ 2) *
                    Real.exp (-(beta / (80 * p.L)) * (∑ edge ∈ V, ‖((Section14RootSegment.stateRecover (Root) state).1 edge).2‖ ^ 2)) *
                    Real.exp (-(beta / 4) * (∑ edge ∈ (Source).data.incidence.bottomEndEdges \ V,
                      ‖((Section14RootSegment.stateRecover (Root) state).1 edge).2‖ ^ 2)) *
                    Real.exp (-(section14IntermediateBeta p.L beta previous) *
                      (∑ edge ∈ (Source).data.incidence.topEndEdges.erase (Root).1.1,
                        ‖((Section14RootSegment.stateRecover (Root) state).1 edge).2‖ ^ 2)))) ∧
      ∀ (scale K : ℝ), 1 ≤ scale → 0 ≤ K →
        (M.data.incidence.atomCount : ℝ) ≤ scale ^ K → (tau.1 : ℝ)⁻¹ ≤ scale →
        ∀ omitted : Finset M.data.incidence.Atom,
          ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
            M.data.layers tau omitted) ≤
            ENNReal.ofReal ((1 + 2 * speed) ^ M.definition71Rho *
              (Real.exp (32 * A ^ 3)) ^ M.definition71Rho *
              (C * Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
              scale ^ ((K + 1) * (omitted.card : ℝ))) := by
  dsimp only
  obtain ⟨B, bOne, bounds, clocks⟩ := section14_exactT_retained_localized_prefactor
    p M member connected hasAtom presentations tau betaPositive betaUpper timeBudget speed speedNonnegative
  refine ⟨B, bOne, ?_, clocks⟩
  intro d schedule epsilon positive previous V subset q gaussian support phase
  have originalBound := bounds d schedule epsilon positive previous (Root) (fun _ => phase) V subset q gaussian
  have recovered := Section14RootSegment.retainedFixedTopKernel_map_recover (Root) schedule
    (Source).wellFormed.linePathWellFormed (Source).wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed member.2.2.2.1 connected hasAtom) presentations positive (fun _ => phase)
  rw [← recovered] at originalBound
  have native := ae_of_ae_map (Section14RootSegment.measurable_stateRecover (Root) d).aemeasurable originalBound
  filter_upwards [native] with state bound
  by_cases zero : q (Section14RootSegment.stateRecover (Root) state) = 0
  · simp only [zero, mul_zero, zero_le]
  · exact bound (support _ zero)

end
end Boltzmann.Molecule.LabeledMolecule
