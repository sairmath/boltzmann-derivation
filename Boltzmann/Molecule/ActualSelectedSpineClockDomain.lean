module

public import Boltzmann.Molecule.ActualSelectedParameterCoordinates
public import Boltzmann.Molecule.ActualSelectedSpineGraphMajorant
public import Boltzmann.Molecule.ActualProjectedClockDomain
public import Boltzmann.Molecule.ActualLiteralSelectedFreeSpineAngular
public import Boltzmann.Molecule.Definition73LiteralRealInputHistory

/-!
# The actual selected graph and literal input retain the projected clocks

Use the complete original equation-(7.8) input, its arbitrary original
event, and its real-time zero extension. Nonzero input forces the SAME
original signed clock into the full strict layered domain. On the proved
parameter graph, C2337 reads precisely its selected original coordinates.
That original clock itself witnesses membership in the existing literal
projected domain; omitted coordinates are existential, not fixed anew.

No support hypothesis is added to the input or graph. No ambient or source
almost-everywhere statement is transferred to an angular trace. This is
pointwise support for the next actual T/Y consumer, not a domain-volume
bound, a simultaneous velocity image, or general cut-tree coverage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineClockDomain

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineOriginalFlux ActualSelectedSpineParameterReader
open ActualSelectedParameterCoordinates ActualSelectedSpineGraphMajorant
open ActualProjectedClockDomain
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

private def retainedAtom (mask : Mask spine)
    (atom : ↥((Finset.univ : Finset data.incidence.Atom) \
      (Finset.univ \ selectedOriginalAtoms mask))) : ↥(selectedOriginalAtoms mask) :=
  ⟨atom.val, by
    classical
    by_contra absent
    exact (Finset.mem_sdiff.mp atom.property).2
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)⟩

/-- Selected signed clocks in the exact retained carrier expected by the
existing projected domain. The double complement only changes subtype
proofs: every coordinate still has its literal original atom identity. -/
def selectedClocks (mask : Mask spine) (d : ℕ) (parameters : Parameters mask d) :
    ↥((Finset.univ : Finset data.incidence.Atom) \
      (Finset.univ \ selectedOriginalAtoms mask)) → ℝ :=
  fun atom => (parameterCoordinates mask d parameters (retainedAtom mask atom)).1

theorem measurable_selectedClocks (mask : Mask spine) (d : ℕ) :
    Measurable (selectedClocks mask d) := by
  apply measurable_pi_iff.mpr
  intro atom
  exact ((measurable_pi_apply (retainedAtom mask atom)).comp
    (measurable_parameterCoordinates mask d)).fst

/-- These clocks are the original ones pointwise, including empty selected
carriers and arbitrary kept operations. No regular-contact premise occurs. -/
theorem selectedClocks_parameterReader (mask : Mask spine)
    (orientations : Orientations mask) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    selectedClocks mask d (parameterReader mask orientations d state) =
      (fun atom : ↥((Finset.univ : Finset data.incidence.Atom) \
        (Finset.univ \ selectedOriginalAtoms mask)) => state.2 atom.val) := by
  funext atom
  exact congrFun (parameterCoordinates_parameterReader_time mask orientations d state)
    (retainedAtom mask atom)

/-- The exact literal all-edge test cannot be nonzero outside the complete
original strict time domain. The event is unchanged and need not be
measurable for this pointwise implication. Neither epsilon nor time is
rescaled, and the full-real chart leaves the entire clock function intact. -/
theorem literal_allEdgeQ_ne_zero_timeDomain
    (full : data.IsFull) (d : ℕ)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    let allEdgeQ := fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
    allEdgeQ state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
  intro originalQ allEdgeQ nonzero
  by_contra outside
  let input := (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state
  have inputOutside : input.2 ∉ definition73RealAssociatedTimeDomain data.layers tau := outside
  have zero : definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks)
        input = 0 := by
    rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight,
      ite_eq_right inputOutside]
  apply nonzero
  change event.indicator (fun value => ENNReal.ofReal
    (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) value))
        input = 0
  by_cases member : input ∈ event
  · rw [Set.indicator_of_mem member, zero, ENNReal.ofReal_zero]
  · exact Set.indicator_of_notMem member _

/-- Actual graph membership plus the SAME nonzero literal original test
puts the selected parameter clocks in the actual projected domain. The
witness is the whole original clock, with all original windows and parent
inequalities; nothing is assumed about a proposed projected clock domain. -/
theorem selectedClocks_mem_projectedDomain_of_graph_literal_ne_zero
    (mask : Mask spine) (orientations : Orientations mask)
    (full : data.IsFull) (d : ℕ)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (theta : Angles mask d)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (graph : (parameterProjection mask d theta, obs) ∈
      readbackGraph mask orientations d presentations epsilon) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    let allEdgeQ := fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
    allEdgeQ obs.2 ≠ 0 →
      selectedClocks mask d (parameterProjection mask d theta) ∈
        projectedDomain data.layers tau (Finset.univ \ selectedOriginalAtoms mask) := by
  intro originalQ allEdgeQ nonzero
  have intime := literal_allEdgeQ_ne_zero_timeDomain full d lowest labels tau fA
    epsilon initialLinks event obs.2 nonzero
  have parameters : parameterProjection mask d theta =
      parameterReader mask orientations d obs.2 := graph.2.1
  rw [parameters, selectedClocks_parameterReader]
  exact ⟨obs.2.2, intime, rfl⟩

end

end Boltzmann.Molecule.ActualSelectedSpineClockDomain
