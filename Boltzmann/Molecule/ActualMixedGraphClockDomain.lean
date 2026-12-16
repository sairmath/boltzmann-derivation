module

public import Boltzmann.Molecule.ActualMixedParameterCoordinates
public import Boltzmann.Molecule.ActualMixedParameterGraphMajorant
public import Boltzmann.Molecule.ActualSelectedSpineClockDomain

/-!
# Literal mixed selected clocks retain the original projected domain

The actual parameter graph identifies terminal-named clocks with their
original selected atoms. Nonzero literal Q_M 1_P supplies the complete
original strict time domain by the existing real-time zero-extension law.
Its original clock is the witness for the literal projected domain.
Omitted clocks remain existential and every original parent inequality
is retained. This is the time-support input to the SAME T/Y application;
no fixed-omitted-clock box, new volume estimate or arbitrary-tree claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedGraphClockDomain

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualMixedParameterReader
open ActualMixedParameterCoordinates ActualMixedParameterGraphMajorant
open ActualTerminalNamedAngularSource ActualProjectedClockDomain

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

private def retainedAtom (selection : Selection tree)
    (atom : ↥((Finset.univ : Finset data.incidence.Atom) \
      (Finset.univ \ selectedOriginalAtoms selection))) : ↥(selectedOriginalAtoms selection) :=
  ⟨atom.val, by
    by_contra absent
    exact (Finset.mem_sdiff.mp atom.property).2
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)⟩

/-- The original selected-atom clocks, read at their actual terminal names. -/
def selectedClocks (selection : Selection tree)
    (time : ↥(selectedTerminalComponents selection) → ℝ) :
    ↥((Finset.univ : Finset data.incidence.Atom) \
      (Finset.univ \ selectedOriginalAtoms selection)) → ℝ :=
  fun atom => time (selectedAtomTerminalEquiv selection (retainedAtom selection atom))

theorem measurable_selectedClocks (selection : Selection tree) :
    Measurable (selectedClocks selection) := by
  apply measurable_pi_iff.mpr
  intro atom
  exact measurable_pi_apply (selectedAtomTerminalEquiv selection (retainedAtom selection atom))

/-- The SAME nonzero literal original input, on the proved parameter graph,
forces the named times into the actual projected strict clock domain.
The event is unchanged and no support assumption is imposed on it. -/
theorem selectedClocks_mem_projectedDomain_of_graph_literal_ne_zero
    (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection) (full : data.IsFull) (d : ℕ)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponents selection) → HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents selection) → ℝ)
    (velocity : ↥(selectedTerminalComponents selection) → Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (graph : (parameterProjection selection d
        ((terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      readbackGraph selection choices orientations full d epsilon presentations) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    let allEdgeQ := fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
    allEdgeQ state ≠ 0 →
      selectedClocks selection time ∈
        projectedDomain data.layers tau (Finset.univ \ selectedOriginalAtoms selection) := by
  intro originalQ allEdgeQ nonzero
  have intime := ActualSelectedSpineClockDomain.literal_allEdgeQ_ne_zero_timeDomain
    full d lowest labels tau fA epsilon initialLinks event state nonzero
  refine ⟨state.2, intime, ?_⟩
  funext atom
  let selected := retainedAtom selection atom
  let theta := (terminalCoordinates selection d).symm
    (fun terminal => (time terminal, (omega terminal, velocity terminal)))
  have projected := congrArg (fun value : ℝ × (Velocity d × Velocity d) => value.1)
    (parameterCoordinates_parameterProjection selection d theta selected)
  have clock : (parameterCoordinates selection d
      (parameterProjection selection d theta) selected).1 =
      time (selectedAtomTerminalEquiv selection selected) := by
    simpa only [theta, MeasurableEquiv.apply_symm_apply] using projected
  have parameters : parameterProjection selection d theta =
      parameterReader selection choices orientations full d epsilon state := graph.2
  rw [parameters] at clock
  exact (parameterCoordinates_parameterReader_time selection choices orientations full
    d epsilon state selected).symm.trans clock

end

end Boltzmann.Molecule.ActualMixedGraphClockDomain
