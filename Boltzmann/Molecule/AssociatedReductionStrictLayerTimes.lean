module

public import Boltzmann.Molecule.Definition73RegularLayerEndpointAvoidance
public import Boltzmann.Molecule.AssociatedReductionResidualContact

/-!
# Actual collision-only reductions satisfy strict layer times almost everywhere

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.12,
equation (7.5), and Proposition 7.5, printed pages 27--29 and 64--67.
The absolute-clock state of an actual C-only associated reduction is a
complete regular state. Its genuine closed layer bounds and strict parent
ordering therefore give membership in the whole strict real associated
domain outside the already proved ordinary-bottom endpoint null set.

One bottom almost-everywhere condition is chosen before quantifying over
every particle count, trajectory and actual reduction with that bottom.
There is no uncountable intersection of trajectory-dependent AE sets.
Every original bottom phase, including empty ends, remains integrated.
The actual reduction retains its dimension-at-least-two, positive diameter,
positive lowest layer, admissibility and exact represented-carrier data;
none is replaced by a supplied strict-time or endpoint-avoidance premise.

The existing C-molecule hypothesis is explicit. This is a forward physical
endpoint result, not O-event regularity, elimination of unrelated time
ties, construction or uniqueness of prescribed dynamics, a physical
indicator equivalence, an input-sign comparison, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Boltzmann.HardSphere

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

-- Retain the actual ordinary bottom-volume enumeration of the endpoint theorem.
attribute [local instance 2000] Fintype.ofFinite

/-- Almost every ordinary bottom tuple simultaneously forces the strict
real layer domain for every actual matching C-only associated reduction.
The domain retains the original strict parent order, not a total schedule. -/
theorem ae_associatedReduction_mem_realAssociatedTimeDomain_of_isCMolecule
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (hC : data.incidence.IsCMolecule) :
    ∀ᵐ bottom ∂(volume : Measure
      (Definition73BottomEndPhaseConfiguration d data.incidence)),
      ∀ (N : ℕ) (gamma : RawTrajectory d N)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
          r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau := by
  have hendpoints := schedule.ae_regularContact_realAssociatedTimeDomain_iff_closedLayers
    (d := d) hpath presentations epsilon data.layers tau
  filter_upwards [hendpoints] with bottom hbottom
  intro N gamma r hboundary
  have hregular := r.absoluteClock_regularContact_of_isCMolecule presentations hC
  apply (hbottom (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
    hboundary hregular).mpr
  refine ⟨?_, ?_⟩
  · intro atom
    have hband := r.absoluteClockAtomTimes_mem_closed_layerBand atom
    change (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) ≤
        r.absoluteClockAtomTimes atom ∧
      r.absoluteClockAtomTimes atom ≤ ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
      at hband
    exact hband
  · intro parent child hparent
    exact r.absoluteClockAtomTimes_lt_of_parent hparent

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
