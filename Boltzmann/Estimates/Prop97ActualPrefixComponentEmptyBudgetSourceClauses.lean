module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.ActualRefiningPrefixCount
public import Boltzmann.Molecule.ODeletionSelectedComponentCarriers
public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.Cutting.Prop123Components
public import Mathlib.SetTheory.Cardinal.Finite
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudget

/-!
# Original complete-component and EMPTY budget for an actual deletion prefix

The complete edge-component carrier is the disjoint sum of whole atom-bond
components and literal EMPTY edges. One actual O surgery can split only the
component containing its two replacement edges, and adds at most one complete
component. The same prefix therefore costs at most its actual number of
surgeries. The final source bound reads Clause B and lifespan from either
original qualified family, never from the current target.

This is the original-root predecessor for the UP Four/EMPTY ledger. It does
not bound fragments of an arbitrary later free cut or complete Proposition 9.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq




/-- Original Clause B and all-line lifespans pay the complete current
components and EMPTY ends along this same actual deletion prefix. -/
theorem q97_actual_prefix_component_empty_budget_of_source_clauses
    (source : InitialGainMolecule)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    {target : MoleculeData} (trace : ODeletionPrefix source.molecule.data target) :
    target.incidence.bondComponentNumber Finset.univ + GoodnessContext.emptyEndCount target.incidence ≤
      source.molecule.data.layers.rootLineNumber + trace.stepCount := by
  have original := source.molecule.data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber
    source.molecule.wellFormed clauseB lifespans
  exact (q97_actual_prefix_component_empty_growth trace).trans
    (Nat.add_le_add_right original trace.stepCount)


end
end Boltzmann.HardSphere.Proposition97Qualified
