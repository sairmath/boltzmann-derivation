module

public import Boltzmann.Molecule.Cutting.ToyCutExecution
public import Boltzmann.Molecule.Cutting.ToyCutOperationEmptyLinks

/-!
# Empty-edge and initial-link exclusion throughout actual residual cuts

The same actual execution emits its free output and continues only on its
fixed output. Exclusion of original empty edges or links propagates through
that recursion, including its final remainder. These are carrier statements,
not assertions of elementary shape, Model I operation order, or gain counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- No empty edges occur in any emitted molecule or the final actual remainder
when the original source has none, including an empty cut list. -/
theorem toyCutExecution_emptyEndEdges (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom))
    (hempty : data.incidence.emptyEndEdges = ∅) :
    (∀ output ∈ (data.toyCutExecution hdata pieces).1,
      output.incidence.emptyEndEdges = ∅) ∧
      (data.toyCutExecution hdata pieces).2.incidence.emptyEndEdges = ∅ := by
  cases pieces with
  | nil =>
      rw [toyCutExecution]
      refine ⟨?_, hempty⟩
      intro output member
      exact False.elim (List.not_mem_nil member)
  | cons A rest =>
      have ih := (data.toyCutOutput hdata A false).toyCutExecution_emptyEndEdges
        (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A))
        (data.toyCutOutput_emptyEndEdges hdata A false hempty)
      rw [toyCutExecution]
      refine ⟨?_, ih.2⟩
      intro output member
      rcases List.mem_cons.mp member with rfl | member
      · exact data.toyCutOutput_emptyEndEdges hdata A true hempty
      · exact ih.1 output member
termination_by pieces.length
decreasing_by simp

/-- Every emitted molecule and the final actual remainder have zero internal
links if the original source has zero links; no links are inferred from atoms. -/
theorem toyCutExecution_linkCount (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom))
    (hlinks : data.incidence.linkCount = 0) :
    (∀ output ∈ (data.toyCutExecution hdata pieces).1,
      output.incidence.linkCount = 0) ∧
      (data.toyCutExecution hdata pieces).2.incidence.linkCount = 0 := by
  cases pieces with
  | nil =>
      rw [toyCutExecution]
      refine ⟨?_, hlinks⟩
      intro output member
      exact False.elim (List.not_mem_nil member)
  | cons A rest =>
      have ih := (data.toyCutOutput hdata A false).toyCutExecution_linkCount
        (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A))
        (data.toyCutOutput_linkCount hdata A false hlinks)
      rw [toyCutExecution]
      refine ⟨?_, ih.2⟩
      intro output member
      rcases List.mem_cons.mp member with rfl | member
      · exact data.toyCutOutput_linkCount hdata A true hlinks
      · exact ih.1 output member
termination_by pieces.length
decreasing_by simp

end Boltzmann.Molecule.MoleculeData
