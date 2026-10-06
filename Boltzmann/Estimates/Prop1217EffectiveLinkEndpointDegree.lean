module

public import Boltzmann.Molecule.Section10.InitialLinkBottomReaders

/-!
# Degree and partners for actual effective initial-link endpoint pairs

Remark 10.2's replacement family has its OWN pair identities on the
literal original bottom ends. Prove a degree bound for every actual bottom
end, including unsupported ends, and a distinct actual partner for each
original H0 end. No such degree bound is inferred for arbitrary old raw
initial links, and no old/new Link identity equivalence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.Section10

/-- Every actual bottom end belongs to at most two effective pairs;
unsupported original ends have degree zero. -/
theorem q1217_effective_bottom_degree_le_two
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (bottom : M.data.incidence.BottomEnd) :
    ((initialLinkReplacementBottomPairs M lowest candidate).filter (fun pair => bottom ∈ pair)).card ≤ 2 := by
  classical
  by_cases supported : ∃ vertex, initialLinkReplacementBottomEmbedding M lowest vertex = bottom
  · obtain ⟨vertex, rfl⟩ := supported
    rcases initialLinkReplacementBottomPairs_degree M lowest candidate vertex with one | two <;> omega
  · have empty : (initialLinkReplacementBottomPairs M lowest candidate).filter (fun pair => bottom ∈ pair) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro pair member
      obtain ⟨belongs, incident⟩ := Finset.mem_filter.mp member
      obtain ⟨original, _, rfl⟩ := Finset.mem_image.mp belongs
      obtain ⟨vertex, _, same⟩ := Sym2.mem_map.mp incident
      exact supported ⟨vertex, same⟩
    rw [empty, Finset.card_empty]
    exact Nat.zero_le _

/-- Each effective pair has two distinct literal original bottom ends. -/
theorem q1217_effective_bottom_pair_not_diag
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (pair : Sym2 M.data.incidence.BottomEnd)
    (member : pair ∈ initialLinkReplacementBottomPairs M lowest candidate) : ¬ pair.IsDiag := by
  obtain ⟨original, belongs, rfl⟩ := Finset.mem_image.mp member
  exact initialLinkReplacementBottomEndpoints_not_diag M lowest candidate ⟨original, belongs⟩

/-- An actual original H0 end has a distinct effective partner. The
conclusion concerns the replacement's own pair, not a fictitious old Link. -/
theorem q1217_effective_original_bottom_partner
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (bottom : M.data.incidence.BottomEnd)
    (supported : M.data.LineHasInitialLink M.wellFormed (M.data.incidence.lineOfEdge bottom.val)) :
    ∃ other : M.data.incidence.BottomEnd, other ≠ bottom ∧
      Sym2.mk bottom other ∈ initialLinkReplacementBottomPairs M lowest candidate := by
  have labels : M.labels (M.data.incidence.lineOfEdge bottom.val) ∈ initialLinkLabelSet M :=
    (mem_initialLinkLabelSet M _).mpr ⟨_, supported, rfl⟩
  obtain ⟨pair, member, incident⟩ := (initialLinkReplacementBottomPairs_support_iff M lowest candidate bottom).mpr labels
  refine ⟨Sym2.Mem.other incident, Sym2.other_ne (q1217_effective_bottom_pair_not_diag M lowest candidate pair member) incident, ?_⟩
  simpa only [Sym2.other_spec] using member

end Boltzmann.HardSphere
