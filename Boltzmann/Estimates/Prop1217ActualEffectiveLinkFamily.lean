module

public import Boltzmann.Estimates.Prop1217EffectiveLinkEndpointDegree
public import Boltzmann.Molecule.Section10.Proposition101Molecule

/-!
# Construct one effective link family on the original physical source

The existing Proposition 10.1 construction majorizes the original factor
using a genuine replacement with its OWN pair identities. Attach its
literal original-bottom degree, loop-free and distinct-partner facts.
The candidate is an output of the original forest and physical product
construction, not a supplied counting witness. No original molecule,
physical splitting data or raw Link identity is replaced or identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.Section10

/-- Original ExactIsF and original physical inputs construct an effective
family with the proved product majorant and actual endpoint bounds. This
is not a final good-piece or gain estimate. -/
theorem q1217_exists_actual_effective_link_family
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    ∃ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
      candidate.graph.IsForest ∧
      (∀ first second, candidate.graph.SameComponent first second ↔
        (equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)).SameComponent first second) ∧
      initialLinkFactor M.wellFormed labels oldBoundary epsilon z ≤
        initialLinkReplacementFactor M member.1 labels newBoundary epsilon z candidate ∧
      (∀ bottom : M.data.incidence.BottomEnd,
        ((initialLinkReplacementBottomPairs M member.1 candidate).filter (fun pair => bottom ∈ pair)).card ≤ 2) ∧
      (∀ pair ∈ initialLinkReplacementBottomPairs M member.1 candidate, ¬ pair.IsDiag) ∧
      ∀ bottom : M.data.incidence.BottomEnd,
        M.data.LineHasInitialLink M.wellFormed (M.data.incidence.lineOfEdge bottom.val) →
          ∃ other : M.data.incidence.BottomEnd, other ≠ bottom ∧
            Sym2.mk bottom other ∈ initialLinkReplacementBottomPairs M member.1 candidate := by
  have forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed := member.2.2.2.2.2.1.2
  obtain ⟨candidate, acyclic, components, majorant⟩ := exists_initialLinkReplacementFactor_majorant
    M member.1 forest labels oldBoundary newBoundary positive small supportSmall z
  exact ⟨candidate, acyclic, components, majorant,
    q1217_effective_bottom_degree_le_two M member.1 candidate,
    q1217_effective_bottom_pair_not_diag M member.1 candidate,
    q1217_effective_original_bottom_partner M member.1 candidate⟩

end Boltzmann.HardSphere
