module

public import Boltzmann.Molecule.Section10.InitialLinkForestMajorant
public import Boltzmann.Molecule.Section10.InitialLinkPhysicalFactor
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Proposition 10.1 on the original molecule and configuration

Locked source: arXiv:2408.07818v3, equations (10.1)--(10.2), printed
pages 95--96. The left side is the existing complete initial-link factor,
including a separate equality convention for every original identity.
The right side uses new pair identities, their actual original bottom ends,
and the same normalized physical configuration. Its finite family depends
only on the exact original incident-label support, not on positions.

The original bottom forest and the explicit finite-size smallness condition
are retained. Exact regular or error F membership supplies the former.
The logarithmic smallness and counting theorems are separate quantitative
interfaces; this file does not assume or prove the Proposition 7.2 count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-- A constructed replacement on the original molecule, with its component
partition preserved and the actual pointwise product inequality proved. -/
theorem exists_initialLinkReplacementFactor_majorant
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    ∃ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
      candidate.graph.IsForest ∧
      (∀ first second, candidate.graph.SameComponent first second ↔
        (equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)).SameComponent
          first second) ∧
      initialLinkFactor M.wellFormed labels oldBoundary epsilon z ≤
        initialLinkReplacementFactor M lowest labels newBoundary epsilon z candidate := by
  obtain ⟨candidate, acyclic, components, majorant⟩ := exists_initialLinkForest_majorant
    (equation571CanonicalInitialForest M lowest forest)
    (initialLinkSupportPosition M lowest labels z)
    (fun edge => oldBoundary ((equation571RawLinkEquivCanonicalInitialPair M).symm edge))
    newBoundary positive small supportSmall
  refine ⟨candidate, acyclic, components, ?_⟩
  rw [initialLinkFactor_eq_exactSupport_product M lowest,
    initialLinkReplacementFactor_eq_support_product]
  exact majorant

/-- Equation (10.1), pointwise for the EXISTING initial-link factor and the
position-independent family of all allowed degree-one-or-two replacements. -/
theorem initialLinkFactor_le_replacement_sum
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    initialLinkFactor M.wellFormed labels oldBoundary epsilon z ≤
      ∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
        initialLinkReplacementFactor M lowest labels newBoundary epsilon z candidate := by
  rw [initialLinkFactor_eq_exactSupport_product M lowest]
  simp_rw [initialLinkReplacementFactor_eq_support_product]
  exact initialLinkForest_factor_le_sum
    (equation571CanonicalInitialForest M lowest forest)
    (initialLinkSupportPosition M lowest labels z)
    (fun edge => oldBoundary ((equation571RawLinkEquivCanonicalInitialPair M).symm edge))
    newBoundary positive small supportSmall

/-- The source membership discharges the original forest input. Both
regular and error F retain clause (1c), including at the error top. -/
theorem initialLinkFactor_le_replacement_sum_of_exactF_or_error
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    initialLinkFactor M.wellFormed labels oldBoundary epsilon z ≤
      ∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
        initialLinkReplacementFactor M (member.elim (fun h => h.1) (fun h => h.1))
          labels newBoundary epsilon z candidate := by
  apply initialLinkFactor_le_replacement_sum M _ _ labels oldBoundary newBoundary
    positive small supportSmall z
  rcases member with regular | error
  · exact regular.2.2.2.2.2.1.2
  · exact error.2.2.2.2.2.2.1.2

/-- The same constructed majorizer supplies Proposition 10.4(8) on actual
bottom ends. Both statements concern ONE selected replacement. The new
link connection alternative applies to this candidate without a further
support or degree assumption. -/
theorem exists_initialLinkNormalization_of_exactF_or_error
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    let lowest := member.elim (fun h => h.1) (fun h => h.1)
    ∃ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
      candidate.graph.IsForest ∧
      (∀ first second, candidate.graph.SameComponent first second ↔
        (equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)).SameComponent
          first second) ∧
      (∀ vertex : Equation571InitialVertex (initialLinkLabelSet M),
        ((initialLinkReplacementBottomPairs M lowest candidate).filter
          (fun pair => initialLinkReplacementBottomEmbedding M lowest vertex ∈ pair)).card = 1 ∨
        ((initialLinkReplacementBottomPairs M lowest candidate).filter
          (fun pair => initialLinkReplacementBottomEmbedding M lowest vertex ∈ pair)).card = 2) ∧
      initialLinkFactor M.wellFormed labels oldBoundary epsilon z ≤
        initialLinkReplacementFactor M lowest labels newBoundary epsilon z candidate := by
  classical
  have forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed := by
    rcases member with regular | error
    · exact regular.2.2.2.2.2.1.2
    · exact error.2.2.2.2.2.2.1.2
  obtain ⟨candidate, acyclic, components, majorant⟩ :=
    exists_initialLinkReplacementFactor_majorant M _ forest labels oldBoundary newBoundary
      positive small supportSmall z
  exact ⟨candidate, acyclic, components,
    initialLinkReplacementBottomPairs_degree M _ candidate, majorant⟩

end

end Boltzmann.Molecule.Section10
