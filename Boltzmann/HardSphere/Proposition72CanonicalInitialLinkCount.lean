module

public import Boltzmann.Combinatorics.BoundedFinsetWords
public import Boltzmann.HardSphere.Proposition72FixedCodeCoordinates
public import Boltzmann.HardSphere.Equation571CanonicalInitialForest
public import Boltzmann.Molecule.Section10.InitialLinkRho

/-!
# Count all initial-link pairs in the same canonical line coordinates

The existing complete original initial forest and actual link/pair
equivalence prove linkCount <= s0. Hence all original unordered link pairs
fit a bounded finite-subset carrier in the canonical lower-cut lines.
The entire carrier, including diagonals and shared endpoints, has the
uniform power bound. Actual reconstruction still uses the same complete
pair set and original link identities proved in the code decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.Combinatorics
noncomputable section

/-- All original link identities are bounded by the ORIGINAL initial
support, from the existing full-support canonical forest accounting. -/
theorem proposition72OriginalLinkCount_le_initialSupport (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    M.data.incidence.linkCount ≤ M.initialLinkParticleNumber := by
  let graph := equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)
  have allForest : graph.IsForest := equation571CanonicalInitialLinkPairs_isForest M lowest forest
  have accounting := Fintype.card_congr (Equiv.ofBijective graph.rootedForestMap allForest)
  rw [Fintype.card_sum] at accounting
  have raw := Fintype.card_congr (equation571RawLinkEquivCanonicalInitialPair M)
  rw [Identity.card] at raw
  have vertices : Fintype.card (Equation571InitialVertex (initialLinkLabelSet M)) =
      M.initialLinkParticleNumber := by
    rw [Fintype.card_coe, initialLinkLabelSet_card_eq_initialLinkParticleNumber]
  omega

/-- All unordered pair choices of size at most the original support size,
on exactly the canonical line carrier used by the actual decoder. -/
abbrev Proposition72CanonicalInitialLinkChoices (code : Proposition72RealizedIncidenceCode)
    (s0 : ℕ) := BoundedFinset (Sym2 code.Line) s0

private theorem sym2_card_le_square (α : Type*) [Fintype α] :
    Fintype.card (Sym2 α) ≤ Fintype.card α * Fintype.card α := by
  have surjective : Function.Surjective (fun pair : α × α => Sym2.mk pair.1 pair.2) := by
    intro pair
    induction pair using Sym2.inductionOn with
    | _ first second => exact ⟨(first, second), rfl⟩
  simpa only [Fintype.card_prod] using Fintype.card_le_of_surjective _ surjective

/-- The whole alternative initial-link carrier, not only a selected forest,
is bounded uniformly by the complete canonical line count. -/
theorem proposition72CanonicalInitialLinkChoices_card_le
    (code : Proposition72RealizedIncidenceCode) (s0 P : ℕ)
    (lines : Fintype.card code.Line ≤ P) :
    Nat.card (Proposition72CanonicalInitialLinkChoices code s0) ≤ (P * P + 1) ^ s0 := by
  exact (boundedFinset_card_le (Sym2 code.Line) s0).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right
      ((sym2_card_le_square code.Line).trans (Nat.mul_le_mul lines lines)) 1) s0)

/-- The actual complete pair-coordinate set at physical layer one is
bounded by the original s0, through its unchanged raw link cardinality. -/
theorem proposition72ActualBottomCutLinks_card_le (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    (proposition72ActualCutPresentation M M.data.layers.bounds.bottom).inCodeFiber.links.card ≤
      M.initialLinkParticleNumber := by
  rw [Proposition72PresentationOfCode.links_card]
  change M.data.layerCutInitialLinkCount M.data.layers.bounds.bottom ≤ _
  rw [M.data.layerCutInitialLinkCount_of_one _ lowest]
  exact proposition72OriginalLinkCount_le_initialSupport M lowest forest

/-- Read ALL actual bottom initial links into the finite canonical choice
carrier, retaining their exact unordered pairs and complete link identities. -/
def proposition72ActualCanonicalInitialLinkChoice (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    Proposition72CanonicalInitialLinkChoices
      (proposition72ActualCutPresentation M M.data.layers.bounds.bottom).realizedCode
      M.initialLinkParticleNumber :=
  ⟨(proposition72ActualCutPresentation M M.data.layers.bounds.bottom).inCodeFiber.links,
    proposition72ActualBottomCutLinks_card_le M lowest forest⟩

/-- Every other original cut has precisely the empty initial-link code;
there is no per-layer initial-link choice to charge again. -/
theorem proposition72ActualNoninitialCutLinks_eq_empty (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (notOne : layer.1 ≠ 1) :
    (proposition72ActualCutPresentation M layer).inCodeFiber.links = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [Proposition72PresentationOfCode.links_card]
  exact M.data.layerCutInitialLinkCount_of_ne_one layer notOne

end
end Boltzmann.HardSphere
