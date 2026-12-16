module

public import Boltzmann.HardSphere.Proposition72FixedCodeMoleculeIso
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Actual terminal root labels in the common incidence-code coordinates

Only actual root labels are stored. Their full graph pairs the common line
coordinate with the original literal label. The entire ambient finite graph
carrier has the required power bound, including empty root fibers. Equality
of the actual graphs proves the root-label law for the already decoded line
map; no preservation of non-root or intermediate-layer labels is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

namespace Proposition72PresentationOfCode

variable {code : Proposition72RealizedIncidenceCode}

/-- The complete root-label assignment in the common original line
coordinates, with literal original labels and no non-root labels. -/
def rootLabelGraph (presentation : Proposition72PresentationOfCode code) : Finset (code.Line × ℕ) :=
  Finset.univ.image (fun root : RootLine presentation.1.molecule.data.layers =>
    (presentation.lines root.1, presentation.1.molecule.labels root.1))

/-- Each actual root occurs exactly once in the stored assignment. -/
theorem rootLabelGraph_card (presentation : Proposition72PresentationOfCode code) :
    presentation.rootLabelGraph.card = presentation.1.molecule.data.layers.rootLines.card := by
  rw [rootLabelGraph, Finset.card_image_of_injective]
  · rw [Finset.card_univ, fintypeCard_rootLine]
    rfl
  · intro first second same
    exact Subtype.ext (presentation.lines.injective (congrArg Prod.fst same))

/-- Every actual root-label pair is present with its original coordinate. -/
theorem rootLabelGraph_pair_mem (presentation : Proposition72PresentationOfCode code)
    (root : RootLine presentation.1.molecule.data.layers) :
    (presentation.lines root.1, presentation.1.molecule.labels root.1) ∈ presentation.rootLabelGraph :=
  Finset.mem_image.mpr ⟨root, Finset.mem_univ _, rfl⟩

/-- The actual assignment stays in the fixed literal root fiber H. -/
theorem rootLabelGraph_subset (presentation : Proposition72PresentationOfCode code)
    (H : Finset ℕ) (rootSet : presentation.1.molecule.labels.rootLabelSet
      presentation.1.molecule.data.layers = H) :
    presentation.rootLabelGraph ⊆ (Finset.univ : Finset code.Line) ×ˢ H := by
  intro pair member
  obtain ⟨root, _, rfl⟩ := Finset.mem_image.mp member
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [← rootSet]
  exact (presentation.1.molecule.labels.mem_rootLabelSet _ _).mpr ⟨root.1, root.2, rfl⟩

/-- Equal actual root-label graphs prove the exact terminal label law for
the already recovered original line map. No target-label law is a premise. -/
theorem lineMap_rootLabel (source target : Proposition72PresentationOfCode code)
    (same : source.rootLabelGraph = target.rootLabelGraph)
    (line : source.1.molecule.data.incidence.Line)
    (root : source.1.molecule.data.layers.IsRootLine line) :
    target.1.molecule.labels (lineMap source target line) = source.1.molecule.labels line := by
  have member := source.rootLabelGraph_pair_mem ⟨line, root⟩
  rw [same] at member
  obtain ⟨other, _, pair⟩ := Finset.mem_image.mp member
  have sameLine : lineMap source target line = other.1 := by
    apply target.lines.injective
    change target.lines (target.lines.symm (source.lines line)) = target.lines other.1
    rw [Equiv.apply_symm_apply]
    exact (congrArg Prod.fst pair).symm
  rw [sameLine]
  exact congrArg Prod.snd pair

end Proposition72PresentationOfCode

/-- All root-label pair sets of prescribed root cardinality in a fixed
common line carrier and fixed literal label fiber. -/
abbrev Proposition72RootLabelGraphChoices (code : Proposition72RealizedIncidenceCode)
    (H : Finset ℕ) (s : ℕ) :=
  {graph : Finset (code.Line × ℕ) // graph ∈ ((Finset.univ : Finset code.Line) ×ˢ H).powersetCard s}

/-- The whole root-label code carrier is bounded by the displayed power,
without an extra factor for labeling non-root or intermediate-layer lines. -/
theorem proposition72RootLabelGraphChoices_card_le (code : Proposition72RealizedIncidenceCode)
    (H : Finset ℕ) (s : ℕ) :
    Nat.card (Proposition72RootLabelGraphChoices code H s) ≤
      (Fintype.card code.Line * H.card) ^ s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_product, Finset.card_univ]
  exact Nat.choose_le_pow _ _

/-- Read the original root-label assignment into that complete finite
choice carrier using the unchanged actual common line coordinates. -/
def proposition72ActualRootLabelGraphChoice {code : Proposition72RealizedIncidenceCode}
    (presentation : Proposition72PresentationOfCode code) (H : Finset ℕ)
    (rootSet : presentation.1.molecule.labels.rootLabelSet presentation.1.molecule.data.layers = H) :
    Proposition72RootLabelGraphChoices code H presentation.1.molecule.data.layers.rootLines.card :=
  ⟨presentation.rootLabelGraph,
    Finset.mem_powersetCard.mpr ⟨presentation.rootLabelGraph_subset H rootSet,
      presentation.rootLabelGraph_card⟩⟩

end
end Boltzmann.HardSphere
