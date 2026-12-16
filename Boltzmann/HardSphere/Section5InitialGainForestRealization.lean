module

public import Boltzmann.HardSphere.Equation571InitialGainLinkForest
public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge
public import Boltzmann.HardSphere.PenroseMolecules
public import Boltzmann.Molecule.InitialGainDecoration

/-!
# Recovering actual first-piece gain ends from a corrected forest

An arbitrary selected first representative already realizes the ordinary
link forest. Its original previous-label subset contains the isolated labels
as well. These two facts construct the gain decoration on that actual
representative, so the recursive source can enter native gluing with every
initial gain retained. No new initial edge or physical molecule is created.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainForestRealization
open Classical Boltzmann.Molecule
noncomputable section

variable (M : Definition57OneLayerMolecule 1) {H0 : Finset ℕ}
  (forest : Equation571InitialGainForest H0)
  (included : H0 ⊆ M.molecule.labels.labelSet)
  (realizes : forest.linkForest.Realizes M.molecule)

include included in
private theorem includedGain :
    forest.gainSet ⊆ M.molecule.labels.labelSet := by
  intro label member
  exact included ((forest.mem_gainSet_iff label).mp member).1

private def gainLine (label : Equation571InitialVertex forest.gainSet) :
    M.molecule.data.incidence.Line :=
  ((M.molecule.labels.linesLabeledByEquiv forest.gainSet
    (includedGain M forest included)).symm label).1

private theorem gainLine_label (label : Equation571InitialVertex forest.gainSet) :
    M.molecule.labels (gainLine M forest included label) = label.1 :=
  M.molecule.labels.linesLabeledByEquiv_symm_label forest.gainSet
    (includedGain M forest included) label

private def gainBottom : Equation571InitialVertex forest.gainSet ↪
    M.molecule.data.incidence.BottomEnd where
  toFun label := M.molecule.wellFormed.lineEndWellFormed.bottomEndOf
    (gainLine M forest included label)
  inj' := by
    intro first second equal
    let ends := M.molecule.wellFormed.lineEndWellFormed
    have lines := ends.lineEquivBottomEnd.injective equal
    apply Subtype.ext
    exact (gainLine_label M forest included first).symm.trans
      ((congrArg M.molecule.labels lines).trans
        (gainLine_label M forest included second))

private theorem gainBottom_label (label : Equation571InitialVertex forest.gainSet) :
    M.molecule.labels
      (M.molecule.data.incidence.lineOfEdge
        (gainBottom M forest included label).1) = label.1 := by
  change M.molecule.labels
    (M.molecule.data.incidence.lineOfEdge
      (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf
        (gainLine M forest included label)).1) = _
  rw [M.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
  exact gainLine_label M forest included label

/-- Actual bottom ends of all isolated initial labels on this representative. -/
def gain : InitialGainSet M.molecule.data where
  ends := Finset.univ.map (gainBottom M forest included)
  lowestLayer _ := M.lowestLayer_eq
  startsAtOne edge _ := by
    let next := M
    have lower := (next.molecule.data.layers.startLayerOfBottomEnd edge).lower_le
    have upper := (next.molecule.data.layers.startLayerOfBottomEnd edge).le_upper
    exact Nat.le_antisymm (upper.trans next.highestLayer_eq.le)
      (next.lowestLayer_eq.symm.le.trans lower)
  unlinked edge member link incident := by
    obtain ⟨label, _, rfl⟩ := Finset.mem_map.mp member
    let molecule := M.molecule
    have linked : molecule.data.LineHasInitialLink molecule.wellFormed
        (gainLine M forest included label) := by
      refine ⟨link, (molecule.data.links.lineIncident_iff_exists_end
        molecule.wellFormed.lineEndWellFormed link _).mpr ?_⟩
      exact ⟨gainBottom M forest included label, incident,
        molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _⟩
    have supported : molecule.labels (gainLine M forest included label) ∈
        initialLinkLabelSet molecule :=
      (mem_initialLinkLabelSet molecule _).mpr ⟨_, linked, rfl⟩
    change M.molecule.labels (gainLine M forest included label) ∈
      initialLinkLabelSet M.molecule at supported
    rw [forest.linkForest.initialLinkLabelSet_eq_of_realizes M.molecule realizes,
      gainLine_label] at supported
    exact (Finset.mem_sdiff.mp supported).2 label.2


/-- The selected gain labels are exactly the isolated vertices of the leaf. -/
theorem gain_labels :
    (gain M forest included realizes).labelSet M.molecule = forest.gainSet := by
  ext label
  constructor
  · intro member
    obtain ⟨edge, selected, naming⟩ := Finset.mem_image.mp member
    obtain ⟨original, _, rfl⟩ := Finset.mem_map.mp selected
    have names : original.1 = label :=
      (gainBottom_label M forest included original).symm.trans naming
    exact names ▸ original.2
  · intro member
    let original : Equation571InitialVertex forest.gainSet := ⟨label, member⟩
    refine Finset.mem_image.mpr ⟨gainBottom M forest included original,
      Finset.mem_map.mpr ⟨original, Finset.mem_univ _, rfl⟩, ?_⟩
    exact gainBottom_label M forest included original

/-- Actual bottom-end cardinality equals the isolated-vertex count. -/
theorem gain_card :
    (gain M forest included realizes).ends.card = forest.gainSet.card := by
  change (Finset.univ.map (gainBottom M forest included)).card = _
  rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]

/-- Ordinary links and selected gains recover the full original boundary. -/
theorem gain_support_labels :
    (gain M forest included realizes).supportLabelSet M.molecule = H0 := by
  unfold InitialGainSet.supportLabelSet
  rw [gain_labels, forest.linkForest.initialLinkLabelSet_eq_of_realizes M.molecule realizes]
  exact Finset.sdiff_union_of_subset (fun _ member => (forest.mem_gainSet_iff _).mp member |>.1)

end
end Boltzmann.HardSphere.Section5InitialGainForestRealization
