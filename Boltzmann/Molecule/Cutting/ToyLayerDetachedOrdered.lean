module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentsConcatenated
public import Boltzmann.Molecule.Cutting.ToyLayerDetachedCount
public import Boltzmann.Molecule.Cutting.ToyDetachedCrossData

/-!
# Actual ordered removal of detached original lower components

The actual component DOWN runs are concatenated in the supplied original
component order. Their original chronological Four count is paid for by
the unchanged upper crossing count. Every original selected atom is cut
once, and the terminal lower carrier retains all original cross data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- Detached lower components admit an actual ordered original refinement
backed by complete native DOWN executions. Four counts are exact before
the original upper-crossing bound is applied. Original cross bonds, fibers,
X, two-connections and lower endpoint connectivity are all unchanged after
the selected component atoms are removed. Source NoTwo remains explicit.
This does not identify a later adjacent-preprocessed base with an initially
full component or assert whole-molecule DOWN priorities. -/
theorem toy_detached_lower_components_ordered_exists (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (hfull : data.incidence.IsFull) (h104 : data.incidence.NoTwoOvSegments)
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val)
    (order : List (data.LayerComponent lower)) (hnodup : order.Nodup)
    (hdetached : ∀ c ∈ order,
      ∀ a ∈ data.incidence.toyBondComponentAtoms (data.layers.atomsAt lower) c,
      ∀ b ∈ data.layers.toyUpperAtoms lower upper, ¬ data.incidence.BondAdjacent a b) :
    let M := data.incidence
    let D := data.layers.atomsAt lower
    let U := data.layers.toyUpperAtoms lower upper
    let C := fun c : data.LayerComponent lower => M.toyBondComponentAtoms D c
    let F := (data.layerCutMoleculeData hdata lower).incidence
    let A := fun c : data.LayerComponent lower => Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity lower).symm atom).1 ∈ C c
    let G := fun c : data.LayerComponent lower => F.toyFreePiece (A c)
    let Eatom := fun c : data.LayerComponent lower =>
      data.toy_layerComponent_freeAtomEquiv hdata lower c
    ∃ (steps : ∀ c : data.LayerComponent lower,
        List ((G c).toyReverse.UpState × Finset (G c).Atom))
      (fin : ∀ c : data.LayerComponent lower, (G c).toyReverse.UpState),
      (∀ c, (G c).ToyDownRun (G c).toyReverse.initialUpState (steps c) (fin c) ∧
        (fin c).remaining = ∅ ∧
        (∀ entry ∈ steps c, entry.2.Nonempty →
          (G c).PieceIsElementary entry.1.remaining entry.2) ∧
        (G c).toyReverse.toyUpCount (G c).PieceIsFour (steps c) = 1) ∧
      let cuts := order.flatMap fun c =>
        (steps c).map fun entry => entry.2.image fun n => (Eatom c n).1
      let ordered := RawIncidence.toyRefinementEntries M.initialUpState cuts
      (∀ entry ∈ ordered, entry.2.Nonempty →
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour ordered = order.length ∧
      (∀ atom : M.Atom, M.toyUpCount (fun _ cut => atom ∈ cut) ordered =
        if atom ∈ M.toySelectedComponentAtoms D order.toFinset then 1 else 0) ∧
      cuts.foldl (fun S T => S \ T) Finset.univ =
        Finset.univ \ M.toySelectedComponentAtoms D order.toFinset ∧
      M.toyUpCount M.PieceIsFour ordered ≤ data.layers.toyCrossingCount upper ∧
      let R := D \ M.toySelectedComponentAtoms D order.toFinset
      M.toyCrossBonds hdata.bondOrientation U R = M.toyCrossBonds hdata.bondOrientation U D ∧
      (∀ atom, M.toyCrossAt hdata.bondOrientation U R atom =
        M.toyCrossAt hdata.bondOrientation U D atom) ∧
      M.toyX hdata.bondOrientation U R = M.toyX hdata.bondOrientation U D ∧
      M.toyTwoConnections hdata.bondOrientation U R =
        M.toyTwoConnections hdata.bondOrientation U D ∧
      (∀ a b : M.AtomIn R,
        M.SameBondComponentWithin R a b ↔
          M.SameBondComponentWithin D
            ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
            ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩) := by
  classical
  intro M D U C F A G Eatom
  obtain ⟨steps, fin, hfamily, helementary, hfour, hatoms, hfold⟩ :=
    data.toy_layerComponents_ordered_exists hdata hC hfull h104 lower order hnodup
  have hdetachedSet : ∀ c ∈ order.toFinset, ∀ a ∈ M.toyBondComponentAtoms D c,
      ∀ b ∈ U, ¬ M.BondAdjacent a b := by
    intro c hc
    exact hdetached c (List.mem_toFinset.mp hc)
  have hcard := data.toy_detached_lower_components_card_le_crossingCount
    hdata hclauses lower upper horder order.toFinset hdetachedSet
  have hlength : order.length ≤ data.layers.toyCrossingCount upper := by
    simpa only [List.toFinset_card_of_nodup hnodup] using hcard
  refine ⟨steps, fin, hfamily, helementary, hfour, hatoms, hfold, ?_, ?_⟩
  · rw [hfour]
    exact hlength
  · exact M.toy_detached_removal_preserves_cross_data
      hdata.bondOrientation U D order.toFinset hdetachedSet

end Boltzmann.Molecule.MoleculeData
