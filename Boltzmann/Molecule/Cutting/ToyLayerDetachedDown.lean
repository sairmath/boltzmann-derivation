module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentDown
public import Boltzmann.Molecule.Cutting.ToyLayerDetachedCount

/-!
# A family of actual DOWN executions on detached original components

The index is the supplied finite set of original lower-layer components.
For each index, the free piece uses the original native temporal-layer atom
naming. Choosing the already proved complete component executions preserves
all their actual states and cuts. Their Four counts are first proved equal
to one individually, then summed and bounded by the original upper crossing
count.

This is a dependent family of executions on the initial components cut
free. It is not a single chronological execution of the whole macro cutting
procedure; identifying such a procedure still requires transport of every
original port state, without resetting previously created fixed ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Detached original lower components admit actual complete component DOWN
executions, with elementary nonempty outputs and exactly one Four each.
Their total recorded Four count is the cardinality of the supplied component
set and is at most the original upper crossing count. -/
theorem toy_detached_lower_components_down_family (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (hfull : data.incidence.IsFull) (h104 : data.incidence.NoTwoOvSegments)
    (hclauses : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val)
    (components : Finset (data.LayerComponent lower))
    (hdetached : ∀ c ∈ components,
      ∀ a ∈ data.incidence.toyBondComponentAtoms (data.layers.atomsAt lower) c,
      ∀ b ∈ data.layers.toyUpperAtoms lower upper, ¬ data.incidence.BondAdjacent a b) :
    let F := (data.layerCutMoleculeData hdata lower).incidence
    let A := fun c : ↥components => Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity lower).symm atom).1 ∈
        data.incidence.toyBondComponentAtoms (data.layers.atomsAt lower) c.val
    let G := fun c : ↥components => F.toyFreePiece (A c)
    ∃ (steps : ∀ c : ↥components,
        List ((G c).toyReverse.UpState × Finset (G c).Atom))
      (fin : ∀ c : ↥components, (G c).toyReverse.UpState),
      (∀ c : ↥components,
        (G c).ToyDownRun (G c).toyReverse.initialUpState (steps c) (fin c) ∧
        (fin c).remaining = ∅ ∧
        (∀ entry ∈ steps c, entry.2.Nonempty →
          (G c).PieceIsElementary entry.1.remaining entry.2) ∧
        (G c).toyReverse.toyUpCount (G c).PieceIsFour (steps c) = 1) ∧
      (∑ c : ↥components,
        (G c).toyReverse.toyUpCount (G c).PieceIsFour (steps c)) = components.card ∧
      components.card ≤ data.layers.toyCrossingCount upper := by
  classical
  let F := (data.layerCutMoleculeData hdata lower).incidence
  let A := fun c : ↥components => Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity lower).symm atom).1 ∈
      data.incidence.toyBondComponentAtoms (data.layers.atomsAt lower) c.val
  let G := fun c : ↥components => F.toyFreePiece (A c)
  have hex (c : ↥components) :
      ∃ (steps : List ((G c).toyReverse.UpState × Finset (G c).Atom))
        (fin : (G c).toyReverse.UpState),
        (G c).ToyDownRun (G c).toyReverse.initialUpState steps fin ∧
        fin.remaining = ∅ ∧
        (∀ entry ∈ steps, entry.2.Nonempty →
          (G c).PieceIsElementary entry.1.remaining entry.2) ∧
        (G c).toyReverse.toyUpCount (G c).PieceIsFour steps = 1 :=
    data.toy_layerComponent_down_exists hdata hC hfull h104 lower c.val
  choose steps fin hrun hfin helementary hfour using hex
  refine ⟨steps, fin, fun c => ⟨hrun c, hfin c, helementary c, hfour c⟩, ?_,
    data.toy_detached_lower_components_card_le_crossingCount hdata hclauses
      lower upper horder components hdetached⟩
  calc
    (∑ c : ↥components, (G c).toyReverse.toyUpCount (G c).PieceIsFour (steps c)) =
        ∑ _c : ↥components, (1 : ℕ) := Finset.sum_congr rfl fun c _ => hfour c
    _ = components.card := by simp

end
end Boltzmann.Molecule.MoleculeData
