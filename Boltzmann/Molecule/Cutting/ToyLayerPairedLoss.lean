module

public import Boltzmann.Molecule.Cutting.ToyLayerCrossingLoss
public import Boltzmann.Molecule.Cutting.ToyLayerPairedSubcarrier
public import Boltzmann.Molecule.Cutting.ToyLayerRoots

/-!
# The precise incidence loss on the original counted-line carrier

Every original counted crossing is mapped either to a genuine paired
cross bond or to an original counted line lacking an upper atom, with a
tag recording one of the two possible losses. This quantifies the missing
entry/exit incidence without replacing the exact bound of Proposition
11.24 by a weaker statement. The latter remains a separate source claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- An actual injection from the unchanged original counted-line carrier.
The second summand records only actual missing upper-atom identities,
each with two distinct loss tags. No line coverage or count is assumed. -/
theorem toyCountedCrossings_paired_or_missing_embedding (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest) :
    Nonempty
      (↥(data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper)
          (data.linesCrossingAt previous)) ↪
        (↥(data.toyPairedCrossBonds orientation lower upper) ⊕
          (↥((data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper)
            (data.linesCrossingAt previous)).filter fun line =>
              ¬ ∃ atom ∈ data.toyUpperAtoms lower upper, M.AtomOnLine atom line) × Fin 2))) := by
  classical
  let R := data.linesCrossingAt previous
  let Q := data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) R
  let G := R.filter fun line => ∃ atom ∈ data.toyUpperAtoms lower upper, M.AtomOnLine atom line
  have hG : G ⊆ R := Finset.filter_subset _ _
  have hcoverage : ∀ line ∈ G,
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line := by
    intro line hline
    obtain ⟨atom, ha, honline⟩ := (Finset.mem_filter.mp hline).2
    exact ⟨⟨atom, ha⟩, honline⟩
  have hmissing : Q \ G = Q.filter (fun line =>
      ¬ ∃ atom ∈ data.toyUpperAtoms lower upper, M.AtomOnLine atom line) := by
    ext line
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨h.1, fun hupper => h.2 ?_⟩
      exact Finset.mem_filter.mpr
        ⟨((data.mem_toyConnectedCrossings orientation _ _ _).mp h.1).1, hupper⟩
    · intro h
      exact ⟨h.1, fun hg => h.2 (Finset.mem_filter.mp hg).2⟩
  obtain ⟨pruning⟩ := data.toyConnectedCrossings_pruning_embedding
    hdata hpath orientation lower upper R G hG
  change ↥Q ↪ (↥(data.toyConnectedCrossings orientation
    (data.toyConnectionAtoms lower upper) G) ⊕ (↥(Q \ G) × Fin 2)) at pruning
  rw [hmissing] at pruning
  let paired := data.toyPairedSubcarrierEmbedding hdata hpath orientation
    lower previous upper horder hzero hDforest G hG hcoverage
  exact ⟨pruning.trans (paired.sumMap (Function.Embedding.refl _))⟩

/-- A proved incidence-deficit estimate on the original rho-double-prime
carrier. The error is the count of actual missing upper atoms, paid at
most twice by the preceding pointwise injection. -/
theorem toyConnectionCount_le_paired_add_twice_missing (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest) :
    data.toyConnectionCount orientation previous upper lower ≤
      (data.toyPairedCrossBonds orientation lower upper).card +
        2 * ((data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper)
          (data.linesCrossingAt previous)).filter fun line =>
            ¬ ∃ atom ∈ data.toyUpperAtoms lower upper, M.AtomOnLine atom line).card := by
  obtain ⟨embedding⟩ := data.toyCountedCrossings_paired_or_missing_embedding
    hdata hpath orientation lower previous upper horder hzero hDforest
  simpa only [toyConnectionCount, Fintype.card_coe, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using
      Fintype.card_le_of_injective embedding embedding.injective

end
end Boltzmann.Molecule.LayerData

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Clause B transports the two loss tags to original upper root lines.
This bound has an explicit error term; it is not the literal final bullet
of Proposition 11.24, which would require removing that error. -/
theorem toyConnectionCount_le_paired_add_twice_upperCrossing
    (data : MoleculeData) (hdata : data.WellFormed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.layers.bounds)
    (hclause : data.Definition320ClauseBAt hdata upper)
    (hprevious : previous.1 + 1 = upper.1) (horder : lower.1 < upper.1)
    (hzero : data.layers.toyExceptionalComponents orientation (data.layers.toyMiddleAtoms lower upper)
      (data.layers.linesCrossingAt previous) = ∅)
    (hDforest : (data.incidence.inducedBondMultigraph orientation (data.layers.atomsAt lower)).IsForest) :
    data.layers.toyConnectionCount orientation previous upper lower ≤
      (data.layers.toyPairedCrossBonds orientation lower upper).card +
        2 * data.layers.toyCrossingCount upper := by
  have hcount := data.layers.toyConnectionCount_le_paired_add_twice_missing
    hdata.layerWellFormed hdata.linePathWellFormed orientation
    lower previous upper horder hzero hDforest
  have hmissing := data.toy_counted_without_upper_atom_card_le_crossingCount
    hdata hclause orientation hprevious horder
  exact hcount.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hmissing) _)

end
end Boltzmann.Molecule.MoleculeData
