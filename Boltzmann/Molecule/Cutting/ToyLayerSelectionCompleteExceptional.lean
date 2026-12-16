module

public import Boltzmann.Molecule.Cutting.ToyLayerSelectionCompleteStructure

/-!
# The exceptional-component bound at the actual lower successor

The successor can equal the selected upper layer. That endpoint is handled
by the literal empty slab, rather than by applying a maximum theorem outside
its allowed domain. Crossing and component carriers remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace LayerData

/-- A reversed or empty half-open slab contains no original atom. -/
theorem toyConnectionAtoms_eq_empty_of_le {M : RawIncidence} (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (horder : upper.1 ≤ lower.1) :
    data.toyConnectionAtoms lower upper = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro atom hm
  have h := (data.mem_toyConnectionAtoms lower upper atom).mp hm
  omega

/-- In an empty slab no crossing can meet an actual component. -/
theorem toyConnectionCount_eq_zero_of_le {M : RawIncidence} (data : LayerData M)
    (orientation : M.BondOrientationWellFormed)
    (previous upper lower : AtomLayer data.bounds) (horder : upper.1 ≤ lower.1) :
    data.toyConnectionCount orientation previous upper lower = 0 := by
  classical
  unfold toyConnectionCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro line hm
  obtain ⟨_, component, ⟨atom, _, _⟩, _⟩ :=
    (data.mem_toyConnectedCrossings orientation _ _ line).mp hm
  have ha := (data.mem_toyConnectionAtoms lower upper atom.1).mp atom.2
  omega

end LayerData

namespace MoleculeData

/-- The exact `#exceptional ≤ v*_(lower+1)` of Definition 11.23(3),
from the source clause B and the actual successor atom identity. -/
theorem toy_exceptional_card_le_successor_connectionCount
    (data : MoleculeData) (hdata : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (orientation : data.incidence.BondOrientationWellFormed)
    (lower next previous upper : AtomLayer data.layers.bounds)
    (hnext : next.1 = lower.1 + 1) (hprevious : previous.1 + 1 = upper.1) :
    (data.layers.toyExceptionalComponents orientation
      (data.layers.toyMiddleAtoms lower upper) (data.layers.linesCrossingAt previous)).card ≤
      data.layers.toyConnectionCount orientation previous upper next := by
  unfold LayerData.toyConnectionCount
  rw [data.layers.toyConnectionAtoms_successor_eq_middle lower next upper hnext]
  exact data.toyMiddle_exceptional_card_le_connectedCrossings hdata hB orientation
    lower previous upper hprevious

/-- With a positive original crossing count, the actual second maximum
makes the exceptional family smaller by `C'`, including the empty-middle
endpoint. The candidate proof is later supplied by the source bottom identity. -/
theorem toy_exceptional_gap_at_chosen_lower
    (data : MoleculeData) (hdata : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt hdata layer)
    (orientation : data.incidence.BondOrientationWellFormed)
    (previous upper : AtomLayer data.layers.bounds)
    (hprevious : previous.1 + 1 = upper.1)
    (hcross : 0 < data.layers.toyCrossingCount previous)
    {C' : ℝ} (hC' : 1 ≤ C')
    (hne : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
      (data.layers.toyConnectionCount orientation previous upper) C'
      (data.layers.toyCrossingCount previous)).Nonempty) :
    let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
      (data.layers.toyConnectionCount orientation previous upper) C'
      (data.layers.toyCrossingCount previous) hne
    C' * (data.layers.toyExceptionalComponents orientation
      (data.layers.toyMiddleAtoms lower upper) (data.layers.linesCrossingAt previous)).card <
      data.layers.toyConnectionCount orientation previous upper lower := by
  dsimp only
  let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
    (data.layers.toyConnectionCount orientation previous upper) C'
    (data.layers.toyCrossingCount previous) hne
  have hlower : lower.1 < upper.1 := (ToyLayerSelection.mem_belowUpper _ _).mp
    (ToyLayerSelection.choose_mem_allowed _ _ _ _ hne)
  let next : AtomLayer data.layers.bounds := ⟨lower.1 + 1, Finset.mem_Icc.mpr
    ⟨(AtomLayer.lower_le lower).trans (Nat.le_succ _),
      (Nat.succ_le_of_lt hlower).trans (AtomLayer.le_upper upper)⟩⟩
  have hnext : next.1 = lower.1 + 1 := rfl
  have hnextUpper : next.1 ≤ upper.1 := Nat.succ_le_of_lt hlower
  have hbound := data.toy_exceptional_card_le_successor_connectionCount hdata hB
    orientation lower next previous upper hnext hprevious
  have hweighted : C' * (data.layers.toyExceptionalComponents orientation
      (data.layers.toyMiddleAtoms lower upper) (data.layers.linesCrossingAt previous)).card ≤
      C' * data.layers.toyConnectionCount orientation previous upper next :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hbound) (le_trans zero_le_one hC')
  apply hweighted.trans_lt
  rcases lt_or_eq_of_le hnextUpper with hlt | heq
  · exact ToyLayerSelection.above_choose_gap _ _ hC' hne
      ((ToyLayerSelection.mem_belowUpper upper next).mpr hlt)
      (by change lower.1 < next.1; rw [hnext]; omega)
  · rw [data.layers.toyConnectionCount_eq_zero_of_le orientation previous upper next
      (Nat.le_of_eq heq.symm), Nat.cast_zero, mul_zero]
    have hthreshold := ToyLayerSelection.choose_threshold (ToyLayerSelection.belowUpper upper)
      (data.layers.toyConnectionCount orientation previous upper) C'
      (data.layers.toyCrossingCount previous) hne
    have hpos : 0 < data.layers.toyConnectionCount orientation previous upper lower := by
      by_contra hn
      have hz : data.layers.toyConnectionCount orientation previous upper lower = 0 := by omega
      change (data.layers.toyCrossingCount previous : ℝ) ≤
        C' ^ lower.1 * data.layers.toyConnectionCount orientation previous upper lower at hthreshold
      rw [hz, Nat.cast_zero, mul_zero] at hthreshold
      have hp : (0 : ℝ) < data.layers.toyCrossingCount previous := by exact_mod_cast hcross
      linarith
    exact_mod_cast hpos

end MoleculeData

end
end Boltzmann.Molecule
