module

public import Boltzmann.Molecule.Cutting.ToyLayerSelectionComplete
public import Boltzmann.Molecule.Cutting.ToyLayerBottomIdentity

/-!
# The second actual maximum and the ordered constants in Section 11.6

The finite arithmetic assembly retains the dependence of the connection
carrier on the already selected upper predecessor and upper layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace LayerData

private theorem toy_lower_selection {M : RawIncidence} (data : LayerData M)
    (orientation : M.BondOrientationWellFormed) (previous upper : AtomLayer data.bounds)
    (hprevious : previous.1 + 1 = upper.1) {C' : ℝ} (hC' : 1 ≤ C')
    (hbottom : data.toyConnectionCount orientation previous upper data.bounds.bottom =
      data.toyCrossingCount previous) :
    ∃ hne : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
        (data.toyConnectionCount orientation previous upper) C'
        (data.toyCrossingCount previous)).Nonempty,
      let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
        (data.toyConnectionCount orientation previous upper) C'
        (data.toyCrossingCount previous) hne
      lower.1 < upper.1 ∧
        data.toyConnectionCount orientation previous upper lower ≤ data.toyCrossingCount previous ∧
        (data.toyCrossingCount previous : ℝ) ≤ C' ^ lower.1 *
          data.toyConnectionCount orientation previous upper lower ∧
        (data.toyCrossingCount previous : ℝ) ≤ C' ^ data.bounds.ellHi *
          data.toyConnectionCount orientation previous upper lower ∧
        (∀ layer : AtomLayer data.bounds, lower.1 < layer.1 → layer.1 < upper.1 →
          C' * data.toyConnectionCount orientation previous upper layer <
            data.toyConnectionCount orientation previous upper lower) := by
  have hupper : data.bounds.ellLo < upper.1 := by
    have hlo := AtomLayer.lower_le previous
    omega
  have hne : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
      (data.toyConnectionCount orientation previous upper) C'
      (data.toyCrossingCount previous)).Nonempty := by
    rw [← hbottom]
    exact ToyLayerSelection.lower_candidates_nonempty upper
      (data.toyConnectionCount orientation previous upper) hC' hupper
  refine ⟨hne, (ToyLayerSelection.mem_belowUpper _ _).mp
    (ToyLayerSelection.choose_mem_allowed _ _ _ _ hne),
    data.toyConnectionCount_le_crossingCount orientation previous upper _,
    ToyLayerSelection.choose_threshold _ _ _ _ hne,
    ToyLayerSelection.rho_le_global_factor_choose _ _ hC' hne, ?_⟩
  intro layer habove hbelow
  exact ToyLayerSelection.above_choose_gap _ _ hC' hne
    ((ToyLayerSelection.mem_belowUpper upper layer).mpr hbelow) habove

end LayerData

namespace ToyLayerSelection

/-- The source order `C` much larger than `(C')^ellHi`, quantified by any
requested factor `K`: choosing `K * (C')^ellHi ≤ C` makes the top crossing
smaller than the selected lower connection count by that exact factor. -/
theorem two_stage_separation_factor {M : RawIncidence} (data : LayerData M)
    {C C' rho K : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C')
    (hupperNonempty : (candidates Finset.univ data.toyCrossingCount C rho).Nonempty)
    (htop : C ^ data.bounds.ellHi * data.toyCrossingCount data.bounds.top < rho)
    (connectionCount : AtomLayer data.bounds → ℕ)
    (hlowerNonempty : (candidates
      (belowUpper (upperSuccessor data C rho hupperNonempty htop))
      connectionCount C'
      (data.toyCrossingCount (choose Finset.univ data.toyCrossingCount C rho hupperNonempty))).Nonempty)
    (hfactor : K * C' ^ data.bounds.ellHi ≤ C) :
    K * data.toyCrossingCount (upperSuccessor data C rho hupperNonempty htop) <
      connectionCount (choose (belowUpper (upperSuccessor data C rho hupperNonempty htop))
        connectionCount C'
        (data.toyCrossingCount (choose Finset.univ data.toyCrossingCount C rho hupperNonempty))
        hlowerNonempty) := by
  have hseparation := two_stage_separation data hC hC' hupperNonempty htop
    connectionCount hlowerNonempty
  have hweighted := mul_le_mul_of_nonneg_right hfactor
    (Nat.cast_nonneg (data.toyCrossingCount (upperSuccessor data C rho hupperNonempty htop)))
  have hstrict : C' ^ data.bounds.ellHi *
      (K * data.toyCrossingCount (upperSuccessor data C rho hupperNonempty htop)) <
      C' ^ data.bounds.ellHi *
        connectionCount (choose (belowUpper (upperSuccessor data C rho hupperNonempty htop))
          connectionCount C'
          (data.toyCrossingCount (choose Finset.univ data.toyCrossingCount C rho hupperNonempty))
          hlowerNonempty) := by
    calc
      _ = (K * C' ^ data.bounds.ellHi) *
          data.toyCrossingCount (upperSuccessor data C rho hupperNonempty htop) := by ring
      _ ≤ C * data.toyCrossingCount (upperSuccessor data C rho hupperNonempty htop) := hweighted
      _ < _ := hseparation
  exact (mul_lt_mul_iff_right₀ (pow_pos (lt_of_lt_of_le zero_lt_one hC') _)).mp hstrict

end ToyLayerSelection

namespace LabeledMolecule

/-- The second candidate set is nonempty from the exact source clauses
strictly below the given upper boundary and the canonical empty H0 support. -/
theorem toy_lower_candidates_nonempty_from_below_clauses (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅)
    (previous upper : AtomLayer M.data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    (hB : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < upper.1 →
      M.data.Definition320ClauseBAt M.wellFormed layer)
    (hD : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < upper.1 →
      M.data.Definition320ClauseDAt M.wellFormed layer)
    {C' : ℝ} (hC' : 1 ≤ C') :
    (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous)).Nonempty := by
  have hbottom := M.data.toyConnectionCount_bottom_eq_of_below_clauses M.wellFormed
    M.wellFormed.bondOrientation previous upper hprevious hB hD
    (M.toy_no_initialLink_of_empty hH0)
  rw [← hbottom]
  apply ToyLayerSelection.lower_candidates_nonempty upper _ hC'
  have hlo := AtomLayer.lower_le previous
  omega

/-- Whole-family version of the source second-candidate theorem. -/
theorem toy_lower_candidates_nonempty_from_source (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅)
    (hB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (hD : ∀ layer, M.data.Definition320ClauseDAt M.wellFormed layer)
    (previous upper : AtomLayer M.data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    {C' : ℝ} (hC' : 1 ≤ C') :
    (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous)).Nonempty :=
  M.toy_lower_candidates_nonempty_from_below_clauses hH0 previous upper hprevious
    (fun layer _ => hB layer) (fun layer _ => hD layer) hC'

/-- Equation (11.19) and the second maximum of (11.20), now supplied entirely
by original source clauses and H0. The connection carrier depends on the
previously chosen upper predecessor and upper layer in exactly that order. -/
theorem toy_equation1119_from_source (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅)
    (hB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (hD : ∀ layer, M.data.Definition320ClauseDAt M.wellFormed layer)
    (previous upper : AtomLayer M.data.layers.bounds) (hprevious : previous.1 + 1 = upper.1)
    {C' : ℝ} (hC' : 1 ≤ C') :
    let hne := M.toy_lower_candidates_nonempty_from_source hH0 hB hD previous upper hprevious hC'
    let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous) hne
    lower.1 < upper.1 ∧
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ≤
        M.data.layers.toyCrossingCount previous ∧
      (M.data.layers.toyCrossingCount previous : ℝ) ≤ C' ^ lower.1 *
        M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
      (M.data.layers.toyCrossingCount previous : ℝ) ≤ C' ^ M.data.layers.bounds.ellHi *
        M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
      (∀ layer : AtomLayer M.data.layers.bounds, lower.1 < layer.1 → layer.1 < upper.1 →
        C' * M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper layer <
          M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower) := by
  obtain ⟨hne, hproperties⟩ := M.data.layers.toy_lower_selection M.wellFormed.bondOrientation
    previous upper hprevious hC'
    (M.data.toyConnectionCount_bottom_eq_of_clauses M.wellFormed hB hD
      (M.toy_no_initialLink_of_empty hH0) M.wellFormed.bondOrientation previous upper hprevious)
  exact hproperties

end LabeledMolecule

end
end Boltzmann.Molecule
