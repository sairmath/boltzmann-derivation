module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomSchedule
public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Literal serial opposed C/C normalization



Locked arXiv:2408.07818v3, Definition 7.3(4), printed64--65, and
P9.3(2) Case1 (9.30)--(9.34), printed79--80.
The ORIGINAL fixed edges are F.top0 and G.bottom0. Existing exact
incidence identities derive seven edges and five stars; no fixed flag
or presentation is retagged. This scalar identity preserves the no-empty
condition and the unique bond, but needs no atom-kind or bond-location
premise. It does not construct physical fibers or a counting algorithm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCNormalization

open Classical
open scoped ENNReal

noncomputable section

/-- The literal mixed fixed ends give the original inverse radius factor;
all atom, edge and star counts are derived from the original incidence. -/
theorem associatedEpsilonFactor_eq_inv_pow
    (d : ℕ) (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d data.incidence epsilon =
      (epsilon ^ (d - 1))⁻¹ := by
  have two := OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have bond_set : data.incidence.bondEdges = {bond} := by
    ext edge
    simp only [data.incidence.mem_bondEdges, Finset.mem_singleton]
    exact ⟨uniqueBond edge, fun equal => equal.symm ▸ bondForm⟩
  have empty_set : data.incidence.emptyEndEdges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge member
    exact noEmpty edge ((data.incidence.mem_emptyEndEdges edge).mp member)
  have edge_count := data.incidence.card_edge_eq_two_mul_card_atom_add_card_line
    wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts
  have bond_count := data.incidence.card_bondEdges_add_card_line
    wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts
  have atoms : Fintype.card data.incidence.Atom = 2 := by
    simpa only [Identity.card] using two
  rw [bond_set, Finset.card_singleton, empty_set, Finset.card_empty, atoms] at bond_count
  have edges : Fintype.card data.incidence.Edge = 7 := by
    rw [atoms] at edge_count
    omega
  have distinct : (presentations F).topEdgeAtSlot 0 ≠
      (presentations G).bottomEdgeAtSlot 0 := by
    intro same
    have fixed : (presentations F).topEdgeAtSlot 0 ∈ data.incidence.fixedEndEdges :=
      (fixed_shape _).mpr (Or.inl rfl)
    have form := (data.incidence.mem_fixedEndEdges _).mp fixed
    have endMember := (data.incidence.mem_endEdges _).mpr (Or.inr (Or.inl form))
    have top : data.incidence.IsTopEnd ((presentations F).topEdgeAtSlot 0) := by
      exact (data.incidence.isTopEnd_iff _).mpr
        ⟨endMember, Or.inr ⟨(presentations F).topPortAtSlot 0,
          (data.incidence.mem_portsOfEdge _ _).mpr rfl,
          ((data.incidence.mem_topPortsAt F _).mp
            ((presentations F).topPortAtSlot_mem 0)).2⟩⟩
    have nonempty : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) ≠
        .emptyEnd := by
      rw [form]
      simp
    have incidence := (presentations G).bottomEdgeAtSlot_incidence (0 : Fin 2)
    rw [← same] at incidence
    exact wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
      top nonempty G incidence
  have stars : data.incidence.starEdges =
      ((Finset.univ.erase ((presentations F).topEdgeAtSlot 0)).erase
        ((presentations G).bottomEdgeAtSlot 0)) := by
    ext edge
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro star
      constructor
      · intro last
        exact ((data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mpr
          ((fixed_shape edge).mpr (Or.inr last))) star
      · intro first
        exact ((data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mpr
          ((fixed_shape edge).mpr (Or.inl first))) star
    · rintro ⟨notLast, notFirst⟩
      by_contra notStar
      rcases (fixed_shape edge).mp
          ((data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp notStar) with
        first | last
      · exact notFirst first
      · exact notLast last
  have lastMember : (presentations G).bottomEdgeAtSlot 0 ∈
      Finset.univ.erase ((presentations F).topEdgeAtSlot 0) :=
    Finset.mem_erase.mpr ⟨Ne.symm distinct, Finset.mem_univ _⟩
  have five : data.incidence.starEdges.card = 5 := by
    rw [stars, Finset.card_erase_of_mem lastMember,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, edges]
  have atomNumber : data.incidence.atomNumber = 2 :=
    data.incidence.atomNumber_eq_atomCount.trans two
  simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
    five, atomNumber]
  norm_num only
  simp only [mul_one, zpow_neg, zpow_natCast]

/-- The original inverse radius normalization cancels exactly one of the
two surface factors, even if the remaining nonnegative profile is infinite. -/
theorem associatedEpsilonFactor_mul_two_surface_factors
    (d : ℕ) (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    {epsilon : ℝ} (he : 0 < epsilon) (I : ℝ≥0∞) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) * I) =
        ENNReal.ofReal (epsilon ^ (d - 1)) * I := by
  have normalization := associatedEpsilonFactor_eq_inv_pow d data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond fixed_shape noEmpty epsilon
  have cancel : ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
      ENNReal.ofReal (epsilon ^ (d - 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg he.le _)),
      inv_mul_cancel₀ (pow_ne_zero _ he.ne'), ENNReal.ofReal_one]
  rw [normalization, ← mul_assoc, ← mul_assoc, cancel, one_mul]

end

end Boltzmann.Molecule.OpposedCCNormalization
