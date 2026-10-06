module

public import Boltzmann.Molecule.Definition93OutgoingOMixedBottomChart
public import Boltzmann.Molecule.Definition93OrientedTwoAtomSchedule
public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates

/-!
# Original mixed-fixed outgoing normalization from literal carriers

Locked arXiv:2408.07818v3, Definition 7.3(4)
and Proposition 9.3(1), printed pages 64 and 78--79.

The original fixed ends are F.bottom0 and G.top1; no flag is retagged.
The flag-independent three-bottom classification, followed by the existing
bottom/top-slot edge equivalence, gives seven original edges. The two
fixed labels are distinct because an actual bottom end cannot be a top
slot. Removing precisely those original labels leaves five stars, while
the exhaustive atom carrier has size two. Thus the integer exponent in
(7.6) is exactly minus the existing natural dimension offset d-1.

The resulting power identity holds for every real epsilon, including
zero, and every natural dimension. Neither an O-kind assumption, the
selected F top slot, a schedule, nor a source or contact identity is
needed for this scalar normalization. No cardinality is supplied as a
premise, and no broader molecule enumeration or physical claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedNormalization

open Classical OutgoingOMixedBottomChart

noncomputable section

private theorem bottom_edges_ne_of_atoms_ne
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (first second : Fin 2) :
    (presentations F).bottomEdgeAtSlot first ≠
      (presentations G).bottomEdgeAtSlot second := by
  intro same
  have firstPort := (data.incidence.mem_bottomPortsAt F _).mp
    ((presentations F).bottomPortAtSlot_mem first)
  have secondPort := (data.incidence.mem_bottomPortsAt G _).mp
    ((presentations G).bottomPortAtSlot_mem second)
  have ports := wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
    same firstPort.2 secondPort.2
  exact different (firstPort.1.symm.trans
    ((congrArg data.incidence.portAtom ports).trans secondPort.1))

private theorem starEdges_card
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    data.incidence.starEdges.card = 5 := by
  have bottomShape := bottom_end_iff data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty
  have firstBottom (slot : Fin 2) :
      data.incidence.IsBottomEnd ((presentations F).bottomEdgeAtSlot slot) := by
    apply (bottomShape _).mpr
    fin_cases slot
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  let named : (Fin 2 ⊕ Unit) → data.incidence.BottomEnd := fun address =>
    match address with
    | .inl slot => ⟨(presentations F).bottomEdgeAtSlot slot, firstBottom slot⟩
    | .inr _ => ⟨(presentations G).bottomEdgeAtSlot 1,
        (bottomShape _).mpr (Or.inr (Or.inr rfl))⟩
  let bottomEquiv : (Fin 2 ⊕ Unit) ≃ data.incidence.BottomEnd :=
    Equiv.ofBijective named ⟨by
      intro first second equal
      have underlying := congrArg Subtype.val equal
      cases first with
      | inl first =>
          cases second with
          | inl second =>
              exact congrArg Sum.inl
                ((presentations F).bottomEdgeAtSlot_injective
                  wellFormed.linePathWellFormed underlying)
          | inr second =>
              exact False.elim (bottom_edges_ne_of_atoms_ne data wellFormed F G
                different presentations first 1 underlying)
      | inr first =>
          cases second with
          | inl second =>
              exact False.elim (bottom_edges_ne_of_atoms_ne data wellFormed F G
                different presentations second 1 underlying.symm)
          | inr second =>
              cases first
              cases second
              rfl, by
      intro edge
      rcases (bottomShape edge.val).mp edge.property with first | second | last
      · exact ⟨Sum.inl 0, Subtype.ext first.symm⟩
      · exact ⟨Sum.inl 1, Subtype.ext second.symm⟩
      · exact ⟨Sum.inr (), Subtype.ext last.symm⟩⟩
  have bottoms : Nat.card data.incidence.BottomEnd = 3 := by
    rw [← Nat.card_congr bottomEquiv, Nat.card_sum, Nat.card_fin]
    simp only [Nat.card_eq_fintype_card, Fintype.card_unit]
  have two := OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have atoms : Nat.card data.incidence.Atom = 2 := by
    rw [Nat.card_eq_fintype_card]
    simpa only [Identity.card] using two
  have edges : Fintype.card data.incidence.Edge = 7 := by
    rw [← Nat.card_eq_fintype_card,
      ← Nat.card_congr (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
        wellFormed.linePathWellFormed presentations),
      Nat.card_sum, Nat.card_prod, Nat.card_fin, bottoms, atoms]
  have fixedDistinct : (presentations F).bottomEdgeAtSlot 0 ≠
      (presentations G).topEdgeAtSlot 1 := by
    intro same
    exact (presentations G).not_isBottomEnd_topEdgeAtSlot
      wellFormed.linePathWellFormed 1 (same ▸ firstBottom 0)
  have stars : data.incidence.starEdges =
      ((Finset.univ.erase ((presentations F).bottomEdgeAtSlot 0)).erase
        ((presentations G).topEdgeAtSlot 1)) := by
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
  have lastMember : (presentations G).topEdgeAtSlot 1 ∈
      (Finset.univ.erase ((presentations F).bottomEdgeAtSlot 0)) :=
    Finset.mem_erase.mpr ⟨Ne.symm fixedDistinct, Finset.mem_univ _⟩
  rw [stars, Finset.card_erase_of_mem lastMember,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, edges]

/-- The original mixed F.bottom0/G.top1 factor is the inverse surface
radius power. Literal counts are derived without changing either fixed end;
the identity retains all real radii and natural dimensions. -/
theorem associatedEpsilonFactor_eq_inv_pow
    (d : ℕ) (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d data.incidence epsilon =
      (epsilon ^ (d - 1))⁻¹ := by
  have stars := starEdges_card data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
  have atoms : data.incidence.atomNumber = 2 :=
    data.incidence.atomNumber_eq_atomCount.trans
      (OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive)
  simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
    stars, atoms]
  norm_num only
  simp only [mul_one, zpow_neg, zpow_natCast]

end

end Boltzmann.Molecule.OutgoingOMixedNormalization
