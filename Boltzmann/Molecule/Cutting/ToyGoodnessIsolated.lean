module

public import Boltzmann.Molecule.Cutting.ToyGoodness
public import Boltzmann.Molecule.Cutting.ToyLayerChainFixture

/-!
# Goodness does not inspect an isolated atom's coordinates

An actual `{33}` free piece contains two ov-adjacent atoms. Consequently
an atom with no ov-neighbor occurs in none of these pieces, regardless of
the current surviving set or the order of preceding cuts. Definition 9.4's
fixed end witnesses and support-wide alternatives therefore inspect only
the times and incident edge phases at other atoms.

The support transfer below retains those same witnesses while allowing
arbitrary changes of the isolated coordinates. It applies to entire sets
of readers, not just singleton restrictions. It does not assert that an
input function has a particular support, construct regular collision data,
or establish goodness of a previously unproved core support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem pieceBondBetween_ovAdjacent {S A : Finset M.Atom}
    {m n : M.Atom} (h : M.PieceBondBetween S A m n) : M.OvAdjacent m n := by
  obtain ⟨p, _, hp, _, _, _, hsees, _⟩ := h
  cases hside : M.portSide p with
  | bottom =>
      exact Or.inl (by
        simpa only [hp] using M.ovParent_of_seesAtom_bottom hside hsees)
  | top =>
      exact Or.inr (by
        simpa only [hp] using M.ovParent_of_seesAtom_top hside hsees)

/-- An atom isolated in the existing ov-adjacency relation belongs to no
actual `{33}` piece, for any current state and any free-cut carrier. -/
theorem toy_not_mem_pieceIsThirtyThree_of_ovIsolated
    (b : M.Atom) (hisolated : ∀ a, ¬ M.OvAdjacent b a)
    {S A : Finset M.Atom} (hshape : M.PieceIsThirtyThree S A) : b ∉ A := by
  classical
  obtain ⟨m, n, _, hA, hbond, _, _⟩ := hshape
  have hadj := pieceBondBetween_ovAdjacent hbond
  rw [hA, Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl)
  · exact hisolated n hadj
  · exact hisolated m hadj.symm

private theorem goodThirtyThreeA_transfer_away
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support expanded : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom} (b : M.Atom) (havoid : b ∉ A)
    (hmatch : ∀ z ∈ expanded, ∃ w ∈ support,
      (∀ a, a ≠ b → z.2 a = w.2 a) ∧
      (∀ p, M.portAtom p ≠ b → z.1 (M.portEdge p) = w.1 (M.portEdge p)))
    (hgood : M.ToyGoodThirtyThreeA layers d epsilon support S A) :
    M.ToyGoodThirtyThreeA layers d epsilon expanded S A := by
  classical
  obtain ⟨hshape, m, n, hmn, hA, p, q, hp, hq, hgood⟩ := hgood
  have outside (a : M.Atom) (ha : a ∈ A) : a ≠ b := by
    intro hab
    exact havoid (hab ▸ ha)
  have hm : m ≠ b := outside m (by rw [hA]; simp)
  have hn : n ≠ b := outside n (by rw [hA]; simp)
  have hpa : M.portAtom p ≠ b := by
    rw [((M.mem_fixedPiecePortsAt S A m p).mp hp).1]
    exact hm
  have hqa : M.portAtom q ≠ b := by
    rw [((M.mem_fixedPiecePortsAt S A n q).mp hq).1]
    exact hn
  refine ⟨hshape, m, n, hmn, hA, p, q, hp, hq, ?_⟩
  rcases hgood with hx | hv | ht | hl
  · left
    intro z hz
    obtain ⟨w, hw, _, hphase⟩ := hmatch z hz
    rw [hphase p hpa, hphase q hqa]
    exact hx w hw
  · right; left
    intro z hz
    obtain ⟨w, hw, _, hphase⟩ := hmatch z hz
    rw [hphase p hpa, hphase q hqa]
    exact hv w hw
  · right; right; left
    intro z hz
    obtain ⟨w, hw, htime, _⟩ := hmatch z hz
    rw [htime m hm, htime n hn]
    exact ht w hw
  · exact Or.inr (Or.inr (Or.inr hl))

private theorem goodThirtyThreeB_transfer_away
    {d : ℕ} {epsilon : ℝ}
    {support expanded : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom} (b : M.Atom) (havoid : b ∉ A)
    (hmatch : ∀ z ∈ expanded, ∃ w ∈ support,
      (∀ a, a ≠ b → z.2 a = w.2 a) ∧
      (∀ p, M.portAtom p ≠ b → z.1 (M.portEdge p) = w.1 (M.portEdge p)))
    (hgood : M.ToyGoodThirtyThreeB d epsilon support S A) :
    M.ToyGoodThirtyThreeB d epsilon expanded S A := by
  classical
  obtain ⟨hshape, m, n, hmn, hA, hmC, hnC, a, ha, p, q,
    hp, hq, hpq, hpe, hqe, hv, ht⟩ := hgood
  have outside (c : M.Atom) (hc : c ∈ A) : c ≠ b := by
    intro hcb
    exact havoid (hcb ▸ hc)
  have hm : m ≠ b := outside m (by rw [hA]; simp)
  have hn : n ≠ b := outside n (by rw [hA]; simp)
  have hpa : M.portAtom p ≠ b := by rw [hp]; exact outside a ha
  have hqa : M.portAtom q ≠ b := by rw [hq]; exact outside a ha
  refine ⟨hshape, m, n, hmn, hA, hmC, hnC, a, ha, p, q,
    hp, hq, hpq, hpe, hqe, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, _, hphase⟩ := hmatch z hz
    rw [hphase p hpa, hphase q hqa]
    exact hv w hw
  · intro z hz
    obtain ⟨w, hw, htime, _⟩ := hmatch z hz
    rw [htime m hm, htime n hn]
    exact ht w hw

/-- Preserve one actual output's original fixed witnesses over an entire
new reader support whose coordinates at that output are unchanged. -/
theorem ToyGoodThirtyThree.transfer_away_from_atom
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support expanded : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom} (b : M.Atom) (havoid : b ∉ A)
    (hgood : M.ToyGoodThirtyThree layers d epsilon support S A)
    (hmatch : ∀ z ∈ expanded, ∃ w ∈ support,
      (∀ a, a ≠ b → z.2 a = w.2 a) ∧
      (∀ p, M.portAtom p ≠ b → z.1 (M.portEdge p) = w.1 (M.portEdge p))) :
    M.ToyGoodThirtyThree layers d epsilon expanded S A := by
  rcases hgood with hgood | hgood
  · exact Or.inl (goodThirtyThreeA_transfer_away b havoid hmatch hgood)
  · exact Or.inr (goodThirtyThreeB_transfer_away b havoid hmatch hgood)

/-- Goodness of all actual `{33}` cuts is stable under unrestricted changes
of isolated coordinates, provided each new reader agrees with a supported
old reader at every other atom and its original port-edge phases. -/
theorem ToyAllThirtyThreeGood.transfer_away_from_ovIsolated
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support expanded : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (b : M.Atom) (hisolated : ∀ a, ¬ M.OvAdjacent b a)
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support)
    (hmatch : ∀ z ∈ expanded, ∃ w ∈ support,
      (∀ a, a ≠ b → z.2 a = w.2 a) ∧
      (∀ p, M.portAtom p ≠ b → z.1 (M.portEdge p) = w.1 (M.portEdge p))) :
    M.ToyAllThirtyThreeGood layers d epsilon expanded := by
  intro S A hAS hshape
  exact (hgood S A hAS hshape).transfer_away_from_atom b
    (toy_not_mem_pieceIsThirtyThree_of_ovIsolated b hisolated hshape) hmatch

/-- The full cylinder obtained by allowing all isolated-coordinate values
has exactly the same all-`{33}` goodness as the original support. This is
an explicit support construction, with no restriction on those values. -/
theorem toy_allThirtyThreeGood_isolated_cylinder_iff
    (M : RawIncidence) (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (b : M.Atom) (hisolated : ∀ a, ¬ M.OvAdjacent b a) :
    M.ToyAllThirtyThreeGood layers d epsilon
      {z | ∃ w ∈ support,
        (∀ a, a ≠ b → z.2 a = w.2 a) ∧
        (∀ p, M.portAtom p ≠ b → z.1 (M.portEdge p) = w.1 (M.portEdge p))} ↔
      M.ToyAllThirtyThreeGood layers d epsilon support := by
  constructor
  · intro hgood
    apply hgood.restrict
    intro z hz
    exact ⟨z, hz, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro hgood
    exact hgood.transfer_away_from_ovIsolated b hisolated (fun _ hz => hz)

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.ToyLayerChainFixture

/-- The original extra atom `2n` of the chain has no ov-neighbor. This
uses the actual C-atom parent relation and its strict original-index bound. -/
theorem chain_isolatedAtom_ovIsolated (n : ℕ) (hn : 0 < n)
    (a : (raw n).Atom) :
    ¬ (raw n).OvAdjacent ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩ a := by
  intro hadj
  rcases hadj with hparent | hparent
  · have hinc := parent_increases n
      (((raw n).toy_ovParent_iff_parent (linePathWellFormed n hn)
        (cmolecule n)).mp hparent)
    change a.val.val < 2 * n ∧ 2 * n < 2 * n at hinc
    omega
  · have hinc := parent_increases n
      (((raw n).toy_ovParent_iff_parent (linePathWellFormed n hn)
        (cmolecule n)).mp hparent)
    change 2 * n < a.val.val ∧ a.val.val < 2 * n at hinc
    omega

/-- For this same original chain, all-`{33}` goodness is unchanged by
allowing every value of the extra atom's coordinates. The support remains
an explicit set of readers on the original atom and edge carriers. -/
theorem chain_allThirtyThreeGood_isolated_cylinder_iff
    (n : ℕ) (hn : 0 < n) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d (raw n))) :
    let b : (raw n).Atom := ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩
    (raw n).ToyAllThirtyThreeGood (layers n) d epsilon
      {z | ∃ w ∈ support,
        (∀ a, a ≠ b → z.2 a = w.2 a) ∧
        (∀ p, (raw n).portAtom p ≠ b →
          z.1 ((raw n).portEdge p) = w.1 ((raw n).portEdge p))} ↔
      (raw n).ToyAllThirtyThreeGood (layers n) d epsilon support := by
  exact (raw n).toy_allThirtyThreeGood_isolated_cylinder_iff
    (layers n) d epsilon support _ (chain_isolatedAtom_ovIsolated n hn)

end Boltzmann.Molecule.ToyLayerChainFixture
