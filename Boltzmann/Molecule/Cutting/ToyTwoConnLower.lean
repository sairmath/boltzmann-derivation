module

public import Boltzmann.Molecule.Cutting.ToyTwoConnOrder
public import Boltzmann.Molecule.Cutting.ToyComponentCount

/-!
# Model III: lower-phase state invariant

The removed lower carrier is connected. Combined with the original lower
tree, this controls each surviving lower degree. Upper atoms already removed
have no surviving lower child, so the lower degree comparison restores them
explicitly before applying the existing connected-cut theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Structural bookkeeping for an actual lower-phase state. The fields are
preserved by the algorithm; none is a requested output count or gain. -/
structure ToyTwoConnLowerTreeInvariant (M : RawIncidence) (U D : Finset M.Atom)
    (st : ToyTwoConnState M) : Prop where
  carrier : M.ToyTwoConnCarrierInvariant U D st
  noTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)
  missingUpper : ∀ p ∈ U, p ∉ st.up.remaining →
    ∀ q ∈ st.up.remaining ∩ D, ¬ M.Parent p q
  removedConnected : (M.bondSimpleGraph (D \ st.up.remaining)).Preconnected
  anchorSpec : (st.up.anchor = ∅ ∧ st.up.focus = ∅) ∨
    ∃ n : M.Atom, st.up.anchor = {n} ∧
      st.up.focus = (st.up.remaining ∩ D) ∩ M.ancestorsOf n
  anchorBoundary : ∀ n ∈ st.up.anchor, n ∈ st.up.remaining →
    D \ st.up.remaining = ∅ ∨
      ∃ b ∈ D \ st.up.remaining, M.BondAdjacent b n

/-- The original full two-layer state satisfies the lower invariant. -/
theorem toyTwoConn_initial_lowerTreeInvariant (M : RawIncidence)
    (U D : Finset M.Atom) (hcover : U ∪ D = Finset.univ) (hfull : M.IsFull) :
    M.ToyTwoConnLowerTreeInvariant U D M.toyTwoConnInitial := by
  refine ⟨M.toyTwoConn_initial_carrierInvariant U D hcover, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ _ _
    change M.portForm Finset.univ p ≠ _
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd).mp hfull _
  · intro p _ hp
    exact False.elim (hp (Finset.mem_univ _))
  · change (M.bondSimpleGraph (D \ Finset.univ)).Preconnected
    have hempty : D \ (Finset.univ : Finset M.Atom) = ∅ := by simp
    rw [hempty]
    exact SimpleGraph.Preconnected.of_subsingleton
  · exact Or.inl ⟨rfl, rfl⟩
  · intro n hn
    exact False.elim (Finset.notMem_empty _ hn)

/-- Restoring removed upper atoms leaves precisely the state obtained by
cutting the removed lower atoms from the original full carrier. -/
theorem ToyTwoConnLowerTreeInvariant.lower_degree_restore
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {U D : Finset M.Atom} (hcover : U ∪ D = Finset.univ) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st : ToyTwoConnState M} (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    {q : M.Atom} (hq : q ∈ st.up.remaining ∩ D) :
    M.degreeIn st.up.remaining q = M.degreeIn (Finset.univ \ (D \ st.up.remaining)) q := by
  have hcarrier : st.up.remaining ∪ U = Finset.univ \ (D \ st.up.remaining) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (ha | ha) ⟨hD, hnot⟩
      · exact hnot ha
      · exact Finset.disjoint_left.mp hdis ha hD
    · intro ha
      by_cases hS : a ∈ st.up.remaining
      · exact Or.inl hS
      · have hcoverA : a ∈ U ∪ D := hcover.symm ▸ Finset.mem_univ a
        rcases Finset.mem_union.mp hcoverA with hU | hD
        · exact Or.inr hU
        · exact False.elim (ha ⟨hD, hS⟩)
  rw [← hcarrier]
  exact M.toyTwoConn_lower_degree_eq_restore_upper hpath hC hreverse hinv.missingUpper hq

/-- Each surviving lower atom is degree three or four. This is a per-atom
consequence of the actual connected removed set in the original lower tree. -/
theorem ToyTwoConnLowerTreeInvariant.lower_three_or_four
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st : ToyTwoConnState M} (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    {q : M.Atom} (hq : q ∈ st.up.remaining ∩ D) :
    M.degreeIn st.up.remaining q = 3 ∨ M.degreeIn st.up.remaining q = 4 := by
  have hqD : q ∈ D \ (D \ st.up.remaining) := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_inter.mp hq).2, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hq).1⟩
  have hdrop := M.toyTwoConn_lower_degree_after_connected_cut hpath hacyclic
    hmodel.cMolecule hmodel.noTwoOvSegments (Finset.subset_univ D)
    Finset.sdiff_subset hmodel.lowerTree.isAcyclic hinv.removedConnected hqD
  have hfour : M.degreeIn Finset.univ q = 4 := by
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hmodel.full q
  have heq := hinv.lower_degree_restore hpath hmodel.cMolecule hmodel.cover hmodel.disjoint
    hmodel.noReverseParent hq
  omega

/-- A degree-three lower atom must meet an already removed lower atom;
removed upper atoms have been eliminated from this degree calculation. -/
theorem ToyTwoConnLowerTreeInvariant.lower_three_has_boundary
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st : ToyTwoConnState M} (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    {q : M.Atom} (hq : q ∈ st.up.remaining ∩ D)
    (hthree : M.degreeIn st.up.remaining q = 3) :
    ∃ b ∈ D \ st.up.remaining, M.BondAdjacent b q := by
  have hqU : q ∈ Finset.univ \ (D \ st.up.remaining) := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hq).1⟩
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hmodel.cMolecule) Finset.sdiff_subset hqU
  have hfour : M.degreeIn Finset.univ q = 4 := by
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hmodel.full q
  have heq := hinv.lower_degree_restore hpath hmodel.cMolecule hmodel.cover hmodel.disjoint
    hmodel.noReverseParent hq
  have hpos : 0 < (M.newlyFixedPortsAt Finset.univ
      (Finset.univ \ (D \ st.up.remaining)) q).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨b, hb, hbq, _⟩ := M.toy_newlyFixed_cut_neighbor hpath hmodel.cMolecule hqU hp
  exact ⟨b, hb, hbq⟩

/-- Every actual lower boundary atom is degree three in the current state. -/
theorem ToyTwoConnLowerTreeInvariant.lower_boundary_three
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st : ToyTwoConnState M} (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    {b q : M.Atom} (hb : b ∈ D \ st.up.remaining) (hq : q ∈ st.up.remaining ∩ D)
    (hadj : M.BondAdjacent b q) : M.degreeIn st.up.remaining q = 3 := by
  rw [hinv.lower_degree_restore hpath hmodel.cMolecule hmodel.cover hmodel.disjoint
    hmodel.noReverseParent hq]
  exact M.toyTwoConn_lower_three_at_boundary hpath hacyclic hmodel.cMolecule
    hmodel.noTwoOvSegments htop hbottom hmodel.full Finset.sdiff_subset
    hmodel.lowerTree.isAcyclic hinv.removedConnected hb
    (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hq).2,
      fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hq).1⟩) hadj

/-- When some lower atom survives and no lower degree-three atom exists,
no lower atom has yet been removed. Thus an unmarked anchor is the first
lower anchor, exactly as required by the source's `{4}` argument. -/
theorem ToyTwoConnLowerTreeInvariant.no_three_removed_empty
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st : ToyTwoConnState M} (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    (hne : (st.up.remaining ∩ D).Nonempty)
    (hnoThree : ∀ q ∈ st.up.remaining ∩ D, M.degreeIn st.up.remaining q ≠ 3) :
    D \ st.up.remaining = ∅ := by
  by_contra hnot
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hnot
  obtain ⟨r, hr⟩ := hne
  have hpathD := hmodel.lowerTree.connected.preconnected
    (⟨a, (Finset.mem_sdiff.mp ha).1⟩ : M.AtomIn D)
    (⟨r, (Finset.mem_inter.mp hr).2⟩ : M.AtomIn D)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpathD
  obtain ⟨q, ⟨b, hb, hbq⟩, _⟩ := M.toy_last_boundary_on_path
    (A := D \ st.up.remaining) hpathD ha
    (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hr).1)
  have hqS : q.1 ∈ st.up.remaining := by
    by_contra hqS
    exact (Finset.mem_sdiff.mp q.2).2
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp q.2).1, hqS⟩)
  have hq : q.1 ∈ st.up.remaining ∩ D :=
    Finset.mem_inter.mpr ⟨hqS, (Finset.mem_sdiff.mp q.2).1⟩
  exact hnoThree q.1 hq
    (hinv.lower_boundary_three hpath hacyclic htop hbottom hmodel hb hq hbq)

end Boltzmann.Molecule.RawIncidence
