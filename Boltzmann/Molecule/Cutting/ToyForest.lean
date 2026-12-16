module

public import Boltzmann.Molecule.Cutting.ToyBasic

/-!
# Lemma 11.6: uniqueness of the attachment to a connected cut

Locked source: arXiv:2408.07818v3, printed pages 103--104.
The proof uses the bridge property of a forest. All paths in the cut set and
in its complement are on their own induced subtype carriers. The result is
an equality of the actual boundary atoms, not a cardinality surrogate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- In a forest, two bonds between one connected cut set and one remaining
component have the same endpoints. This is the path-uniqueness part of
Lemma 11.6, with both induced path carriers explicitly retained. -/
theorem toy_forest_boundary_endpoints_unique (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (a b : M.AtomIn A) (q r : M.AtomIn (S \ A))
    (haq : M.BondAdjacent a.1 q.1) (hbr : M.BondAdjacent b.1 r.1)
    (hqr : M.SameBondComponentWithin (S \ A) q r) :
    a = b ∧ q = r := by
  classical
  let G := M.bondSimpleGraph S
  let au : M.AtomIn S := ⟨a.1, hAS a.2⟩
  let bu : M.AtomIn S := ⟨b.1, hAS b.2⟩
  let qu : M.AtomIn S := ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩
  let ru : M.AtomIn S := ⟨r.1, (Finset.mem_sdiff.mp r.2).1⟩
  have hqnot : q.1 ∉ A := (Finset.mem_sdiff.mp q.2).2
  have hrnot : r.1 ∉ A := (Finset.mem_sdiff.mp r.2).2
  have haqG : G.Adj au qu :=
    (M.bondSimpleGraph_adj S au qu).mpr
      ⟨fun h => hqnot ((congrArg (fun z : M.AtomIn S => z.1) h) ▸ a.2), haq⟩
  have hbrG : G.Adj bu ru :=
    (M.bondSimpleGraph_adj S bu ru).mpr
      ⟨fun h => hrnot ((congrArg (fun z : M.AtomIn S => z.1) h) ▸ b.2), hbr⟩
  have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hforest haqG
  have hedge : s(bu, ru) = s(au, qu) := by
    by_contra hne
    let GA := G.deleteEdges {s(au, qu)}
    let f : M.bondSimpleGraph A →g GA :=
      { toFun := fun x => ⟨x.1, hAS x.2⟩
        map_rel' := by
          intro x y hxy
          apply SimpleGraph.deleteEdges_adj.mpr
          constructor
          · exact (M.bondSimpleGraph_adj S _ _).mpr
              ⟨fun h => (M.bondSimpleGraph_adj A x y).mp hxy |>.1
                (Subtype.ext (congrArg (fun z : M.AtomIn S => z.1) h)),
                (M.bondSimpleGraph_adj A x y).mp hxy |>.2⟩
          · simp only [Set.mem_singleton_iff]
            intro heq
            rcases Sym2.eq_iff.mp heq with h | h
            · exact hqnot ((congrArg (fun z : M.AtomIn S => z.1) h.2) ▸ y.2)
            · exact hqnot ((congrArg (fun z : M.AtomIn S => z.1) h.1) ▸ x.2) }
    let g : M.bondSimpleGraph (S \ A) →g GA :=
      { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
        map_rel' := by
          intro x y hxy
          apply SimpleGraph.deleteEdges_adj.mpr
          constructor
          · exact (M.bondSimpleGraph_adj S _ _).mpr
              ⟨fun h => (M.bondSimpleGraph_adj (S \ A) x y).mp hxy |>.1
                (Subtype.ext (congrArg (fun z : M.AtomIn S => z.1) h)),
                (M.bondSimpleGraph_adj (S \ A) x y).mp hxy |>.2⟩
          · simp only [Set.mem_singleton_iff]
            intro heq
            rcases Sym2.eq_iff.mp heq with h | h
            · exact (Finset.mem_sdiff.mp x.2).2
                ((congrArg (fun z : M.AtomIn S => z.1) h.1).symm ▸ a.2)
            · exact (Finset.mem_sdiff.mp y.2).2
                ((congrArg (fun z : M.AtomIn S => z.1) h.2).symm ▸ a.2) }
    have hab : GA.Reachable au bu := (hAconn a b).map f
    have hrq : GA.Reachable ru qu :=
      ((M.bondSimpleGraph_reachable_iff (S \ A) q r).mpr hqr).symm.map g
    have hbr' : GA.Adj bu ru := SimpleGraph.deleteEdges_adj.mpr
      ⟨hbrG, by simpa only [Set.mem_singleton_iff] using hne⟩
    exact hbridge (hab.trans (hbr'.reachable.trans hrq))
  rcases Sym2.eq_iff.mp hedge with h | h
  · exact ⟨Subtype.ext (congrArg Subtype.val h.1).symm,
      Subtype.ext (congrArg Subtype.val h.2).symm⟩
  · exact False.elim (hqnot
      ((congrArg (fun z : M.AtomIn S => z.1) h.1) ▸ b.2))

/-- The actual surviving atoms incident to the connected cut. -/
noncomputable def toyBoundaryAtoms (M : RawIncidence) (S A : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact (S \ A).filter fun q => ∃ a ∈ A, M.BondAdjacent a q

/-- The attachment map of Lemma 11.6 sends each actual boundary atom to its
actual component in the complement. -/
noncomputable def toyBoundaryComponent (M : RawIncidence) (S A : Finset M.Atom)
    (q : ↥(M.toyBoundaryAtoms S A)) : M.BondComponent (S \ A) :=
  M.atomBondComponent (S \ A) ⟨q.1, (Finset.mem_filter.mp q.2).1⟩

/-- Injectivity is proved by forest path uniqueness, not by comparing sizes. -/
theorem toyBoundaryComponent_injective (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected) :
    Function.Injective (M.toyBoundaryComponent S A) := by
  intro q r h
  obtain ⟨hq, a, ha, haq⟩ := Finset.mem_filter.mp q.2
  obtain ⟨hr, b, hb, hbr⟩ := Finset.mem_filter.mp r.2
  have hqr : M.SameBondComponentWithin (S \ A) ⟨q.1, hq⟩ ⟨r.1, hr⟩ :=
    (M.bondComponentMk_eq_iff (S \ A) _ _).mp h
  exact Subtype.ext (congrArg (fun z : M.AtomIn (S \ A) => z.1)
    (M.toy_forest_boundary_endpoints_unique hAS hforest hAconn
      ⟨a, ha⟩ ⟨b, hb⟩ ⟨q.1, hq⟩ ⟨r.1, hr⟩ haq hbr hqr).2)

/-- Lemma 11.6's bijection, restricted to affected components when the
ambient forest has other components. The inverse is justified by the
actual attachment map's surjectivity onto its displayed range. -/
noncomputable def toyBoundaryComponentEquiv (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected) :
    ↥(M.toyBoundaryAtoms S A) ≃
      {c : M.BondComponent (S \ A) // ∃ q, M.toyBoundaryComponent S A q = c} :=
  Equiv.ofBijective (fun q => ⟨M.toyBoundaryComponent S A q, q, rfl⟩)
    ⟨fun _ _ h => M.toyBoundaryComponent_injective hAS hforest hAconn
      (congrArg Subtype.val h), fun c => by
        obtain ⟨q, hq⟩ := c.2
        exact ⟨q, Subtype.ext hq⟩⟩

/-- A crossing bond creates a fixed end at its surviving endpoint. -/
theorem toy_boundary_newlyFixed_nonempty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S A : Finset M.Atom} (hAS : A ⊆ S)
    {a q : M.Atom} (ha : a ∈ A) (hq : q ∈ S \ A)
    (hadj : M.BondAdjacent a q) :
    (M.newlyFixedPortsAt S (S \ A) q).Nonempty := by
  have haS := hAS ha
  have hqS := (Finset.mem_sdiff.mp hq).1
  have hv : M.OvParentIn S a q ∨ M.OvParentIn S q a := by
    rcases hadj with h | h
    · exact Or.inl ((M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨haS, hqS, h⟩)
    · exact Or.inr ((M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨hqS, haS, h⟩)
  have hex : ∃ p : M.Port, M.portAtom p = q ∧
      M.SegmentIntact S (M.portEdge p) ∧
      a ∈ M.segmentAtoms (M.portEdge p) ∧ a ≠ q := by
    rcases hv with h | h
    · obtain ⟨p, hp, _, hi, hm, hn⟩ := M.exists_top_port_of_ovParentIn h
      exact ⟨p, hp, hi, hm, hn⟩
    · obtain ⟨p, hp, _, hi, hm, hn⟩ := M.exists_bottom_port_of_ovParentIn h
      exact ⟨p, hp, hi, hm, hn⟩
  obtain ⟨p, hp, hi, hm, hn⟩ := hex
  refine ⟨p, (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hp, ?_, ?_⟩⟩
  · exact M.portForm_ne_fixed_on_segment hpath (M.isRegular_of_isCMolecule hC)
      hi hm (hp ▸ M.portAtom_mem_segmentAtoms p) hn (M.sameMaximalOvSegment_refl _)
  · exact M.portForm_of_broken_cAtom
      (fun h => (Finset.mem_sdiff.mp (h hm)).2 ha) (hC _)

/-- Every newly fixed port at a surviving atom points to an actual cut
neighbor, with that neighbor on the port's original segment. -/
theorem toy_newlyFixed_cut_neighbor (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} {q : M.Atom} (hq : q ∈ S \ A)
    {p : M.Port} (hp : p ∈ M.newlyFixedPortsAt S (S \ A) q) :
    ∃ a ∈ A, M.BondAdjacent a q ∧ a ∈ M.segmentAtoms (M.portEdge p) := by
  obtain ⟨hpatom, hold, hnew⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp hp
  have hmem : M.portAtom p ∈ S \ A := hpatom ▸ hq
  have hcut {a : M.Atom} (ha : a ∈ S) (hnot : a ∉ S \ A) : a ∈ A := by
    classical
    by_contra h
    exact hnot (Finset.mem_sdiff.mpr ⟨ha, h⟩)
  cases hs : M.portSide p with
  | bottom =>
      obtain ⟨a, ha, hnot, hadj, _, hseg, _⟩ :=
        M.exists_cut_ovChild_of_newlyFixed_bottom hpath Finset.sdiff_subset
          (hC _) hs hmem hold hnew
      exact ⟨a, hcut ha hnot, Or.inr (hpatom ▸
        (M.toy_ovParent_iff_parent hpath hC).mp (M.ovParent_of_ovParentIn hadj)), hseg⟩
  | top =>
      obtain ⟨a, ha, hnot, hadj, _, hseg, _⟩ :=
        M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset
          (hC _) hs hmem hold hnew
      exact ⟨a, hcut ha hnot, Or.inl (hpatom ▸
        (M.toy_ovParent_iff_parent hpath hC).mp (M.ovParent_of_ovParentIn hadj)), hseg⟩

/-- Lemma 11.6: exactly one port becomes fixed at each boundary atom.
Both the forest assumption and Proposition 10.4(2) input remain visible. -/
theorem toy_boundary_newlyFixed_card_eq_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    {a q : M.Atom} (ha : a ∈ A) (hq : q ∈ S \ A)
    (hadj : M.BondAdjacent a q) :
    (M.newlyFixedPortsAt S (S \ A) q).card = 1 := by
  classical
  have hpos := Finset.card_pos.mpr
    (M.toy_boundary_newlyFixed_nonempty hpath hacyclic hC hAS ha hq hadj)
  have hsub : M.newlyFixedPortsAt S (S \ A) q ⊆
      M.newlyFixedPortsAt S (S.erase a) q := by
    intro p hp
    obtain ⟨b, hb, hbq, hseg⟩ := M.toy_newlyFixed_cut_neighbor hpath hC hq hp
    have hab : a = b := congrArg Subtype.val
      (M.toy_forest_boundary_endpoints_unique hAS hforest hAconn
        ⟨a, ha⟩ ⟨b, hb⟩ ⟨q, hq⟩ ⟨q, hq⟩ hadj hbq (.refl _)).1
    obtain ⟨hpatom, hold, _⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp hp
    exact (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hpatom, hold,
      M.portForm_of_broken_cAtom (fun h =>
        (Finset.mem_erase.mp (h (hab ▸ hseg))).1 rfl) (hC _)⟩
  have hqa : q ≠ a := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ ha)
  have hle := (Finset.card_le_card hsub).trans
    (M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic h104 hqa)
  omega

/-- The degree consequence of Lemma 11.6 is per atom, obtained from its
one-port theorem before any summation. -/
theorem toy_boundary_degree_drop_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    {a q : M.Atom} (ha : a ∈ A) (hq : q ∈ S \ A)
    (hadj : M.BondAdjacent a q) :
    M.degreeIn (S \ A) q + 1 = M.degreeIn S q := by
  have h := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) Finset.sdiff_subset hq
  rw [M.toy_boundary_newlyFixed_card_eq_one hpath hacyclic hC h104
    hAS hforest hAconn ha hq hadj] at h
  exact h

end Boltzmann.Molecule.RawIncidence
