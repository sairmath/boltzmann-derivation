module

public import Boltzmann.Molecule.Cutting.Section15TransInvariant

/-!
# Section 15: actual shapes in the central TRANSDN prefix

Locked source: arXiv:2408.07818v3, printed page 182, the first paragraph
of Proposition 15.6. The complete central execution cuts only actual
singletons of types `{2}`, `{3}`, `{4}` and actual `{33A}` pairs. The pair
argument retains the explicit upstream `NoTwoOvSegments` hypothesis.
The final upper/lower sweeps and the quantitative counts are not claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A singleton cut from the source phase regions has one of the three
literal singleton shapes, including the same-side condition at degree two. -/
theorem Section15TransFixedInvariant.singleton_shape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor : Finset M.Atom}
    (inv : Section15TransFixedInvariant w st anchor) {n : M.Atom}
    (hn : n ∈ A ∩ st.remaining) :
    M.PieceIsTwo st.remaining {n} ∨ M.PieceIsThree st.remaining {n} ∨
      M.PieceIsFour st.remaining {n} := by
  have hdegree := inv.degrees hC htop hbottom n hn
  by_cases h2 : M.degreeIn st.remaining n = 2
  · left
    refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic
      (M.isRegular_of_isCMolecule hC) (Finset.mem_inter.mp hn).2 h2 ?_⟩
    intro _
    by_cases hnfocus : n ∈ st.focus \ anchor
    · refine ⟨.bottom, ?_⟩
      intro p hpn hfix
      cases hside : M.portSide p with
      | bottom => rfl
      | top => exact False.elim (inv.noTopFocus p (hpn ▸ hnfocus) (hC _) hside hfix)
    · refine ⟨.top, ?_⟩
      intro p hpn hfix
      cases hside : M.portSide p with
      | top => rfl
      | bottom => exact False.elim (inv.noBottomRest p
          (hpn ▸ Finset.mem_sdiff.mpr ⟨hn, hnfocus⟩) (hC _) hside hfix)
  · right
    by_cases h3 : M.degreeIn st.remaining n = 3
    · exact Or.inl (M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hC) h3)
    · exact Or.inr (M.pieceIsFour_of_degreeIn_eq_four hpath (M.isRegular_of_isCMolecule hC)
        (by omega))

/-- The literal source upper/lower pair is `{33A}`: removing its lower
atom leaves the upper atom degree two with both fixed ends at the bottom.
The one-degree drop uses the explicit Proposition 10.4(2) interface. -/
theorem Section15TransFixedInvariant.pair_shape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor : Finset M.Atom}
    (inv : Section15TransFixedInvariant w st anchor) {m p : M.Atom}
    (hm : m ∈ A ∩ st.remaining) (hm3 : M.degreeIn st.remaining m = 3)
    (hp : M.Section15TransPartner (M.section15XPlusZero orientation A) st.remaining m p) :
    M.PieceIsThirtyThreeA st.remaining {m, p} := by
  have hpplus := M.section15Trans_partner_mem_plus orientation w hp.1
  have hne : m ≠ p := hp.2.2.1.symm
  have h33 := M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hC
    (Finset.mem_inter.mp hm).2 hp.2.1 hne hp.2.2.2.2 hm3 hp.2.2.2.1
  have hdrop := M.toy_adjacent_degree_erase hpath hacyclic hC h104
    (Finset.mem_inter.mp hm).2 hp.2.1 hp.2.2.1 hp.2.2.2.2
  have htwo : M.degreeIn (st.remaining.erase m) p = 2 := by
    have hp3 := hp.2.2.2.1
    omega
  have hpnew : p ∈ st.remaining.erase m := Finset.mem_erase.mpr ⟨hp.2.2.1, hp.2.1⟩
  have hnoTop : M.NoCTopFixedEndIn (st.remaining.erase m)
      ((st.remaining ∩ w.plus) \ {m}) := by
    rw [← Finset.sdiff_singleton_eq_erase]
    apply M.section15Trans_noTop_cut_set hpath hacyclic hC Finset.inter_subset_left inv.noTopPlus
    intro a ha q hq haq
    have ham := Finset.mem_singleton.mp ha
    subst a
    exact w.base_not_parent m (Finset.mem_inter.mp hm).1 q
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2 haq
  have hpregion : p ∈ (st.remaining ∩ w.plus) \ {m} :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hp.2.1, hpplus⟩,
      fun hmem => hp.2.2.1 (Finset.mem_singleton.mp hmem)⟩
  refine ⟨h33, m, p, hne, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic
    (M.isRegular_of_isCMolecule hC) hpnew htwo ?_⟩
  intro _
  refine ⟨.bottom, ?_⟩
  intro port hport hfixed
  cases hside : M.portSide port with
  | bottom => rfl
  | top => exact False.elim (hnoTop port (hport ▸ hpregion) (hC _) hside hfixed)

/-- Every nonempty actual central cut has precisely one of the permitted
source shapes. Empty bookkeeping transitions are excluded explicitly. -/
theorem Section15TransDnStep.piece_shape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st st' : M.Section15TransState} {anchor C : Finset M.Atom}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    (inv : Section15TransFixedInvariant w st anchor) (hne : C.Nonempty) :
    M.PieceIsTwo st.remaining C ∨ M.PieceIsThree st.remaining C ∨
      M.PieceIsFour st.remaining C ∨ M.PieceIsThirtyThreeA st.remaining C := by
  have hsingle (n : M.Atom) (hn : n ∈ A ∩ st.remaining) :=
    inv.singleton_shape hpath hacyclic hC htop hbottom hn
  cases step with
  | degTwo _ hn _ =>
    rcases hsingle _ hn with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  | chooseThree => exact False.elim (Finset.not_nonempty_empty hne)
  | chooseFour => exact False.elim (Finset.not_nonempty_empty hne)
  | cutSingle hlow _ =>
    rcases hsingle _ (inv.carrier hlow.1) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  | cutPair hlow hm3 hp =>
    exact Or.inr (Or.inr (Or.inr (inv.pair_shape hpath hacyclic hC h104 orientation
      (inv.carrier hlow.1) hm3 hp)))

/-- The four proved shapes exclude the two forbidden pair types, using
their literal cardinalities and port degrees. -/
theorem section15Trans_shapes_exclude_bad_pairs {S C : Finset M.Atom}
    (hshape : M.PieceIsTwo S C ∨ M.PieceIsThree S C ∨
      M.PieceIsFour S C ∨ M.PieceIsThirtyThreeA S C) :
    ¬ M.PieceIsThirtyThreeB S C ∧ ¬ M.PieceIsFortyFour S C := by
  constructor
  · intro hB
    have hcard := M.card_eq_two_of_pieceIsThirtyThree hB.1
    rcases hshape with h | h | h | h
    · rw [M.card_eq_one_of_pieceIsTwo h] at hcard
      omega
    · rw [M.card_eq_one_of_pieceIsThree h] at hcard
      omega
    · rw [M.card_eq_one_of_pieceIsFour h] at hcard
      omega
    · exact hB.2 h
  · intro h44
    have hcard := M.card_eq_two_of_pieceIsFortyFour h44
    rcases hshape with h | h | h | h
    · rw [M.card_eq_one_of_pieceIsTwo h] at hcard
      omega
    · rw [M.card_eq_one_of_pieceIsThree h] at hcard
      omega
    · rw [M.card_eq_one_of_pieceIsFour h] at hcard
      omega
    · obtain ⟨m, n, _, hC, _⟩ := h.1
      have hm : m ∈ C := by rw [hC]; simp
      have h3 := M.pieceDegree_eq_three_of_pieceIsThirtyThree h.1 m hm
      have h4 := M.pieceDegree_eq_four_of_pieceIsFortyFour h44 m hm
      omega

/-- The source shapes hold at each literal recorded pre-cut state, with
the fixed-end invariant reconstructed along the entire run. -/
theorem Section15TransDnRun.piece_shapes
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor) :
    ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsFour entry.1.remaining entry.2 ∨ M.PieceIsThirtyThreeA entry.1.remaining entry.2 := by
  induction run generalizing anchor with
  | nil => simp
  | cons step _ ih =>
    intro entry hentry hne
    rcases List.mem_cons.mp hentry with rfl | hentry
    · exact step.piece_shape hpath hacyclic hC htop hbottom h104 orientation inv hne
    · obtain ⟨anchor', hinv⟩ := step.fixedInvariant hpath hacyclic hC htop hbottom orientation inv
      exact ih hinv entry hentry hne

/-- No central-prefix entry is a `{33B}` or `{44}` output. This includes
empty bookkeeping entries; their cardinality separately excludes both types. -/
theorem Section15TransDnRun.no_bad_pairs
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor) :
    ∀ entry ∈ steps, ¬ M.PieceIsThirtyThreeB entry.1.remaining entry.2 ∧
      ¬ M.PieceIsFortyFour entry.1.remaining entry.2 := by
  intro entry hentry
  by_cases hne : entry.2.Nonempty
  · exact section15Trans_shapes_exclude_bad_pairs
      (run.piece_shapes hpath hacyclic hC htop hbottom h104 orientation inv entry hentry hne)
  · have hzero : entry.2.card = 0 := Finset.card_eq_zero.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hne)
    constructor
    · intro hB
      have := M.card_eq_two_of_pieceIsThirtyThree hB.1
      omega
    · intro h44
      have := M.card_eq_two_of_pieceIsFortyFour h44
      omega

end
end Boltzmann.Molecule.RawIncidence
