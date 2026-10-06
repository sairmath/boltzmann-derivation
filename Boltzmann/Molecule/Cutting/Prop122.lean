module

public import Boltzmann.Molecule.Cutting.PieceShape

/-!
# Proposition 12.2(1) and the degree input to Proposition 12.2(2)

Locked source: arXiv:2408.07818v3, Proposition 12.2, printed page 127:

> "(1) ... In particular, the molecule `M` is cut into elementary molecules, and
> `#{33B} = #{44} = 0`.
>  (2) We have `#{4} ≤ 1`, and `#{4} = 1` if and only if `M` is full."

Clause (1) is proved here in full, step by step along any legal execution of UP:
every nonempty subset a legal step cuts as free is a `{2}`, `{3}`, `{4}` or
`{33A}` molecule, hence elementary, hence never a `{33B}` or a `{44}` molecule.

For clause (2) the module proves the structural half that the paper's counting
argument rests on: a surviving atom that meets a destroyed maximal ov-segment
has degree at most 3, so a `{4}` molecule can only be cut out of a state in
which every surviving atom still has degree 4.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Cardinality separates the elementary shapes -/

theorem card_eq_one_of_pieceIsTwo (M : RawIncidence) {S A : Finset M.Atom}
    (h : M.PieceIsTwo S A) : A.card = 1 := by
  obtain ⟨n, rfl, _⟩ := h; simp

theorem card_eq_one_of_pieceIsThree (M : RawIncidence) {S A : Finset M.Atom}
    (h : M.PieceIsThree S A) : A.card = 1 := by
  obtain ⟨n, rfl, _⟩ := h; simp

theorem card_eq_one_of_pieceIsFour (M : RawIncidence) {S A : Finset M.Atom}
    (h : M.PieceIsFour S A) : A.card = 1 := by
  obtain ⟨n, rfl, _⟩ := h; simp

theorem card_eq_two_of_pieceIsThirtyThree (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsThirtyThree S A) : A.card = 2 := by
  obtain ⟨m, k, hne, rfl, _⟩ := h
  rw [Finset.card_pair hne]

theorem card_eq_two_of_pieceIsFortyFour (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsFortyFour S A) : A.card = 2 := by
  obtain ⟨m, k, hne, rfl, _⟩ := h
  rw [Finset.card_pair hne]

theorem pieceDegree_eq_three_of_pieceIsThirtyThree (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsThirtyThree S A) :
    ∀ x ∈ A, M.pieceDegree S A x = 3 := by
  obtain ⟨m, k, _, rfl, _, hm, hk⟩ := h
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hm
  · rw [Finset.mem_singleton] at hx'; exact hx' ▸ hk

theorem pieceDegree_eq_four_of_pieceIsFortyFour (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsFortyFour S A) :
    ∀ x ∈ A, M.pieceDegree S A x = 4 := by
  obtain ⟨m, k, _, rfl, _, hm, hk⟩ := h
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hm
  · rw [Finset.mem_singleton] at hx'; exact hx' ▸ hk

/-! ## Proposition 12.2(1) -/

/-- **Proposition 12.2(1).**  Every nonempty subset that a legal step of UP cuts
as free is a `{2}`, a `{3}`, a `{4}` or a `{33A}` molecule. -/
theorem upStep_pieceShape (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) {st : UpState M} {A : Finset M.Atom}
    {st' : UpState M} (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hA : A.Nonempty) :
    M.PieceIsTwo st.remaining A ∨ M.PieceIsThree st.remaining A ∨
      M.PieceIsFour st.remaining A ∨ M.PieceIsThirtyThreeA st.remaining A := by
  classical
  cases hstep with
  | @degTwo n _ hn _ =>
      rcases M.pieceShape_singleton hpath hacyclic hreg htop hbottom hmono hn
        with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  | chooseDegThree _ _ _ => exact absurd hA (by simp)
  | chooseAny _ _ _ _ => exact absurd hA (by simp)
  | @cutSingle m hhigh _ =>
      rcases M.pieceShape_singleton hpath hacyclic hreg htop hbottom hmono
        (hinv.focus_subset hhigh.1) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  | @cutPair m k hhigh hdegm hk hkm hdegk hov =>
      exact Or.inr (Or.inr (Or.inr
        (M.pieceShape_pair hpath hacyclic hreg h104 hinv hmono hhigh hdegm hk
          hkm hdegk hov)))

/-- **Proposition 12.2(1).**  Every piece cut by UP is elementary. -/
theorem upStep_pieceIsElementary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : UpState M} {A : Finset M.Atom} {st' : UpState M}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hA : A.Nonempty) :
    M.PieceIsElementary st.remaining A := by
  rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv
    hmono hA with h | h | h | h
  · exact M.pieceIsElementary_of_pieceIsTwo h
  · exact M.pieceIsElementary_of_pieceIsThree h
  · exact M.pieceIsElementary_of_pieceIsFour h
  · exact M.pieceIsElementary_of_pieceIsThirtyThreeA h

/-- **Proposition 12.2(1): `#{44} = 0`.**  No piece cut by UP is a `{44}`
molecule. -/
theorem upStep_not_pieceIsFortyFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : UpState M} {A : Finset M.Atom} {st' : UpState M}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hA : A.Nonempty) :
    ¬ M.PieceIsFortyFour st.remaining A := by
  intro h44
  have hcard := M.card_eq_two_of_pieceIsFortyFour h44
  rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv
    hmono hA with h | h | h | h
  · rw [M.card_eq_one_of_pieceIsTwo h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsThree h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsFour h] at hcard; omega
  · obtain ⟨m, k, hne, hA', _⟩ := h.1
    have h3 := M.pieceDegree_eq_three_of_pieceIsThirtyThree h.1 m
      (by rw [hA']; simp)
    have h4 := M.pieceDegree_eq_four_of_pieceIsFortyFour h44 m
      (by rw [hA']; simp)
    omega

/-- **Proposition 12.2(1): `#{33B} = 0`.**  No piece cut by UP is a `{33B}`
molecule. -/
theorem upStep_not_pieceIsThirtyThreeB (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st : UpState M} {A : Finset M.Atom} {st' : UpState M}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hA : A.Nonempty) :
    ¬ M.PieceIsThirtyThreeB st.remaining A := by
  intro h33b
  have hcard := M.card_eq_two_of_pieceIsThirtyThree h33b.1
  rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv
    hmono hA with h | h | h | h
  · rw [M.card_eq_one_of_pieceIsTwo h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsThree h] at hcard; omega
  · rw [M.card_eq_one_of_pieceIsFour h] at hcard; omega
  · exact h33b.2 h

/-! ## The degree input to Proposition 12.2(2) -/

/-- A surviving atom that meets a destroyed maximal ov-segment carries a fixed
end, hence has degree at most 3. -/
theorem degreeIn_le_three_of_broken (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {a : M.Atom}
    {r : M.Port} (hratom : M.portAtom r = a)
    (hbroken : ¬ M.SegmentIntact S (M.portEdge r)) :
    M.degreeIn S a ≤ 3 := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  have hne : (M.fixedPortsIn S a).Nonempty := by
    cases hkind : M.atomKind a with
    | C =>
        exact ⟨r, (M.mem_fixedPortsIn S a r).mpr ⟨hratom,
          M.portForm_of_broken_cAtom hbroken (hratom ▸ hkind)⟩⟩
    | O =>
        cases hside : M.portSide r with
        | bottom =>
            exact ⟨r, (M.mem_fixedPortsIn S a r).mpr ⟨hratom,
              M.portForm_of_broken_oAtom_bottom hbroken (hratom ▸ hkind)
                hside⟩⟩
        | top =>
            have hwserial : M.SerialPortsAt r (M.serialPartner hpath r) :=
              M.serialPortsAt_serialPartner hpath r
            have hwatom : M.portAtom (M.serialPartner hpath r) = a :=
              hwserial.1.symm.trans hratom
            have hwside : M.portSide (M.serialPartner hpath r) = .bottom :=
              Side.eq_of_ne_of_ne hwserial.2.1
                (by rw [hside]; exact fun h => Side.noConfusion h)
            have hwsame : M.SameMaximalOvSegment (M.portEdge r)
                (M.portEdge (M.serialPartner hpath r)) :=
              M.sameMaximalOvSegment_of_serialPortsAt (hratom ▸ hkind) hwserial
            exact ⟨M.serialPartner hpath r,
              (M.mem_fixedPortsIn S a _).mpr ⟨hwatom,
                M.portForm_of_broken_oAtom_bottom
                  (fun hint => hbroken
                    ((M.segmentIntact_congr S hwsame).mpr hint))
                  (hwatom ▸ hkind) hwside⟩⟩
  have hpos : 1 ≤ (M.fixedPortsIn S a).card := Finset.card_pos.mpr hne
  omega

/-- A surviving atom of degree 4 meets no destroyed maximal ov-segment: every
maximal ov-segment through it is still intact. -/
theorem segmentIntact_of_degreeIn_eq_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {a : M.Atom}
    (hdeg : M.degreeIn S a = 4) {r : M.Port} (hratom : M.portAtom r = a) :
    M.SegmentIntact S (M.portEdge r) := by
  by_contra hbroken
  have := M.degreeIn_le_three_of_broken hpath htop hbottom hratom hbroken
  omega

/-- **The structural half of Proposition 12.2(2).**  A `{4}` molecule can only
be cut out of a highest remaining atom that is the anchor itself: any other
atom of `Sn` has an already cut parent, hence a fixed end. -/
theorem degreeIn_le_three_of_ne_anchor (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {n m : M.Atom}
    (hhigh : M.IsHighestIn (M.descendantsIn S n) m) (hne : m ≠ n) :
    M.degreeIn S m ≤ 3 := by
  classical
  have hmem := (M.mem_descendantsIn S n m).mp hhigh.1
  have hprec : M.Precedes m n := by
    rcases hmem.2 with hEq | h
    · exact absurd hEq hne
    · exact h
  -- the immediate parent of `m` has already been cut
  obtain ⟨c, hcn, hcm⟩ := Relation.TransGen.tail'_iff.mp hprec
  obtain ⟨e, hbond, hcbottom, hmtop⟩ := hcm
  have hcnotmem : c ∉ S := by
    intro hc
    refine hhigh.2 c ((M.mem_descendantsIn S n c).mpr ⟨hc, ?_⟩) ?_
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hcn with hEq | htr
      · exact Or.inl hEq
      · exact Or.inr htr
    · exact Relation.TransGen.single ⟨e, hbond, hcbottom, hmtop⟩
  obtain ⟨r, hratom, _, hredge⟩ :=
    M.exists_port_of_edgeAtAtomOnSide hmtop
  refine M.degreeIn_le_three_of_broken hpath htop hbottom hratom ?_
  intro hint
  refine hcnotmem (hint ?_)
  obtain ⟨rc, hrcatom, _, hrcedge⟩ :=
    M.exists_port_of_edgeAtAtomOnSide hcbottom
  refine (M.mem_segmentAtoms _ _).mpr ⟨rc, hrcatom, ?_⟩
  rw [hredge, hrcedge]
  exact M.sameMaximalOvSegment_refl e

end RawIncidence

end Boltzmann.Molecule
