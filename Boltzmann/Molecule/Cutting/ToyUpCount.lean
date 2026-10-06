module

public import Boltzmann.Molecule.Cutting.ToyUp

/-!
# Proposition 11.12(3): the first degree-two obstruction

Locked source: arXiv:2408.07818v3, printed pages 109--110.

Starting with no degree-two atom, a run producing no `{33}` cannot create a
degree-two atom.  The proof uses the actual `UpStep` priority test and the
one-fixed-end bound with `NoTwoOvSegments` explicitly assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A singleton cut which lowers a surviving C-atom's degree creates a
surviving parent / child adjacency to the atom being cut. -/
theorem toy_ovAdjacent_of_degreeIn_erase_lt (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S : Finset M.Atom} {m n : M.Atom} (hm : m ∈ S.erase n)
    (hlt : M.degreeIn (S.erase n) m < M.degreeIn S m) :
    M.OvParentIn S m n ∨ M.OvParentIn S n m := by
  classical
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) (Finset.erase_subset n S) hm
  have hnonempty : (M.newlyFixedPortsAt S (S.erase n) m).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hnonempty
  obtain ⟨hpatom, hold, hnew⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp hp
  have hmem : M.portAtom p ∈ S.erase n := hpatom ▸ hm
  have heq : ∀ b ∈ S, b ∉ S.erase n → b = n := by
    intro b hb hbnot
    by_contra hne
    exact hbnot (Finset.mem_erase.mpr ⟨hne, hb⟩)
  cases hside : M.portSide p with
  | bottom =>
      obtain ⟨b, hb, hbnot, hadj, _⟩ :=
        M.exists_cut_ovChild_of_newlyFixed_bottom hpath
          (Finset.erase_subset n S) (hC _) hside hmem hold hnew
      have hbn := heq b hb hbnot
      exact Or.inl (hpatom ▸ hbn ▸ hadj)
  | top =>
      obtain ⟨b, hb, hbnot, hadj, _⟩ :=
        M.exists_cut_ovParent_of_newlyFixed_top hpath
          (Finset.erase_subset n S) (hC _) hside hmem hold hnew
      have hbn := heq b hb hbnot
      exact Or.inr (hpatom ▸ hbn ▸ hadj)

/-- A legal singleton UP cut cannot be the first operation to create a
degree-two atom.  The degree-three pair test forces such neighbors to be cut
together, and a degree-four cut starts from an entirely degree-four state. -/
theorem toyUp_cutSingle_preserves_no_degree_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) {st : UpState M} {n : M.Atom}
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hhigh : M.IsHighestIn st.focus n)
    (hpair : ¬ (M.degreeIn st.remaining n = 3 ∧
      M.HasDegThreeOvNeighbour st.remaining n))
    (hnoTwo : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2) :
    ∀ m ∈ st.remaining.erase n, M.degreeIn (st.remaining.erase n) m ≠ 2 := by
  classical
  have hreg := M.isRegular_of_isCMolecule hC
  have hn := hinv.focus_subset hhigh.1
  intro m hm hmTwo
  have hmS := Finset.mem_of_mem_erase hm
  have hmn := (Finset.mem_erase.mp hm).1
  have hbounds := M.degreeIn_erase_bounds hpath hacyclic hreg h104 hmn hm
  have hmThree : M.degreeIn st.remaining m = 3 := by
    have := hnoTwo m hmS
    omega
  have hnLow := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop
    hbottom hmono hn
  have hnSum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining n
  have hnNotTwo := hnoTwo n hn
  have hnThree : M.degreeIn st.remaining n = 3 := by
    by_contra hnNotThree
    have hnFour : M.degreeIn st.remaining n = 4 := by omega
    have hfour : M.PieceIsFour st.remaining {n} :=
      M.pieceIsFour_of_degreeIn_eq_four hpath hreg hnFour
    have hstep : M.UpStep st {n}
        ⟨st.remaining.erase n, st.focus.erase n, st.anchor⟩ :=
      UpStep.cutSingle hhigh hpair
    have huniv := M.remaining_eq_univ_of_pieceIsFour hpath hacyclic hreg htop
      hbottom hconn hstep hinv hmono hfour
    have hfull := M.isFull_of_pieceIsFour hpath hacyclic hreg htop hbottom hconn
      hstep hinv hmono hfour
    have hmFour := (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop
      hbottom).mpr hfull m
    rw [huniv, M.degreeIn_univ_eq_degree hpath hacyclic] at hmThree
    omega
  have hadj := M.toy_ovAdjacent_of_degreeIn_erase_lt hpath hC hm (by omega)
  exact hpair ⟨hnThree, m, hmS, hmn, hmThree, hadj⟩

/-- A zero count excludes the predicate at every recorded cut. -/
theorem toyUpCount_eq_zero_iff (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (UpState M × Finset M.Atom)) :
    M.toyUpCount P steps = 0 ↔
      ∀ entry ∈ steps, ¬ P entry.1.remaining entry.2 := by
  classical
  simp [toyUpCount]

/-- The first-degree-two argument in Proposition 11.12(3), applied at each
actual cut: without a `{33}`, every nonempty output is `{3}` or `{4}`. -/
theorem ToyUpRun.three_or_four_of_no_thirtyThree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st)
    (hnoTwo : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2)
    (hzero : M.toyUpCount M.PieceIsThirtyThree steps = 0) :
    ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsThree entry.1.remaining entry.2 ∨
      M.PieceIsFour entry.1.remaining entry.2 := by
  classical
  have hreg := M.isRegular_of_isCMolecule hC
  induction hrun with
  | nil => simp
  | @cons st st' fin A steps hstep _ ih =>
      have hnot : ¬ M.PieceIsThirtyThree st.remaining A :=
        (M.toyUpCount_eq_zero_iff _ _).mp hzero (st, A) (by simp)
      have hzero' : M.toyUpCount M.PieceIsThirtyThree steps = 0 := by
        rw [toyUpCount_cons] at hzero
        simpa [hnot] using hzero
      have hnext : ∀ m ∈ st'.remaining, M.degreeIn st'.remaining m ≠ 2 := by
        cases hstep with
        | degTwo _ hn hnTwo => exact False.elim (hnoTwo _ hn hnTwo)
        | chooseDegThree _ _ _ => exact hnoTwo
        | chooseAny _ _ _ _ => exact hnoTwo
        | cutSingle hhigh hpair =>
            exact M.toyUp_cutSingle_preserves_no_degree_two hpath hacyclic hC
              htop hbottom h104 hconn hinv hmono hhigh hpair hnoTwo
        | cutPair hhigh hm hk hkm hkThree hov =>
            exact False.elim (hnot
              (M.pieceShape_pair hpath hacyclic hreg h104 hinv hmono hhigh
                hm hk hkm hkThree hov).1)
      have hshape : A.Nonempty →
          M.PieceIsThree st.remaining A ∨ M.PieceIsFour st.remaining A := by
        intro hA
        rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep
          hinv hmono hA with htwo | hthree | hfour | hthirtyThree
        · obtain ⟨n, hAeq, hnTwo, _⟩ := htwo
          have hn : n ∈ st.remaining := by
            cases hstep with
            | @degTwo m _ hm _ =>
                have hmn : m = n := Finset.singleton_injective hAeq
                exact hmn ▸ hm
            | chooseDegThree _ _ _ => simp at hA
            | chooseAny _ _ _ _ => simp at hA
            | @cutSingle m hhigh _ =>
                have hnm : m = n := Finset.singleton_injective hAeq
                exact hnm ▸ hinv.focus_subset hhigh.1
            | @cutPair m k _ _ _ hkm _ _ =>
                have hcard := Finset.card_pair (Ne.symm hkm)
                rw [hAeq] at hcard
                simp at hcard
          exact False.elim (hnoTwo n hn (by
            rw [← M.pieceDegree_eq_degreeIn hpath hreg
              (show n ∈ A by rw [hAeq]; simp)]
            exact hnTwo))
        · exact Or.inl hthree
        · exact Or.inr hfour
        · exact False.elim (hnot hthirtyThree.1)
      intro entry hentry hnonempty
      rcases List.mem_cons.mp hentry with rfl | htail
      · exact hshape hnonempty
      · exact ih (hstep.upInvariant hinv)
          (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
          hnext hzero' entry htail hnonempty

end Boltzmann.Molecule.RawIncidence
