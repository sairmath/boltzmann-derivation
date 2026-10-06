module

public import Boltzmann.Molecule.Cutting.SigmaStep

/-!
# Identity (12.1)

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(3), printed pages
128 and 129:

> "In view of the initial and final values of `σ`, we then get
>   `#{4} − (#{2} + #{33A}) = σ_init = |M| − |M3| − #bond`,   (12.1)
> where `σ_init` is the initial value of `σ` (with final value `σ_fin = 0`)."

An execution of UP is recorded here together with the numbers of `{2}`, `{4}`
and `{33}` molecules it produces, and the balance of the increments proved in
`SigmaStep.lean` gives the left-hand equality of (12.1) for the state the
execution starts from.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- A legal execution of UP together with the numbers of `{2}`, `{4}` and `{33}`
molecules it produces.  `{3}` molecules are not counted because they do not
change `σ`. -/
inductive CountedRun (M : RawIncidence) :
    UpState M → UpState M → ℕ → ℕ → ℕ → Prop
  | nil (st : UpState M) : CountedRun M st st 0 0 0
  | bookkeeping {st st' fin : UpState M} {A : Finset M.Atom} {t f p : ℕ} :
      M.UpStep st A st' → A = ∅ →
      CountedRun M st' fin t f p → CountedRun M st fin t f p
  | cutTwo {st st' fin : UpState M} {A : Finset M.Atom} {t f p : ℕ}
      {n : M.Atom} :
      M.UpStep st A st' → A = {n} → M.degreeIn st.remaining n = 2 →
      CountedRun M st' fin t f p → CountedRun M st fin (t + 1) f p
  | cutThree {st st' fin : UpState M} {A : Finset M.Atom} {t f p : ℕ}
      {n : M.Atom} :
      M.UpStep st A st' → A = {n} → M.degreeIn st.remaining n = 3 →
      CountedRun M st' fin t f p → CountedRun M st fin t f p
  | cutFour {st st' fin : UpState M} {A : Finset M.Atom} {t f p : ℕ}
      {n : M.Atom} :
      M.UpStep st A st' → A = {n} → M.degreeIn st.remaining n = 4 →
      CountedRun M st' fin t f p → CountedRun M st fin t (f + 1) p
  | cutPair {st st' fin : UpState M} {A : Finset M.Atom} {t f p : ℕ}
      {m k : M.Atom} :
      M.UpStep st A st' → A = {m, k} → m ≠ k →
      CountedRun M st' fin t f p → CountedRun M st fin t f (p + 1)

/-- The `σ` balance of a counted execution. -/
theorem sigmaCount_of_countedRun (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {st fin : UpState M}
    {t f p : ℕ} (hrun : M.CountedRun st fin t f p) (hinv : M.UpInvariant st) :
    M.sigmaCount fin.remaining =
      M.sigmaCount st.remaining + (t : ℤ) + (p : ℤ) - (f : ℤ) := by
  classical
  induction hrun with
  | nil st => simp
  | @bookkeeping st st' fin A t f p hstep hA _ ih =>
      have hsig := M.sigmaCount_upStep hpath hacyclic hreg h104 hstep hinv
      have hcardA : A.card = 0 := by rw [hA]; simp
      have hkeep : M.sigmaCount st'.remaining = M.sigmaCount st.remaining := by
        rcases hsig with ⟨_, h⟩ | ⟨n, hn, _, _⟩ | ⟨m, k, hmk, hne, _⟩
        · exact h
        · rw [hn, Finset.card_singleton] at hcardA; omega
        · rw [hmk, Finset.card_pair hne] at hcardA; omega
      rw [ih (hstep.upInvariant hinv), hkeep]
  | @cutTwo st st' fin A t f p n hstep hA hdeg _ ih =>
      have hsig := M.sigmaCount_upStep hpath hacyclic hreg h104 hstep hinv
      have hstepEq : M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining + 1 := by
        have hcardA : A.card = 1 := by rw [hA]; simp
        rcases hsig with ⟨hEmpty, _⟩ | ⟨n', hn', _, hval⟩ | ⟨m, k, hmk, hne, _⟩
        · rw [hEmpty] at hcardA; simp at hcardA
        · have hnn : n' = n :=
            Finset.singleton_inj.mp (hn'.symm.trans hA)
          rw [hval, hnn, hdeg]
          omega
        · rw [hmk, Finset.card_pair hne] at hcardA; omega
      rw [ih (hstep.upInvariant hinv), hstepEq]
      push_cast
      omega
  | @cutThree st st' fin A t f p n hstep hA hdeg _ ih =>
      have hsig := M.sigmaCount_upStep hpath hacyclic hreg h104 hstep hinv
      have hstepEq : M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining := by
        have hcardA : A.card = 1 := by rw [hA]; simp
        rcases hsig with ⟨hEmpty, _⟩ | ⟨n', hn', _, hval⟩ | ⟨m, k, hmk, hne, _⟩
        · rw [hEmpty] at hcardA; simp at hcardA
        · have hnn : n' = n :=
            Finset.singleton_inj.mp (hn'.symm.trans hA)
          rw [hval, hnn, hdeg]
          omega
        · rw [hmk, Finset.card_pair hne] at hcardA; omega
      rw [ih (hstep.upInvariant hinv), hstepEq]
  | @cutFour st st' fin A t f p n hstep hA hdeg _ ih =>
      have hsig := M.sigmaCount_upStep hpath hacyclic hreg h104 hstep hinv
      have hstepEq : M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining - 1 := by
        have hcardA : A.card = 1 := by rw [hA]; simp
        rcases hsig with ⟨hEmpty, _⟩ | ⟨n', hn', _, hval⟩ | ⟨m, k, hmk, hne, _⟩
        · rw [hEmpty] at hcardA; simp at hcardA
        · have hnn : n' = n :=
            Finset.singleton_inj.mp (hn'.symm.trans hA)
          rw [hval, hnn, hdeg]
          omega
        · rw [hmk, Finset.card_pair hne] at hcardA; omega
      rw [ih (hstep.upInvariant hinv), hstepEq]
      push_cast
      omega
  | @cutPair st st' fin A t f p m k hstep hA hmk _ ih =>
      have hsig := M.sigmaCount_upStep hpath hacyclic hreg h104 hstep hinv
      have hstepEq : M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining + 1 := by
        have hcardA : A.card = 2 := by rw [hA]; exact Finset.card_pair hmk
        rcases hsig with ⟨hEmpty, _⟩ | ⟨n', hn', _, _⟩ | ⟨m', k', _, _, hval⟩
        · rw [hEmpty] at hcardA; simp at hcardA
        · rw [hn', Finset.card_singleton] at hcardA; omega
        · exact hval
      rw [ih (hstep.upInvariant hinv), hstepEq]
      push_cast
      omega

/-- **Identity (12.1).**  For a complete execution of UP, the number of `{4}`
molecules minus the numbers of `{2}` and `{33}` molecules is the initial value
of the counting functional. -/
theorem identity_twelve_one (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (h104 : M.NoTwoOvSegments) {st fin : UpState M} {t f p : ℕ}
    (hrun : M.CountedRun st fin t f p) (hinv : M.UpInvariant st)
    (hfin : fin.remaining = ∅) :
    (f : ℤ) - ((t : ℤ) + (p : ℤ)) = M.sigmaCount st.remaining := by
  have hbal := M.sigmaCount_of_countedRun hpath hacyclic hreg h104 hrun hinv
  rw [hfin, M.sigmaCount_empty hpath] at hbal
  omega

/-! ## The initial value of the counting functional -/

/-- The degree-3 atoms of a state, written `|M3|` in identity (12.1). -/
noncomputable def degreeThreeAtoms (M : RawIncidence) (S : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact S.filter fun a => M.degreeIn S a = 3

/-- When every atom has degree 3 or 4 the total degree is `4|M| − |M3|`, the
count the paper uses just before identity (12.1). -/
theorem degreeSum_of_degree_three_or_four (M : RawIncidence)
    {S : Finset M.Atom}
    (hdeg : ∀ a ∈ S, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4) :
    M.degreeSum S + (M.degreeThreeAtoms S).card = 4 * S.card := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun a => M.degreeIn S a = 3) (fun a => M.degreeIn S a)
  have hthree : ∑ a ∈ S.filter (fun a => M.degreeIn S a = 3),
      M.degreeIn S a = 3 * (M.degreeThreeAtoms S).card := by
    rw [Finset.sum_congr rfl (fun a ha => (Finset.mem_filter.mp ha).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hfour : ∑ a ∈ S.filter (fun a => ¬ M.degreeIn S a = 3),
      M.degreeIn S a = 4 * (S.filter fun a => ¬ M.degreeIn S a = 3).card := by
    rw [Finset.sum_congr rfl (fun a ha => ?_), Finset.sum_const, smul_eq_mul,
      mul_comm]
    obtain ⟨haS, hane⟩ := Finset.mem_filter.mp ha
    rcases hdeg a haS with h3 | h4
    · exact absurd h3 hane
    · exact h4
  have hcards := Finset.card_filter_add_card_filter_not (s := S)
    (fun a => M.degreeIn S a = 3)
  have hthreecard : (M.degreeThreeAtoms S).card =
      (S.filter fun a => M.degreeIn S a = 3).card := rfl
  unfold degreeSum
  omega

/-- **Identity (12.1) in full.**  For a complete execution of UP on a molecule
all of whose atoms have degree 3 or 4, the number of `{4}` molecules minus the
numbers of `{2}` and `{33}` molecules equals `|M| − |M3| − #bond`. -/
theorem identity_twelve_one_initial (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {fin : UpState M}
    {t f p : ℕ} (hrun : M.CountedRun (M.initialUpState) fin t f p)
    (hfin : fin.remaining = ∅)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4) :
    (f : ℤ) - ((t : ℤ) + (p : ℤ)) =
      (((Finset.univ : Finset M.Atom).card : ℤ)) -
        ((M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card : ℤ) -
        (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) := by
  classical
  have hinv : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have huniv : (M.initialUpState).remaining = (Finset.univ : Finset M.Atom) :=
    rfl
  have hbal := M.identity_twelve_one hpath hacyclic hreg h104 hrun hinv hfin
  have hsum := M.degreeSum_of_degree_three_or_four
    (S := (Finset.univ : Finset M.Atom)) (fun a _ => hdeg a)
  have hsig : M.sigmaCount (M.initialUpState).remaining =
      (M.degreeSum (Finset.univ : Finset M.Atom) : ℤ) -
        (M.stateBondCount (Finset.univ : Finset M.Atom) : ℤ) -
        3 * ((Finset.univ : Finset M.Atom).card : ℤ) := rfl
  rw [hbal, hsig]
  have hsum' : (M.degreeSum (Finset.univ : Finset M.Atom) : ℤ) +
      ((M.degreeThreeAtoms (Finset.univ : Finset M.Atom)).card : ℤ) =
        4 * (((Finset.univ : Finset M.Atom).card : ℤ)) := by
    exact_mod_cast hsum
  omega


end RawIncidence

end Boltzmann.Molecule
