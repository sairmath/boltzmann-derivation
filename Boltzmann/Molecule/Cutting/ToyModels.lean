module

public import Boltzmann.Molecule.Cutting.ToyBasic
public import Boltzmann.Molecule.Cutting.ToyComponents

/-!
# Section 11: toy models II and III and their legal cutting steps

Locked source: arXiv:2408.07818v3, printed pages 114–120,
Definitions 11.15, 11.17, 11.20, and 11.21.

The comparisons in (11.8) and (11.16) carry explicit positive constants.
The state machines below retain all surviving atoms and the fixed region of
a phase.  Their cuts use the project's `degreeIn`, finite cut carriers, and
`UpStep`.  In particular, the lower-phase pair in Definition 11.21 contains
one atom of each layer, never two lower atoms.

The transition definitions do not postulate elementarity, gains, or potential
identities.  Those are separate properties of executions.  No theorem in this
module asserts the numerical conclusions of Propositions 11.19 or 11.22.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Definition 11.15 and (11.8): the upper crossing set has at least two atoms,
there is at most one cross bond at each upper atom, and its induced component
count has the displayed positive lower ratio. -/
def ToyModelII (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
    (U D : Finset M.Atom) (rho : ℕ) (c : ℚ) : Prop :=
  M.ToyTwoLayerStructure orientation U D rho ∧
    M.ToyAtMostOneCross orientation U D ∧
      2 ≤ (M.toyX orientation U D).card ∧ 0 < c ∧
        c * (M.toyX orientation U D).card ≤
          (M.bondComponentNumber (M.toyX orientation U D) : ℚ)

/-- Definition 11.20 and (11.16): a positive fraction of the actual crossing
atoms have two cross bonds. -/
def ToyModelIII (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
    (U D : Finset M.Atom) (rho : ℕ) (c : ℚ) : Prop :=
  M.ToyTwoLayerStructure orientation U D rho ∧ 0 < c ∧
    c * (M.toyX orientation U D).card ≤
      ((M.toyTwoConnections orientation U D).card : ℚ)

/-- No-bottom closure in the current surviving molecule: only children that
still belong to that molecule must belong to the selected region. -/
def ToyNoBottomIn (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  A ⊆ S ∧ ∀ n ∈ A, ∀ m ∈ S, M.Parent n m → m ∈ A

/-- The finite atom carrier of an existing induced bond component. -/
noncomputable def toyBondComponentAtoms (M : RawIncidence) (S : Finset M.Atom)
    (component : M.BondComponent S) : Finset M.Atom := by
  classical
  exact (Finset.univ.filter fun n : M.AtomIn S =>
    M.atomBondComponent S n = component).image Subtype.val

/-- Taking the carrier of a component does not introduce any new atom. -/
theorem toyBondComponentAtoms_subset (M : RawIncidence) (S : Finset M.Atom)
    (component : M.BondComponent S) : M.toyBondComponentAtoms S component ⊆ S := by
  classical
  intro n hn
  obtain ⟨n', _, hn'⟩ := Finset.mem_image.mp hn
  exact hn' ▸ n'.2

/-- Stages distinguish the two-mark region of (1)–(4), degree-two cleanup,
and the one-mark components removed in (5). -/
inductive ToyThreeCompStage
  | selectRegion
  | twoMarkSweep
  | cleanup
  | oneMarkSweep
  deriving DecidableEq

/-- A configuration of Definition 11.17. `region` is fixed throughout its
sweep; the existing UP state records the finer descendant phase. -/
structure ToyThreeCompState (M : RawIncidence) where
  up : UpState M
  region : Finset M.Atom
  stage : ToyThreeCompStage

/-- Legal steps of Definition 11.17. Selection and cleanup are explicit.
Nonempty active-phase cuts are exactly existing UP cuts. -/
inductive ToyThreeCompStep (M : RawIncidence) :
    ToyThreeCompState M → Finset M.Atom → ToyThreeCompState M → Prop
  | select {st : ToyThreeCompState M} {A : Finset M.Atom} :
      st.stage = .selectRegion → st.up.focus = ∅ →
      M.ToyNoBottomIn st.up.remaining A →
      (M.bondSimpleGraph A).Preconnected →
      (A ∩ M.toyDegreeThreeAtoms st.up.remaining).card = 2 →
      ToyThreeCompStep M st ∅ ⟨st.up, A, .twoMarkSweep⟩
  | chooseThree {st : ToyThreeCompState M} {n : M.Atom} :
      (st.stage = .twoMarkSweep ∨ st.stage = .oneMarkSweep) →
      st.up.focus = ∅ →
      (∀ m ∈ st.up.remaining, M.degreeIn st.up.remaining m ≠ 2) →
      M.IsLowestIn
        ((st.up.remaining ∩ st.region).filter fun m =>
          M.degreeIn st.up.remaining m = 3) n →
      ToyThreeCompStep M st ∅
        ⟨⟨st.up.remaining, M.descendantsIn st.up.remaining n, {n}⟩,
          st.region, st.stage⟩
  | chooseAnyInOne {st : ToyThreeCompState M} {n : M.Atom} :
      st.stage = .oneMarkSweep → st.up.focus = ∅ →
      (∀ m ∈ st.up.remaining, M.degreeIn st.up.remaining m ≠ 2) →
      (∀ m ∈ st.up.remaining ∩ st.region, M.degreeIn st.up.remaining m ≠ 3) →
      M.IsLowestIn (st.up.remaining ∩ st.region) n →
      ToyThreeCompStep M st ∅
        ⟨⟨st.up.remaining, M.descendantsIn st.up.remaining n, {n}⟩,
          st.region, st.stage⟩
  | cutActive {st : ToyThreeCompState M} {A : Finset M.Atom} {up' : UpState M} :
      (st.stage = .twoMarkSweep ∨ st.stage = .oneMarkSweep) →
      st.up.focus.Nonempty → A.Nonempty → M.UpStep st.up A up' →
      ToyThreeCompStep M st A ⟨up', st.region, st.stage⟩
  | cutTwo {st : ToyThreeCompState M} {n : M.Atom} :
      (st.stage = .twoMarkSweep ∨ st.stage = .oneMarkSweep ∨ st.stage = .cleanup) →
      st.up.focus = ∅ → n ∈ st.up.remaining → M.degreeIn st.up.remaining n = 2 →
      ToyThreeCompStep M st {n}
        ⟨⟨st.up.remaining.erase n, ∅, ∅⟩, st.region, st.stage⟩
  | finishSweep {st : ToyThreeCompState M} :
      (st.stage = .twoMarkSweep ∨ st.stage = .oneMarkSweep) →
      st.up.focus = ∅ → st.up.remaining ∩ st.region = ∅ →
      ToyThreeCompStep M st ∅ ⟨⟨st.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩
  | chooseOneComponent {st : ToyThreeCompState M}
      {component : M.BondComponent st.up.remaining} :
      st.stage = .cleanup → st.up.focus = ∅ →
      (∀ m ∈ st.up.remaining, M.degreeIn st.up.remaining m ≠ 2) →
      (M.toyBondComponentAtoms st.up.remaining component ∩
        M.toyDegreeThreeAtoms st.up.remaining).card = 1 →
      ToyThreeCompStep M st ∅
        ⟨⟨st.up.remaining, ∅, ∅⟩,
          M.toyBondComponentAtoms st.up.remaining component, .oneMarkSweep⟩
  | finishCleanup {st : ToyThreeCompState M} :
      st.stage = .cleanup → st.up.focus = ∅ →
      (∀ m ∈ st.up.remaining, M.degreeIn st.up.remaining m ≠ 2) →
      (∀ component : M.BondComponent st.up.remaining,
        (M.toyBondComponentAtoms st.up.remaining component ∩
          M.toyDegreeThreeAtoms st.up.remaining).card ≠ 1) →
      ToyThreeCompStep M st ∅ ⟨⟨st.up.remaining, ∅, ∅⟩, ∅, .selectRegion⟩

/-- The initial upper state after the whole lower layer has been cut as free
in Proposition 11.19. The degree function therefore sees exactly `U`. -/
def toyThreeCompInitial (M : RawIncidence) (U : Finset M.Atom) :
    ToyThreeCompState M := ⟨⟨U, ∅, ∅⟩, ∅, .selectRegion⟩

/-- Every step has exactly the cut effect recorded by its cut carrier. -/
theorem ToyThreeCompStep.remaining_eq {st st' : ToyThreeCompState M}
    {A : Finset M.Atom} (h : M.ToyThreeCompStep st A st') :
    st'.up.remaining = st.up.remaining \ A := by
  classical
  cases h with
  | select _ _ _ _ _ => simp
  | chooseThree _ _ _ _ => simp
  | chooseAnyInOne _ _ _ _ _ => simp
  | cutActive _ _ _ hstep =>
      cases hstep <;> simp [Finset.sdiff_singleton_eq_erase]
  | cutTwo _ _ _ _ => simp [Finset.sdiff_singleton_eq_erase]
  | finishSweep _ _ _ => simp
  | chooseOneComponent _ _ _ _ => simp
  | finishCleanup _ _ _ _ => simp

/-- A whole execution of Definition 11.17, preserving each cut identity. -/
inductive ToyThreeCompRun (M : RawIncidence) : ToyThreeCompState M →
    List (ToyThreeCompState M × Finset M.Atom) → ToyThreeCompState M → Prop
  | nil (st : ToyThreeCompState M) : ToyThreeCompRun M st [] st
  | cons {st st' fin : ToyThreeCompState M} {A : Finset M.Atom}
      {steps : List (ToyThreeCompState M × Finset M.Atom)} :
      M.ToyThreeCompStep st A st' → M.ToyThreeCompRun st' steps fin →
      ToyThreeCompRun M st ((st, A) :: steps) fin

/-- The two stages in Definition 11.21. The upper stage is the existing UP. -/
inductive ToyTwoConnStage
  | lower
  | upper
  deriving DecidableEq

/-- Definition 11.21 uses the existing state carrier, with an ancestor focus
in the lower stage and a descendant focus in the upper stage. -/
structure ToyTwoConnState (M : RawIncidence) where
  up : UpState M
  stage : ToyTwoConnStage

/-- The parent in Definition 11.21(3) must lie in the upper layer, survive,
and have degree three in the actual current state. -/
def ToyUpperThreeParent (M : RawIncidence) (S U : Finset M.Atom)
    (m : M.Atom) : Prop :=
  ∃ p ∈ S ∩ U, M.Parent p m ∧ M.degreeIn S p = 3

/-- Legal steps of Definition 11.21. Highest/lowest and ancestor/descendant
are reversed explicitly in the lower stage; no assertion about a nonexistent
DOWN implementation is used. -/
inductive ToyTwoConnStep (M : RawIncidence) (U D : Finset M.Atom) :
    ToyTwoConnState M → Finset M.Atom → ToyTwoConnState M → Prop
  | lowerTwo {st : ToyTwoConnState M} {n : M.Atom} :
      st.stage = .lower → st.up.focus = ∅ → n ∈ st.up.remaining ∩ D →
      M.degreeIn st.up.remaining n = 2 →
      ToyTwoConnStep M U D st {n} ⟨⟨st.up.remaining.erase n, ∅, ∅⟩, .lower⟩
  | lowerChooseThree {st : ToyTwoConnState M} {n : M.Atom} :
      st.stage = .lower → st.up.focus = ∅ →
      (∀ m ∈ st.up.remaining ∩ D, M.degreeIn st.up.remaining m ≠ 2) →
      M.IsHighestIn ((st.up.remaining ∩ D).filter fun m =>
        M.degreeIn st.up.remaining m = 3) n →
      ToyTwoConnStep M U D st ∅
        ⟨⟨st.up.remaining, (st.up.remaining ∩ D) ∩ M.ancestorsOf n, {n}⟩, .lower⟩
  | lowerChooseAny {st : ToyTwoConnState M} {n : M.Atom} :
      st.stage = .lower → st.up.focus = ∅ →
      (∀ m ∈ st.up.remaining ∩ D, M.degreeIn st.up.remaining m ≠ 2) →
      (∀ m ∈ st.up.remaining ∩ D, M.degreeIn st.up.remaining m ≠ 3) →
      M.IsHighestIn (st.up.remaining ∩ D) n →
      ToyTwoConnStep M U D st ∅
        ⟨⟨st.up.remaining, (st.up.remaining ∩ D) ∩ M.ancestorsOf n, {n}⟩, .lower⟩
  | lowerSingle {st : ToyTwoConnState M} {m : M.Atom} :
      st.stage = .lower → M.IsLowestIn st.up.focus m →
      ¬ (M.degreeIn st.up.remaining m = 3 ∧
        M.ToyUpperThreeParent st.up.remaining U m) →
      ToyTwoConnStep M U D st {m}
        ⟨⟨st.up.remaining.erase m, st.up.focus.erase m, st.up.anchor⟩, .lower⟩
  | lowerPair {st : ToyTwoConnState M} {m p : M.Atom} :
      st.stage = .lower → M.IsLowestIn st.up.focus m →
      M.degreeIn st.up.remaining m = 3 → p ∈ st.up.remaining ∩ U →
      M.Parent p m → M.degreeIn st.up.remaining p = 3 →
      ToyTwoConnStep M U D st {m, p}
        ⟨⟨st.up.remaining \ {m, p}, st.up.focus \ {m, p}, st.up.anchor⟩, .lower⟩
  | finishLower {st : ToyTwoConnState M} :
      st.stage = .lower → st.up.focus = ∅ → st.up.remaining ∩ D = ∅ →
      ToyTwoConnStep M U D st ∅ ⟨⟨st.up.remaining, ∅, ∅⟩, .upper⟩
  | upper {st : ToyTwoConnState M} {A : Finset M.Atom} {up' : UpState M} :
      st.stage = .upper → M.UpStep st.up A up' →
      ToyTwoConnStep M U D st A ⟨up', .upper⟩

/-- The algorithm starts on the uncut molecule and first works in the lower
layer, as required by Definition 11.21. -/
def toyTwoConnInitial (M : RawIncidence) : ToyTwoConnState M :=
  ⟨M.initialUpState, .lower⟩

/-- The surviving state after every transition is precisely the old state
minus its recorded cut atoms. -/
theorem ToyTwoConnStep.remaining_eq {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (h : M.ToyTwoConnStep U D st A st') :
    st'.up.remaining = st.up.remaining \ A := by
  classical
  cases h with
  | lowerTwo _ _ _ _ => simp [Finset.sdiff_singleton_eq_erase]
  | lowerChooseThree _ _ _ _ => simp
  | lowerChooseAny _ _ _ _ _ => simp
  | lowerSingle _ _ _ => simp [Finset.sdiff_singleton_eq_erase]
  | lowerPair _ _ _ _ _ _ => rfl
  | finishLower _ _ _ => simp
  | upper _ hstep => cases hstep <;> simp [Finset.sdiff_singleton_eq_erase]

/-- A finite recording of the actual choices and cuts in Definition 11.21. -/
inductive ToyTwoConnRun (M : RawIncidence) (U D : Finset M.Atom) :
    ToyTwoConnState M → List (ToyTwoConnState M × Finset M.Atom) →
      ToyTwoConnState M → Prop
  | nil (st : ToyTwoConnState M) : ToyTwoConnRun M U D st [] st
  | cons {st st' fin : ToyTwoConnState M} {A : Finset M.Atom}
      {steps : List (ToyTwoConnState M × Finset M.Atom)} :
      M.ToyTwoConnStep U D st A st' → M.ToyTwoConnRun U D st' steps fin →
      ToyTwoConnRun M U D st ((st, A) :: steps) fin

/-- At every lower-phase configuration, all focused atoms survive in the
lower layer. This invariant is independent of the eventual counting claims. -/
def ToyTwoConnLowerInvariant (M : RawIncidence) (D : Finset M.Atom)
    (st : ToyTwoConnState M) : Prop :=
  st.stage = .lower ∧ st.up.focus ⊆ st.up.remaining ∩ D

/-- Every lower transition that remains in the lower stage preserves the
actual lower focus carrier. -/
theorem ToyTwoConnStep.lowerInvariant {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (hstep : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnLowerInvariant D st) (hstage : st'.stage = .lower) :
    M.ToyTwoConnLowerInvariant D st' := by
  classical
  refine ⟨hstage, ?_⟩
  cases hstep with
  | lowerTwo _ _ _ _ => simp
  | lowerChooseThree _ _ _ _ => exact Finset.inter_subset_left
  | lowerChooseAny _ _ _ _ _ => exact Finset.inter_subset_left
  | lowerSingle _ _ _ =>
      intro n hn
      obtain ⟨hne, hnfocus⟩ := Finset.mem_erase.mp hn
      obtain ⟨hnS, hnD⟩ := Finset.mem_inter.mp (hinv.2 hnfocus)
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hnS⟩, hnD⟩
  | lowerPair _ _ _ _ _ _ =>
      intro n hn
      obtain ⟨hnfocus, hnA⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hnS, hnD⟩ := Finset.mem_inter.mp (hinv.2 hnfocus)
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hnS, hnA⟩, hnD⟩
  | finishLower _ _ _ => cases hstage
  | upper hu _ => exact False.elim (ToyTwoConnStage.noConfusion (hinv.1.symm.trans hu))

/-- The lower phase counts surviving lower atoms, with one unit for its
choice step. Every lower cut removes a focused lower atom. -/
noncomputable def toyTwoConnLowerMeasure (M : RawIncidence)
    (D : Finset M.Atom) (st : ToyTwoConnState M) : ℕ := by
  classical
  exact 2 * (st.up.remaining ∩ D).card + if st.up.focus = ∅ then 1 else 0

/-- All transitions wholly inside the lower stage strictly decrease its
termination measure. -/
theorem ToyTwoConnStep.lowerMeasure_lt {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (hstep : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnLowerInvariant D st) (hstage : st'.stage = .lower) :
    M.toyTwoConnLowerMeasure D st' < M.toyTwoConnLowerMeasure D st := by
  classical
  cases hstep with
  | @lowerTwo n _ hf hn _ =>
      have hlt : (st.up.remaining.erase n ∩ D).card < (st.up.remaining ∩ D).card := by
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset ?_).mpr
        · exact ⟨n, hn, by simp⟩
        · intro x hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
      simp only [toyTwoConnLowerMeasure, ite_eq_left hf]
      split <;> omega
  | @lowerChooseThree n _ hf _ hn =>
      have hnR := Finset.mem_filter.mp hn.1 |>.1
      have hfocus : (st.up.remaining ∩ D) ∩ M.ancestorsOf n ≠ ∅ := by
        exact Finset.nonempty_iff_ne_empty.mp
          ⟨n, Finset.mem_inter.mpr ⟨hnR, M.self_mem_ancestorsOf n⟩⟩
      simp only [toyTwoConnLowerMeasure, ite_eq_left hf, ite_eq_right hfocus]
      omega
  | @lowerChooseAny n _ hf _ _ hn =>
      have hfocus : (st.up.remaining ∩ D) ∩ M.ancestorsOf n ≠ ∅ := by
        exact Finset.nonempty_iff_ne_empty.mp
          ⟨n, Finset.mem_inter.mpr ⟨hn.1, M.self_mem_ancestorsOf n⟩⟩
      simp only [toyTwoConnLowerMeasure, ite_eq_left hf, ite_eq_right hfocus]
      omega
  | @lowerSingle m _ hm _ =>
      have hmR := hinv.2 hm.1
      have hlt : (st.up.remaining.erase m ∩ D).card < (st.up.remaining ∩ D).card := by
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset ?_).mpr
        · exact ⟨m, hmR, by simp⟩
        · intro x hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
      simp only [toyTwoConnLowerMeasure]
      split <;> split <;> omega
  | @lowerPair m p _ hm _ _ _ _ =>
      have hmR := hinv.2 hm.1
      have hlt : ((st.up.remaining \ {m, p}) ∩ D).card <
          (st.up.remaining ∩ D).card := by
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset ?_).mpr
        · exact ⟨m, hmR, by simp⟩
        · intro x hx
          exact Finset.mem_inter.mpr ⟨Finset.sdiff_subset (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
      simp only [toyTwoConnLowerMeasure]
      split <;> split <;> omega
  | finishLower _ _ _ => cases hstage
  | upper hu _ => exact False.elim (ToyTwoConnStage.noConfusion (hinv.1.symm.trans hu))

/-- A nonempty lower layer admits the next source-prescribed transition.
Degree-two cuts take priority, then a highest anchor is chosen, and inside
its ancestor phase a lowest remaining atom is cut with its eligible upper
parent whenever that option exists. -/
theorem toyTwoConn_exists_lowerStep (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (U D : Finset M.Atom)
    (st : ToyTwoConnState M) (hinv : M.ToyTwoConnLowerInvariant D st)
    (hne : (st.up.remaining ∩ D).Nonempty) :
    ∃ A st', M.ToyTwoConnStep U D st A st' ∧ st'.stage = .lower := by
  classical
  by_cases hf : st.up.focus = ∅
  · by_cases htwo : ∃ n ∈ st.up.remaining ∩ D, M.degreeIn st.up.remaining n = 2
    · obtain ⟨n, hn, hd⟩ := htwo
      exact ⟨{n}, _, ToyTwoConnStep.lowerTwo hinv.1 hf hn hd, rfl⟩
    · have hnoTwo : ∀ n ∈ st.up.remaining ∩ D, M.degreeIn st.up.remaining n ≠ 2 :=
        fun n hn hd => htwo ⟨n, hn, hd⟩
      by_cases hthree : ((st.up.remaining ∩ D).filter fun n =>
          M.degreeIn st.up.remaining n = 3).Nonempty
      · obtain ⟨n, hn⟩ := M.exists_isHighestIn hacyclic hthree
        exact ⟨∅, _, ToyTwoConnStep.lowerChooseThree hinv.1 hf hnoTwo hn, rfl⟩
      · have hnoThree : ∀ n ∈ st.up.remaining ∩ D,
            M.degreeIn st.up.remaining n ≠ 3 := by
          intro n hn hd
          exact hthree ⟨n, Finset.mem_filter.mpr ⟨hn, hd⟩⟩
        obtain ⟨n, hn⟩ := M.exists_isHighestIn hacyclic hne
        exact ⟨∅, _, ToyTwoConnStep.lowerChooseAny hinv.1 hf hnoTwo hnoThree hn, rfl⟩
  · obtain ⟨m, hm⟩ := M.exists_isLowestIn hacyclic (Finset.nonempty_iff_ne_empty.mpr hf)
    by_cases hp : M.degreeIn st.up.remaining m = 3 ∧
        M.ToyUpperThreeParent st.up.remaining U m
    · obtain ⟨hmd, p, hpS, hpm, hpd⟩ := hp
      exact ⟨{m, p}, _, ToyTwoConnStep.lowerPair hinv.1 hm hmd hpS hpm hpd, rfl⟩
    · exact ⟨{m}, _, ToyTwoConnStep.lowerSingle hinv.1 hm hp, rfl⟩

/-- Appending recorded executions preserves every transition. -/
theorem ToyTwoConnRun.append {U D : Finset M.Atom}
    {st mid fin : ToyTwoConnState M}
    {left right : List (ToyTwoConnState M × Finset M.Atom)}
    (hleft : M.ToyTwoConnRun U D st left mid)
    (hright : M.ToyTwoConnRun U D mid right fin) :
    M.ToyTwoConnRun U D st (left ++ right) fin := by
  induction hleft with
  | nil => exact hright
  | cons hstep _ ih => exact ToyTwoConnRun.cons hstep (ih hright)

/-- The actual lower phase terminates. No geometric or counting conclusion
is an input to this finite execution theorem. -/
theorem toyTwoConn_exists_lowerRun (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (U D : Finset M.Atom)
    (st : ToyTwoConnState M) (hinv : M.ToyTwoConnLowerInvariant D st) :
    ∃ steps fin, M.ToyTwoConnRun U D st steps fin ∧
      M.ToyTwoConnLowerInvariant D fin ∧ fin.up.remaining ∩ D = ∅ ∧
        fin.up.focus = ∅ := by
  classical
  generalize hmeasure : M.toyTwoConnLowerMeasure D st = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hempty : st.up.remaining ∩ D = ∅
      · have hf : st.up.focus = ∅ := Finset.subset_empty.mp (hempty ▸ hinv.2)
        exact ⟨[], st, ToyTwoConnRun.nil st, hinv, hempty, hf⟩
      · obtain ⟨A, st', hstep, hstage⟩ := M.toyTwoConn_exists_lowerStep
          hacyclic U D st hinv (Finset.nonempty_iff_ne_empty.mpr hempty)
        have hlt : M.toyTwoConnLowerMeasure D st' < fuel := by
          rw [← hmeasure]
          exact hstep.lowerMeasure_lt hinv hstage
        obtain ⟨steps, fin, hrun, hfin⟩ := ih _ hlt st'
          (hstep.lowerInvariant hinv hstage) rfl
        exact ⟨(st, A) :: steps, fin, ToyTwoConnRun.cons hstep hrun, hfin⟩

/-- Existing UP executions are exactly legal upper-stage executions of
Definition 11.21(4), with the original cut carriers preserved. -/
theorem ToyUpRun.to_twoConnUpper {U D : Finset M.Atom}
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) :
    M.ToyTwoConnRun U D ⟨st, .upper⟩
      (steps.map fun entry => (⟨entry.1, .upper⟩, entry.2)) ⟨fin, .upper⟩ := by
  induction hrun with
  | nil => exact ToyTwoConnRun.nil _
  | cons hstep _ ih => exact ToyTwoConnRun.cons (ToyTwoConnStep.upper rfl hstep) ih

/-- Definition 11.21 has a complete finite execution, first cutting the
lower layer in the source's reversed order and then finishing with UP. -/
theorem toyTwoConn_exists_complete_run (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (U D : Finset M.Atom) :
    ∃ steps fin, M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin ∧
      fin.up.remaining = ∅ := by
  classical
  obtain ⟨lowerSteps, mid, hlower, hinv, hempty, hfocus⟩ :=
    M.toyTwoConn_exists_lowerRun hacyclic U D M.toyTwoConnInitial
      ⟨rfl, by simp [toyTwoConnInitial, initialUpState]⟩
  let startUpper : UpState M := ⟨mid.up.remaining, ∅, ∅⟩
  have hupperInv : M.UpInvariant startUpper :=
    ⟨by simp [startUpper], Or.inl ⟨rfl, rfl⟩,
      fun n hn => False.elim ((Finset.singleton_ne_empty n) hn.symm)⟩
  obtain ⟨fin, hreach, hfin⟩ := M.exists_terminal_upRun hacyclic startUpper hupperInv
  obtain ⟨upperSteps, hupper⟩ := M.toyUpRun_of_upReaches hreach
  have hs : M.ToyTwoConnStep U D mid ∅ ⟨startUpper, .upper⟩ :=
    ToyTwoConnStep.finishLower hinv.1 hfocus hempty
  exact ⟨lowerSteps ++ (mid, ∅) ::
      upperSteps.map (fun entry => (⟨entry.1, .upper⟩, entry.2)),
    ⟨fin, .upper⟩, hlower.append (ToyTwoConnRun.cons hs hupper.to_twoConnUpper), hfin⟩

end Boltzmann.Molecule.RawIncidence
