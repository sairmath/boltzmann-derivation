module

public import Boltzmann.Molecule.Cutting.Up

/-!
# The central TRANSDN loop on the original incidence carrier

Locked source: arXiv:2408.07818v3, Definition 15.5(1)--(3), printed page 182.
`Section15TransDnStep` records the literal cuts, the surviving atoms of the
whole molecule, and the ancestor set fixed for the current phase. The two
fixed input sets are `A` and `Q = X_0^+(A)`. They are not recomputed after a
cut. Adjacency is actual bond adjacency, and degrees are the existing
Definition 8.3 `degreeIn`, not an abstract degree supplied by a client.

This module proves progress when the current surviving atoms of `A` have
degrees between two and four, and proves a strict termination measure for
every legal step. It does NOT assert that the needed lower degree bound is
preserved, nor implement the final UP/DOWN calls of Definition 15.5(4).
In particular this is not a proof of Proposition 15.6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- A surviving ancestor set, including its anchor, in Definition 15.5(2). -/
def section15AncestorsIn (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : Finset M.Atom := by
  classical
  exact S.filter fun m => m = n ∨ M.Precedes n m

@[simp] theorem mem_section15AncestorsIn (M : RawIncidence)
    (S : Finset M.Atom) (n m : M.Atom) :
    m ∈ M.section15AncestorsIn S n ↔ m ∈ S ∧ (m = n ∨ M.Precedes n m) := by
  classical
  simp [section15AncestorsIn]

theorem section15AncestorsIn_subset (M : RawIncidence)
    (S : Finset M.Atom) (n : M.Atom) : M.section15AncestorsIn S n ⊆ S := by
  classical
  exact Finset.filter_subset _ _

/-- State of the central loop; `remaining` refers to the whole molecule. -/
structure Section15TransState (M : RawIncidence) where
  remaining : Finset M.Atom
  focus : Finset M.Atom

/-- The pair test in Definition 15.5(3), on surviving original atoms. -/
def Section15TransPartner (M : RawIncidence) (Q S : Finset M.Atom)
    (m p : M.Atom) : Prop :=
  p ∈ Q ∧ p ∈ S ∧ p ≠ m ∧ M.degreeIn S p = 3 ∧ M.BondAdjacent m p

/-- Literal legal transitions of Definition 15.5(1)--(3).
The degree-four guard keeps the fallback exactly as printed. -/
inductive Section15TransDnStep (M : RawIncidence) (A Q : Finset M.Atom) :
    M.Section15TransState → Finset M.Atom → M.Section15TransState → Prop
  | degTwo {st : M.Section15TransState} {n : M.Atom} :
      st.focus = ∅ → n ∈ A ∩ st.remaining → M.degreeIn st.remaining n = 2 →
      Section15TransDnStep M A Q st {n} ⟨st.remaining.erase n, ∅⟩
  | chooseThree {st : M.Section15TransState} {n : M.Atom} :
      st.focus = ∅ →
      (∀ m ∈ A ∩ st.remaining, M.degreeIn st.remaining m ≠ 2) →
      M.IsHighestIn ((A ∩ st.remaining).filter fun m =>
        M.degreeIn st.remaining m = 3) n →
      Section15TransDnStep M A Q st ∅
        ⟨st.remaining, M.section15AncestorsIn (A ∩ st.remaining) n⟩
  | chooseFour {st : M.Section15TransState} {n : M.Atom} :
      st.focus = ∅ →
      (∀ m ∈ A ∩ st.remaining, M.degreeIn st.remaining m = 4) →
      M.IsHighestIn (A ∩ st.remaining) n →
      Section15TransDnStep M A Q st ∅
        ⟨st.remaining, M.section15AncestorsIn (A ∩ st.remaining) n⟩
  | cutSingle {st : M.Section15TransState} {m : M.Atom} :
      M.IsLowestIn st.focus m →
      ¬ (M.degreeIn st.remaining m = 3 ∧
        ∃ p, M.Section15TransPartner Q st.remaining m p) →
      Section15TransDnStep M A Q st {m}
        ⟨st.remaining.erase m, st.focus.erase m⟩
  | cutPair {st : M.Section15TransState} {m p : M.Atom} :
      M.IsLowestIn st.focus m → M.degreeIn st.remaining m = 3 →
      M.Section15TransPartner Q st.remaining m p →
      Section15TransDnStep M A Q st {m, p}
        ⟨st.remaining \ {m, p}, st.focus \ {m, p}⟩

/-- The focus stays inside the uncut part of the fixed transversal set. -/
def Section15TransInvariant (M : RawIncidence) (A : Finset M.Atom)
    (st : M.Section15TransState) : Prop := st.focus ⊆ A ∩ st.remaining

/-- All states use the original carrier; a cut removes exactly its output. -/
theorem Section15TransDnStep.remaining_eq {M : RawIncidence}
    {A Q C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnStep A Q st C st') :
    st'.remaining = st.remaining \ C := by
  cases step <;> simp [Finset.sdiff_singleton_eq_erase]

/-- A legal cut contains only surviving atoms. -/
theorem Section15TransDnStep.cut_subset {M : RawIncidence}
    {A Q C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnStep A Q st C st')
    (inv : M.Section15TransInvariant A st) : C ⊆ st.remaining := by
  cases step with
  | degTwo _ hn _ => exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hn).2
  | chooseThree _ _ _ => exact Finset.empty_subset _
  | chooseFour _ _ _ => exact Finset.empty_subset _
  | cutSingle hlow _ =>
      exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (inv hlow.1)).2
  | cutPair hlow _ hp =>
      exact Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_inter.mp (inv hlow.1)).2,
          Finset.singleton_subset_iff.mpr hp.2.1⟩

/-- Only atoms in the fixed sets `A` and `Q` are cut by this loop. -/
theorem Section15TransDnStep.cut_subset_union {M : RawIncidence}
    {A Q C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnStep A Q st C st')
    (inv : M.Section15TransInvariant A st) : C ⊆ A ∪ Q := by
  cases step with
  | degTwo _ hn _ =>
      exact Finset.singleton_subset_iff.mpr
        (Finset.mem_union_left _ (Finset.mem_inter.mp hn).1)
  | chooseThree _ _ _ => exact Finset.empty_subset _
  | chooseFour _ _ _ => exact Finset.empty_subset _
  | cutSingle hlow _ =>
      exact Finset.singleton_subset_iff.mpr
        (Finset.mem_union_left _ (Finset.mem_inter.mp (inv hlow.1)).1)
  | cutPair hlow _ hp =>
      exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_inter.mp (inv hlow.1)).1,
          Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hp.1)⟩

/-- The finite-carrier focus invariant is preserved by each printed step. -/
theorem Section15TransDnStep.invariant {M : RawIncidence}
    {A Q C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnStep A Q st C st')
    (inv : M.Section15TransInvariant A st) : M.Section15TransInvariant A st' := by
  cases step with
  | degTwo _ _ _ => exact Finset.empty_subset _
  | chooseThree _ _ _ => exact M.section15AncestorsIn_subset _ _
  | chooseFour _ _ _ => exact M.section15AncestorsIn_subset _ _
  | cutSingle _ _ =>
      intro a ha
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
      obtain ⟨hA, hR⟩ := Finset.mem_inter.mp (inv hmem)
      exact Finset.mem_inter.mpr ⟨hA, Finset.mem_erase.mpr ⟨hne, hR⟩⟩
  | cutPair _ _ _ =>
      intro a ha
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hA, hR⟩ := Finset.mem_inter.mp (inv hmem)
      exact Finset.mem_inter.mpr ⟨hA, Finset.mem_sdiff.mpr ⟨hR, hnot⟩⟩

/-- Bookkeeping choices lower the phase bit; actual cuts lower cardinality. -/
def section15TransMeasure (M : RawIncidence) (st : M.Section15TransState) : ℕ := by
  classical
  exact 2 * st.remaining.card + if st.focus = ∅ then 1 else 0

/-- No infinite legal execution of the central TRANSDN loop is possible. -/
theorem Section15TransDnStep.measure_lt {M : RawIncidence}
    {A Q C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnStep A Q st C st')
    (inv : M.Section15TransInvariant A st) :
    M.section15TransMeasure st' < M.section15TransMeasure st := by
  classical
  cases step with
  | degTwo hf hn _ =>
      have hc := Finset.card_erase_add_one (Finset.mem_inter.mp hn).2
      simp only [section15TransMeasure, ite_eq_left hf]
      split <;> omega
  | @chooseThree n hf _ hn =>
      have hmem := Finset.mem_of_mem_filter n hn.1
      have hne : M.section15AncestorsIn (A ∩ st.remaining) n ≠ ∅ := by
        apply Finset.ne_empty_of_mem
        exact (M.mem_section15AncestorsIn _ n n).mpr ⟨hmem, Or.inl rfl⟩
      simp [section15TransMeasure, hf, hne]
  | @chooseFour n hf _ hn =>
      have hne : M.section15AncestorsIn (A ∩ st.remaining) n ≠ ∅ := by
        apply Finset.ne_empty_of_mem
        exact (M.mem_section15AncestorsIn _ n n).mpr ⟨hn.1, Or.inl rfl⟩
      simp [section15TransMeasure, hf, hne]
  | cutSingle hn _ =>
      have hc := Finset.card_erase_add_one (Finset.mem_inter.mp (inv hn.1)).2
      simp only [section15TransMeasure]
      split <;> split <;> omega
  | @cutPair m p hn _ _ =>
      have hc : (st.remaining \ {m, p}).card < st.remaining.card := by
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        exact ⟨m, (Finset.mem_inter.mp (inv hn.1)).2, by simp⟩
      simp only [section15TransMeasure]
      split <;> split <;> omega

/-- At a degree-valid state the literal algorithm cannot get stuck.
Preservation of these degree bounds is a separate physical cutting obligation. -/
theorem section15TransDn_progress (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (A Q : Finset M.Atom) (st : M.Section15TransState)
    (nonempty : (A ∩ st.remaining).Nonempty)
    (degrees : ∀ a ∈ A ∩ st.remaining,
      2 ≤ M.degreeIn st.remaining a ∧ M.degreeIn st.remaining a ≤ 4) :
    ∃ C st', M.Section15TransDnStep A Q st C st' := by
  classical
  by_cases hf : st.focus = ∅
  · by_cases htwo : ∃ a ∈ A ∩ st.remaining, M.degreeIn st.remaining a = 2
    · obtain ⟨a, ha, hd⟩ := htwo
      exact ⟨{a}, _, .degTwo hf ha hd⟩
    · have noTwo : ∀ a ∈ A ∩ st.remaining, M.degreeIn st.remaining a ≠ 2 := by
        intro a ha hd
        exact htwo ⟨a, ha, hd⟩
      by_cases hthree : ((A ∩ st.remaining).filter fun a =>
          M.degreeIn st.remaining a = 3).Nonempty
      · obtain ⟨n, hn⟩ := M.exists_isHighestIn acyclic hthree
        exact ⟨∅, _, .chooseThree hf noTwo hn⟩
      · obtain ⟨n, hn⟩ := M.exists_isHighestIn acyclic nonempty
        have allFour : ∀ a ∈ A ∩ st.remaining, M.degreeIn st.remaining a = 4 := by
          intro a ha
          have hd := degrees a ha
          have h2 := noTwo a ha
          have h3 : M.degreeIn st.remaining a ≠ 3 := by
            intro heq
            exact hthree ⟨a, Finset.mem_filter.mpr ⟨ha, heq⟩⟩
          omega
        exact ⟨∅, _, .chooseFour hf allFour hn⟩
  · obtain ⟨m, hm⟩ := M.exists_isLowestIn acyclic
      (Finset.nonempty_iff_ne_empty.mpr hf)
    by_cases pair : M.degreeIn st.remaining m = 3 ∧
        ∃ p, M.Section15TransPartner Q st.remaining m p
    · obtain ⟨hd, p, hp⟩ := pair
      exact ⟨{m, p}, _, .cutPair hm hd hp⟩
    · exact ⟨{m}, _, .cutSingle hm pair⟩

/-- A recorded finite execution, including the pre-cut state of each piece. -/
inductive Section15TransDnRun (M : RawIncidence) (A Q : Finset M.Atom) :
    M.Section15TransState → List (M.Section15TransState × Finset M.Atom) →
      M.Section15TransState → Prop
  | nil (st) : Section15TransDnRun M A Q st [] st
  | cons {st next fin C steps} :
      M.Section15TransDnStep A Q st C next → Section15TransDnRun M A Q next steps fin →
      Section15TransDnRun M A Q st ((st, C) :: steps) fin

/-- The phase bookkeeping as well as actual cuts obeys an explicit finite bound. -/
theorem Section15TransDnRun.length_le {M : RawIncidence}
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st) :
    steps.length + M.section15TransMeasure fin ≤ M.section15TransMeasure st := by
  induction run with
  | nil => simp
  | cons step _ ih =>
      have hnext := step.measure_lt inv
      have htail := ih (step.invariant inv)
      simp only [List.length_cons]
      omega

/-- The recorded literal cuts give precisely the final surviving set. -/
theorem Section15TransDnRun.remaining_fold {M : RawIncidence}
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin) :
    (steps.map Prod.snd).foldl (fun S C => S \ C) st.remaining = fin.remaining := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [← step.remaining_eq]
      exact ih

/-- Initial state before any atom has been cut, with no current phase. -/
def section15InitialTransState (M : RawIncidence) : M.Section15TransState :=
  ⟨Finset.univ, ∅⟩

/-- The initial focus invariant is established, not postulated. -/
theorem section15InitialTransState_invariant (M : RawIncidence)
    (A : Finset M.Atom) : M.Section15TransInvariant A M.section15InitialTransState :=
  Finset.empty_subset _

/-- The bookkeeping-inclusive length bound starts with the actual atom count. -/
theorem section15TransDn_initial_length_le (M : RawIncidence)
    {A Q : Finset M.Atom} {fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q M.section15InitialTransState steps fin) :
    steps.length ≤ 2 * M.atomCount + 1 := by
  have h := run.length_le (M.section15InitialTransState_invariant A)
  have hinit : M.section15TransMeasure M.section15InitialTransState =
      2 * M.atomCount + 1 := by
    simp [section15TransMeasure, section15InitialTransState]
  rw [hinit] at h
  omega

end

end Boltzmann.Molecule.RawIncidence
