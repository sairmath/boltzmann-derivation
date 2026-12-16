module

public import Boltzmann.Molecule.Cutting.Section15Select2

/-!
# Section 15 SELECT2: the clean-shortest-choice boundary

Locked source: arXiv:2408.07818v3, Definition 15.7(2)--(4), printed pages
182--183. Short connecting paths continue to carry original bond identities.
The shortest-pair argument below supplies the clean-interior condition used
by the finite executor; it does not insert that condition into the paper's
terminal specification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Section15BondPath

variable {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
  {A : Finset M.Atom}

/-- A contiguous original-bond subpath, with both endpoint positions
retained. Its edge identities are a restriction, not a newly chosen path. -/
def slice (p : M.Section15BondPath orientation A)
    (start stop : ℕ) (order : start ≤ stop) (bound : stop ≤ p.length) :
    M.Section15BondPath orientation A where
  length := stop - start
  vertex i := p.vertex ⟨start + i.val, by omega⟩
  bond i := p.bond ⟨start + i.val, by omega⟩
  within i := p.within _
  incident i := by
    have h := p.incident ⟨start + i.val, by omega⟩
    simpa only [Fin.castSucc_mk, Fin.succ_mk, Fin.val_castSucc, Fin.val_succ,
      Nat.add_assoc] using h
  noRepeatedBond := by
    intro i j hij
    have h := congrArg Fin.val (p.noRepeatedBond hij)
    apply Fin.ext
    dsimp only at h
    omega
  noRepeatedInterior := by
    intro i j hij
    rcases p.noRepeatedInterior _ _ hij with h | h | h
    · left
      have h := congrArg Fin.val h
      apply Fin.ext
      dsimp only at h
      omega
    · right; left
      dsimp only at h
      omega
    · right; right
      dsimp only at h
      omega

@[simp] theorem slice_length (p : M.Section15BondPath orientation A)
    (start stop : ℕ) (order : start ≤ stop) (bound : stop ≤ p.length) :
    (p.slice start stop order bound).length = stop - start := rfl

@[simp] theorem slice_first (p : M.Section15BondPath orientation A)
    (start stop : ℕ) (order : start ≤ stop) (bound : stop ≤ p.length) :
    (p.slice start stop order bound).first =
      p.vertex ⟨start, by omega⟩ := by
  dsimp only [first, slice]
  apply congrArg p.vertex
  apply Fin.ext
  simp

@[simp] theorem slice_last (p : M.Section15BondPath orientation A)
    (start stop : ℕ) (order : start ≤ stop) (bound : stop ≤ p.length) :
    (p.slice start stop order bound).last =
      p.vertex ⟨stop, by omega⟩ := by
  dsimp only [last, slice]
  apply congrArg p.vertex
  apply Fin.ext
  simp only [Fin.val_last]
  omega

end Section15BondPath

/-- Two different current sets admit a path of source length at most four.
No clean-interior or preselected-shortest-path premise is imposed. -/
def Section15Select2HasShortConnection (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (family : M.Section15Select2Family) : Prop :=
  ∃ U ∈ family, ∃ V ∈ family, U ≠ V ∧
    ∃ path : M.Section15BondPath orientation A,
      path.first ∈ U ∧ path.last ∈ V ∧ path.length ≤ 4

/-- Globally choose a closest pair. Any intermediate selected atom would
give a strictly shorter connection, either by the prefix or by the suffix.
Consequently this permitted shortest choice has a genuinely clean interior.
The argument keeps the original bonds of both subpaths. -/
theorem section15Select2_exists_clean_merge_of_short_connection
    (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (family : M.Section15Select2Family)
    (connected : M.Section15Select2HasShortConnection orientation A family) :
    ∃ next, M.Section15Select2MergeStep orientation A family next := by
  obtain ⟨U₀, hU₀, V₀, hV₀, hne₀, p₀, hp₀first, hp₀last, short₀⟩ := connected
  let eligible : ℕ → Prop := fun n =>
    ∃ U ∈ family, ∃ V ∈ family, U ≠ V ∧
      ∃ p : M.Section15BondPath orientation A,
        p.length = n ∧ p.first ∈ U ∧ p.last ∈ V
  have hex : ∃ n, eligible n :=
    ⟨p₀.length, U₀, hU₀, V₀, hV₀, hne₀, p₀, rfl, hp₀first, hp₀last⟩
  obtain ⟨U, hU, V, hV, hne, p, plen, first, last⟩ := Nat.find_spec hex
  have minimal : ∀ W ∈ family, ∀ T ∈ family, W ≠ T →
      ∀ q : M.Section15BondPath orientation A,
        q.first ∈ W → q.last ∈ T → p.length ≤ q.length := by
    intro W hW T hT hWT q qfirst qlast
    rw [plen]
    exact Nat.find_min' hex ⟨W, hW, T, hT, hWT, q, rfl, qfirst, qlast⟩
  have short : p.length ≤ 4 :=
    (minimal U₀ hU₀ V₀ hV₀ hne₀ p₀ hp₀first hp₀last).trans short₀
  have clean : Disjoint p.interior (M.section15Select2Support family) := by
    apply Finset.disjoint_left.mpr
    intro x hx hselected
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi := (Finset.mem_filter.mp hi).2
    obtain ⟨W, hW, hxW⟩ := (M.mem_section15Select2Support family _).mp hselected
    by_cases same : W = U
    · subst W
      let q := p.slice i.val p.length (by omega) le_rfl
      have qfirst : q.first = p.vertex i := by
        simp only [q, Section15BondPath.slice_first]
      have qlast : q.last = p.last := by
        change (p.slice i.val p.length _ _).last = p.last
        rw [Section15BondPath.slice_last]
        rfl
      have lower := minimal U hU V hV hne q (qfirst ▸ hxW) (qlast ▸ last)
      change p.length ≤ p.length - i.val at lower
      omega
    · let q := p.slice 0 i.val (Nat.zero_le _) (by omega)
      have qfirst : q.first = p.first := by
        change (p.slice 0 i.val _ _).first = p.first
        rw [Section15BondPath.slice_first]
        rfl
      have qlast : q.last = p.vertex i := by
        simp only [q, Section15BondPath.slice_last]
      have lower := minimal U hU W hW (Ne.symm same) q (qfirst ▸ first) (qlast ▸ hxW)
      change p.length ≤ i.val - 0 at lower
      omega
  exact ⟨_, .merge p hU hV hne ⟨first, last, minimal U hU V hV hne⟩ short clean⟩

/-- The literal stopping condition of Definition 15.7: no short connection
between two current sets and no nontrivial excursion outside their union.
This says nothing about the later proper-forest or rank estimates. -/
def Section15Select2Terminal (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (family : M.Section15Select2Family) : Prop :=
  ¬ M.Section15Select2HasShortConnection orientation A family ∧
    ∀ (path : M.Section15BondPath orientation A) (U : Finset M.Atom),
      U ∈ family → path.first ∈ U → path.last ∈ U → path.length ≤ 4 →
      Disjoint path.interior (M.section15Select2Support family) →
      path.interior = ∅

/-- Clean-choice termination is exactly the source stopping condition;
clean interiors have not weakened the required absence of short paths. -/
theorem section15Select2_cleanTerminal_iff_terminal
    (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (family : M.Section15Select2Family) :
    M.Section15Select2CleanTerminal orientation A family ↔
      M.Section15Select2Terminal orientation A family := by
  constructor
  · intro terminal
    refine ⟨?_, fun path _ hU first last short clean =>
      terminal.excursion_saturated path hU first last short clean⟩
    intro connected
    obtain ⟨next, step⟩ :=
      M.section15Select2_exists_clean_merge_of_short_connection
        orientation A family connected
    exact terminal.no_merge next step
  · rintro ⟨noConnection, saturated⟩ next step
    cases step with
    | merge step =>
        cases step with
        | @merge U V path hU hV hne shortest short _ =>
            exact noConnection ⟨U, hU, V, hV, hne, path,
              shortest.1, shortest.2.1, short⟩
    | excursion path hU first last short fresh clean _ =>
        exact Finset.not_nonempty_empty
          (saturated path _ hU first last short clean ▸ fresh)

/-- A genuine finite Definition-15.7 execution reaches its full short-path
stopping condition and retains the original seed on the original carrier. -/
theorem section15Select2_exists_terminal (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Y Z : Finset M.Atom)
    (hY : Y ⊆ A) (hZ : Z ⊆ A) :
    ∃ steps final,
      M.Section15Select2Run orientation A
        (M.section15Select2Initial (Z ∪ Y)) steps final ∧
      M.Section15Select2Terminal orientation A final ∧
      Z ∪ Y ⊆ M.section15Select2Support final ∧
      M.section15Select2Support final ⊆ A ∧
      (↑final : Set (Finset M.Atom)).Pairwise Disjoint ∧
      (M.section15Select2Support final).card ≤ (Z ∪ Y).card + 3 * steps.length := by
  obtain ⟨steps, final, run, terminal, seed, inside⟩ :=
    M.section15Select2_seed_execution orientation A Y Z hY hZ
  refine ⟨steps, final, run,
    (M.section15Select2_cleanTerminal_iff_terminal orientation A final).mp terminal,
    seed, inside, run.pairwise_disjoint (M.section15Select2Initial_pairwise_disjoint _), ?_⟩
  simpa only [M.section15Select2Initial_support] using run.support_card_le

end
end Boltzmann.Molecule.RawIncidence
