module

public import Boltzmann.Molecule.Recollision

/-!
# First entry and first exit

Locked source: arXiv:2408.07818v3.  The paper writes out the same
finite-graph step twice.  This file proves the entry/exit part of it, in a
bond-carrying form, so that the two bonds it produces are the bond
identities the path actually traverses.

Printed page 123, inside the proof of Proposition 11.24:

> "Finally, consider each of the `rho'' = v_{lD}^*` particle lines that is
> connected to either a particle line in in `r(M_{lU-1})` or to a cycle
> within `M_[lD:lU)`, say `p`.  By definition there exists a path going from
> an atom on `p` to an atom on either a cycle or another particle line in
> `r(M_{lU-1})`.  This path must enter `M_{lD}`, because the above-stated
> property of `p` will not hold without layer `lD`; moreover it also must
> exist `M_{lD}` (including exiting `M_D` when getting onto another particle
> line in `r(M_{lU-1})`), because `M_D` by itself does not contain a cycle.
> By considering the first entry and first exit at `M_D`, we obtain two bonds
> between `M_U` and `M_D` that are connected within `M_D`; moreover the first
> entry bond must be connected to `p` via `M_(lD:lU)`, and is thus in
> bijection with `p`.  This proves the desired result, namely the existence
> of at least `rho''` bonds between `M_U` and `M_D`, each of which being
> connected to another by a path within `M_D`."

Printed page 149, inside the proof of Proposition 12.15(3c):

> "Since `p ~_{zD} p'`, we consider a path going from an atom on `p` to an
> atom on `p'` within `M~_[zD:z0]`.  This path must enter `zD` because
> `p !~_z p'` for the layer `z > zD`; moreover, it must then exit `zD`
> because in the end it reaches `p'` which contains an atom in either
> `M~_(zD:zU)` or `M~_{zU}`.
>
> Consider the first entry and first exit to `M~_{zD}`, then we can find two
> bonds `e` and `e'` such that (i) each has only one endpoint in `M~_{zD}`
> and these two endpoints (say `n` and `n'`) belong to the same component `X`
> of `M~_{zD}` before Option 1, (ii) either `e` belongs to `p` or the other
> endpoint of `e` belongs to `Z`, and (iii) either `e'` belongs to `p'` or
> the other endpoint of `e'` belongs to a component `Z1` of `M~_(zD:zU)`
> other than `Z` (which may or may not be `W`).  See Figure 55."

The same page also records the variant in which the two bonds are distinct:

> "Finally, if the above `p'` does not exist, then `p` must form a cycle.  In
> this case, using this cycle within `M~_[zD:z0]` and note that `M~_{zD}`
> itself is a forest, we can still find the `e` and `e'` satisfying (a)-(c)
> above with `e != e'`, except that it is now possible to have `Z1 = Z`; but
> this does not affect the proof, and the same arguments as above then proves
> (3c)."

## What this file contains

Only the finite-graph content, for an arbitrary atom set `D` in place of
`M_D` or `M~_{zD}`.

A walk here carries the bonds it traverses: `eeIsBondWalk` is a first atom
together with a list of steps, each step recording one `M.BondEdge` and the
atom that bond leads to.  Two parallel bonds between the same two atoms are
different steps, so the entry and exit bonds below are the bond identities
the walk used, not merely some bonds with the right endpoints.

* `eeAtomAt` and `eeBondAt` read a walk positionally, so that the printed
  "first entry" and "first exit" are least natural numbers.
* `ee_exists_entry_exit` is the printed argument at the level of atoms: take
  the least index `i` at which the walk lies in `D`, then the least index
  `m > i` at which it lies outside `D` again, and put `j = m - 1`.  Every
  index below `i` lies outside `D`, every index from `i` to `j` lies in `D`,
  and consecutive entries are bond-adjacent, so the entry atom and the exit
  atom lie in one component of `D`.
* `ee_exists_crossing_bonds` reads off the two traversed bonds at the entry
  and the exit step; `eeCrossesAt` records the printed clause (i), "each has
  only one endpoint in `M~_{zD}`".
* `ee_forest_no_closed_walk` is the printed "`M_D` by itself does not
  contain a cycle": in a forest `D`, a walk whose atoms all lie in `D` and
  which never leaves an atom by the bond it arrived on cannot return to its
  first atom.  It is proved from `recollisionNumber hbond D = 0` through the
  rooted spanning forest that `recollisionCardMap` selects.
* `ee_exists_crossing_bonds_of_forest` is the printed `e != e'` clause, with
  the printed reason: `M~_{zD}` itself is a forest.  Its second hypothesis
  is that the walk never leaves an atom by the bond it arrived on, which
  holds of the printed cycle because a cycle traverses no bond twice.
  `ee_exists_crossing_bonds_of_cycle` specialises it to a closed walk, where
  the printed "it must then exit" is free.
* `ee_exists_crossing_bonds_of_nodup` is an auxiliary variant for a walk
  that repeats no atom; it applies to the printed simple path, never to the
  printed cycle, which is closed.
* `ee_reachable_walk` and `ee_reachable_walk_within` build a bond walk out of
  a connectivity hypothesis, the latter from `SameBondComponentWithin` on a
  larger atom set, so that a caller holding the printed "`p ~_{zD} p'`" can
  supply the path.
* `ee_exists_crossing_bonds_within` is the printed "we obtain two bonds
  between `M_U` and `M_D`" for a walk contained in an ambient atom set `S`:
  each crossing bond has its inner endpoint in `D` and its outer endpoint in
  `S \ D`.
* `ee_prefix_sameComponent_outside` is the second alternative of printed
  clause (ii): the outer endpoint of the first entry bond is joined to the
  first atom of the walk by a stretch of the walk that never meets `D`.

Nothing here refers to layers, particle lines or cycles: which atom set plays
the role of `M_D`, and why the walk starts and ends outside it, is supplied
by the caller.

## What is not proved here

1. Printed clause (iii) of page 149 - "either `e'` belongs to `p'` or the
   other endpoint of `e'` belongs to a component `Z1` of `M~_(zD:zU)` other
   than `Z`" - is not proved, and neither is the `Z1 != Z` / `Z1 = Z`
   distinction or the parenthetical "(which may or may not be `W`)".  After
   the first exit the walk may re-enter `D`, so nothing about the far side
   of the exit bond follows from the first-exit index alone.
2. Page 123's "moreover the first entry bond must be connected to `p` via
   `M_(lD:lU)`, and is thus in bijection with `p`. ... the existence of at
   least `rho''` bonds between `M_U` and `M_D`" is not proved: there is no
   map from particle lines to entry bonds, no injectivity and no cardinality
   statement anywhere in this file.  `ee_exists_crossing_bonds_within` only
   places the two outer endpoints in `S \ D` for an ambient atom set `S`
   given by the caller; it does not identify `S \ D` with the printed
   `M_U`.
3. The printed justifications "This path must enter `M_{lD}`" and "it must
   then exit" are hypotheses here (`hmeet`, `hstart`, `hend`), not theorems.
   For page 149 the printed reasons are layer-theoretic facts about `S`,
   `S2` and `~_z`, which this file does not import.  For page 123 the
   printed reason for exiting is acyclicity of `M_D`; that argument is
   available here as `ee_forest_no_closed_walk` and is used by
   `ee_exists_crossing_bonds_of_cycle`, but a caller whose walk is not
   closed must still supply `hend`.
4. The hypothesis that the walk never leaves an atom by the bond it arrived
   on (`eeNoBacktrack`) is supplied by the caller.  This file contains no
   extraction of a simple path, or of a non-backtracking walk, from an
   arbitrary walk, so `ee_reachable_walk` alone does not feed the forest
   variant.
5. The temporal qualifier "belong to the same component `X` of `M~_{zD}`
   before Option 1" is unmodelled: `D` is a fixed atom set, and which set it
   is is left to the caller.
6. No other module of this repository imports this one, so nothing printed
   is discharged by it downstream; in particular `P1124EntryData` and
   `P1124FirstExit` in `Boltzmann/Molecule/Cutting/Proposition1124.lean`
   still carry the step as assumptions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ### Traversed bonds -/

/-- The bond identity `bond` has `a` and `b` as its two endpoints, in one
orientation or the other.  This is `BondConnectsWithin` read without an
ambient atom set: the bond identity is retained, so two parallel bonds
between the same two atoms stay distinct. -/
def eeJoins (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (bond : M.BondEdge) (a b : M.Atom) : Prop :=
  (hbond.parentAtom bond = a ∧ hbond.childAtom bond = b) ∨
    (hbond.parentAtom bond = b ∧ hbond.childAtom bond = a)

/-- Traversal direction is immaterial. -/
theorem ee_joins_symm {hbond : M.BondOrientationWellFormed}
    {bond : M.BondEdge} {a b : M.Atom} (h : M.eeJoins hbond bond a b) :
    M.eeJoins hbond bond b a :=
  h.symm

/-- A traversed bond makes its two endpoints bond-adjacent. -/
theorem ee_bondAdjacent_of_joins {hbond : M.BondOrientationWellFormed}
    {bond : M.BondEdge} {a b : M.Atom} (h : M.eeJoins hbond bond a b) :
    M.BondAdjacent a b := by
  rcases h with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · exact Or.inl ((hbond.parent_iff_exists_bondEdge a b).mpr
      ⟨bond, hp.symm, hc.symm⟩)
  · exact Or.inr ((hbond.parent_iff_exists_bondEdge b a).mpr
      ⟨bond, hp.symm, hc.symm⟩)

/-- Bond adjacency is traversed by at least one bond identity. -/
theorem ee_exists_joins (hbond : M.BondOrientationWellFormed) {a b : M.Atom}
    (h : M.BondAdjacent a b) :
    ∃ bond : M.BondEdge, M.eeJoins hbond bond a b := by
  rcases h with hp | hp
  · obtain ⟨bond, ha, hb⟩ := (hbond.parent_iff_exists_bondEdge a b).mp hp
    exact ⟨bond, Or.inl ⟨ha.symm, hb.symm⟩⟩
  · obtain ⟨bond, hb, ha⟩ := (hbond.parent_iff_exists_bondEdge b a).mp hp
    exact ⟨bond, Or.inr ⟨hb.symm, ha.symm⟩⟩

/-- A bond identity determines its second endpoint from its first. -/
theorem ee_joins_right_unique {hbond : M.BondOrientationWellFormed}
    {bond : M.BondEdge} {a b c : M.Atom} (h : M.eeJoins hbond bond a b)
    (h' : M.eeJoins hbond bond a c) : b = c := by
  rcases h with ⟨hp, hc⟩ | ⟨hp, hc⟩ <;> rcases h' with ⟨hp', hc'⟩ | ⟨hp', hc'⟩
  · exact hc.symm.trans hc'
  · exact (hc.symm.trans hc').trans (hp.symm.trans hp')
  · exact (hp.symm.trans hp').trans (hc.symm.trans hc')
  · exact hp.symm.trans hp'

/-! ### Walks that carry their bonds -/

/-- A walk in the bond multigraph, recording the bond traversed at each
step: `start` is its first atom, and each step is a bond identity together
with the atom that bond leads to. -/
def eeIsBondWalk (M : RawIncidence) (hbond : M.BondOrientationWellFormed) :
    M.Atom → List (M.BondEdge × M.Atom) → Prop
  | _, [] => True
  | start, step :: rest =>
      M.eeJoins hbond step.1 start step.2 ∧
        M.eeIsBondWalk hbond step.2 rest

/-- The one-atom walk. -/
theorem ee_isBondWalk_nil (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (start : M.Atom) :
    M.eeIsBondWalk hbond start [] :=
  trivial

/-- Unfolding a walk at its first step. -/
theorem ee_isBondWalk_cons (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (start : M.Atom)
    (step : M.BondEdge × M.Atom) (rest : List (M.BondEdge × M.Atom)) :
    M.eeIsBondWalk hbond start (step :: rest) ↔
      (M.eeJoins hbond step.1 start step.2 ∧
        M.eeIsBondWalk hbond step.2 rest) :=
  Iff.rfl

/-- The atom at position `k` of the nonempty list `head :: tail`.  Positions
past the end of the list read back the last atom that was reached, which is
never used: every statement below bounds `k` by the length of the walk. -/
def eeNth {α : Type*} (head : α) (tail : List α) (k : ℕ) : α :=
  match k with
  | 0 => head
  | k + 1 =>
    match tail with
    | [] => head
    | next :: rest => eeNth next rest k
termination_by structural k

/-- Position `0` of a walk is its first atom. -/
@[simp] theorem ee_nth_zero {α : Type*} (head : α) (tail : List α) :
    eeNth head tail 0 = head :=
  rfl

/-- Stepping one position forward drops the first atom of the walk. -/
@[simp] theorem ee_nth_cons_succ {α : Type*} (head next : α)
    (rest : List α) (k : ℕ) :
    eeNth head (next :: rest) (k + 1) = eeNth next rest k :=
  rfl

/-- A one-atom walk has only position `0`. -/
@[simp] theorem ee_nth_nil_succ {α : Type*} (head : α) (k : ℕ) :
    eeNth head ([] : List α) (k + 1) = head :=
  rfl

/-- Every position of a walk holds one of the walk's atoms. -/
theorem ee_nth_mem {α : Type*} (k : ℕ) :
    ∀ (head : α) (tail : List α), k ≤ tail.length →
      eeNth head tail k ∈ head :: tail := by
  induction k with
  | zero => intro head tail _; simp
  | succ k ih =>
    intro head tail hk
    cases tail with
    | nil => simp at hk
    | cons next rest =>
      refine List.mem_cons_of_mem head (ih next rest ?_)
      simp only [List.length_cons] at hk
      omega

/-- Conversely, every atom of a walk occupies some position of it. -/
theorem ee_exists_nth_of_mem {α : Type*} (tail : List α) :
    ∀ head atom : α, atom ∈ head :: tail →
      ∃ k : ℕ, k ≤ tail.length ∧ eeNth head tail k = atom := by
  induction tail with
  | nil =>
    intro head atom hatom
    rw [List.mem_singleton] at hatom
    exact ⟨0, Nat.le_refl 0, hatom.symm⟩
  | cons next rest ih =>
    intro head atom hatom
    rcases List.mem_cons.mp hatom with rfl | hatom
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, hkatom⟩ := ih next atom hatom
      refine ⟨k + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simpa using hkatom

/-- Consecutive positions of a chain are related by the chain relation. -/
theorem ee_nth_isChain_step {α : Type*} {r : α → α → Prop} (k : ℕ) :
    ∀ (head : α) (tail : List α), List.IsChain r (head :: tail) →
      k < tail.length → r (eeNth head tail k) (eeNth head tail (k + 1)) := by
  induction k with
  | zero =>
    intro head tail hchain hk
    cases tail with
    | nil => simp at hk
    | cons next rest =>
      have hrel : r head next := (List.isChain_cons_cons.mp hchain).1
      exact hrel
  | succ k ih =>
    intro head tail hchain hk
    cases tail with
    | nil => simp at hk
    | cons next rest =>
      refine ih next rest (List.isChain_cons_cons.mp hchain).2 ?_
      simp only [List.length_cons] at hk
      omega

/-- On a walk that repeats no atom, distinct positions hold distinct
atoms. -/
theorem ee_nth_inj_of_nodup {α : Type*} (k : ℕ) :
    ∀ (m : ℕ) (head : α) (tail : List α), (head :: tail).Nodup →
      k ≤ tail.length → m ≤ tail.length →
        eeNth head tail k = eeNth head tail m → k = m := by
  induction k with
  | zero =>
    intro m head tail hnodup _ hm heq
    cases m with
    | zero => rfl
    | succ m =>
      exfalso
      cases tail with
      | nil => simp at hm
      | cons next rest =>
        rw [ee_nth_zero, ee_nth_cons_succ] at heq
        have hmem : eeNth next rest m ∈ next :: rest := by
          refine ee_nth_mem m next rest ?_
          simp only [List.length_cons] at hm
          omega
        rw [← heq] at hmem
        exact (List.nodup_cons.mp hnodup).1 hmem
  | succ k ih =>
    intro m head tail hnodup hk hm heq
    cases m with
    | zero =>
      exfalso
      cases tail with
      | nil => simp at hk
      | cons next rest =>
        rw [ee_nth_zero, ee_nth_cons_succ] at heq
        have hmem : eeNth next rest k ∈ next :: rest := by
          refine ee_nth_mem k next rest ?_
          simp only [List.length_cons] at hk
          omega
        rw [heq] at hmem
        exact (List.nodup_cons.mp hnodup).1 hmem
    | succ m =>
      cases tail with
      | nil => simp at hk
      | cons next rest =>
        rw [ee_nth_cons_succ, ee_nth_cons_succ] at heq
        have hstep : k = m := by
          refine ih m next rest (List.nodup_cons.mp hnodup).2 ?_ ?_ heq
          · simp only [List.length_cons] at hk
            omega
          · simp only [List.length_cons] at hm
            omega
        omega

/-- The atom reached after `k` steps of a bond walk. -/
def eeAtomAt (M : RawIncidence) (start : M.Atom)
    (steps : List (M.BondEdge × M.Atom)) (k : ℕ) : M.Atom :=
  eeNth start (steps.map Prod.snd) k

/-- Position `0` of a bond walk is its first atom. -/
@[simp] theorem ee_atomAt_zero (M : RawIncidence) (start : M.Atom)
    (steps : List (M.BondEdge × M.Atom)) :
    M.eeAtomAt start steps 0 = start :=
  rfl

/-- Stepping one position forward drops the first step of a bond walk. -/
@[simp] theorem ee_atomAt_cons_succ (M : RawIncidence) (start : M.Atom)
    (step : M.BondEdge × M.Atom) (rest : List (M.BondEdge × M.Atom))
    (k : ℕ) :
    M.eeAtomAt start (step :: rest) (k + 1) = M.eeAtomAt step.2 rest k :=
  rfl

/-- Every position of a bond walk holds one of its atoms. -/
theorem ee_atomAt_mem (M : RawIncidence) (start : M.Atom)
    (steps : List (M.BondEdge × M.Atom)) (k : ℕ) (hk : k ≤ steps.length) :
    M.eeAtomAt start steps k ∈ start :: steps.map Prod.snd := by
  refine ee_nth_mem k start (steps.map Prod.snd) ?_
  simpa using hk

/-- The bond traversed at step `k`, and `none` past the end of the walk. -/
def eeBondAt (M : RawIncidence) :
    List (M.BondEdge × M.Atom) → ℕ → Option M.BondEdge
  | [], _ => none
  | step :: _, 0 => some step.1
  | _ :: rest, k + 1 => M.eeBondAt rest k

/-- A walk with no steps traverses no bond. -/
@[simp] theorem ee_bondAt_nil (M : RawIncidence) (k : ℕ) :
    M.eeBondAt [] k = none :=
  rfl

/-- The first step of a walk traverses the first recorded bond. -/
@[simp] theorem ee_bondAt_cons_zero (M : RawIncidence)
    (step : M.BondEdge × M.Atom) (rest : List (M.BondEdge × M.Atom)) :
    M.eeBondAt (step :: rest) 0 = some step.1 :=
  rfl

/-- Later steps of a walk are the steps of its tail. -/
@[simp] theorem ee_bondAt_cons_succ (M : RawIncidence)
    (step : M.BondEdge × M.Atom) (rest : List (M.BondEdge × M.Atom))
    (k : ℕ) :
    M.eeBondAt (step :: rest) (k + 1) = M.eeBondAt rest k :=
  rfl

/-- The walk never leaves an atom by the bond it arrived on: consecutive
steps traverse distinct bond identities.  A printed path and a printed cycle
both have this property, since neither traverses a bond twice. -/
def eeNoBacktrack (M : RawIncidence)
    (steps : List (M.BondEdge × M.Atom)) : Prop :=
  ∀ (k : ℕ) (bond bond' : M.BondEdge), k + 1 < steps.length →
    M.eeBondAt steps k = some bond →
      M.eeBondAt steps (k + 1) = some bond' → bond ≠ bond'

/-- A list-level sufficient condition for `eeNoBacktrack`. -/
theorem ee_noBacktrack_of_isChain (M : RawIncidence)
    (steps : List (M.BondEdge × M.Atom))
    (h : List.IsChain (fun s t : M.BondEdge × M.Atom => s.1 ≠ t.1) steps) :
    M.eeNoBacktrack steps := by
  intro k
  induction k generalizing steps with
  | zero =>
    intro bond bond' hk hb hb'
    cases steps with
    | nil => simp at hk
    | cons step rest =>
      cases rest with
      | nil => simp at hk
      | cons step' rest' =>
        rw [ee_bondAt_cons_zero] at hb
        rw [ee_bondAt_cons_succ, ee_bondAt_cons_zero] at hb'
        have hne := (List.isChain_cons_cons.mp h).1
        rw [← Option.some_inj.mp hb, ← Option.some_inj.mp hb']
        exact hne
  | succ k ih =>
    intro bond bond' hk hb hb'
    cases steps with
    | nil => simp at hk
    | cons step rest =>
      refine ih rest ?_ bond bond' ?_ ?_ ?_
      · cases rest with
        | nil => exact List.isChain_nil
        | cons step' rest' => exact (List.isChain_cons_cons.mp h).2
      · simp only [List.length_cons] at hk
        omega
      · rwa [ee_bondAt_cons_succ] at hb
      · rwa [ee_bondAt_cons_succ] at hb'

/-- The bond recorded at step `k` really joins the atoms at positions `k`
and `k + 1`. -/
theorem ee_bondWalk_step {hbond : M.BondOrientationWellFormed} (k : ℕ) :
    ∀ (start : M.Atom) (steps : List (M.BondEdge × M.Atom)),
      M.eeIsBondWalk hbond start steps → k < steps.length →
        ∃ bond : M.BondEdge, M.eeBondAt steps k = some bond ∧
          M.eeJoins hbond bond (M.eeAtomAt start steps k)
            (M.eeAtomAt start steps (k + 1)) := by
  induction k with
  | zero =>
    intro start steps hwalk hk
    cases steps with
    | nil => simp at hk
    | cons step rest =>
      exact ⟨step.1, rfl, ((M.ee_isBondWalk_cons hbond start step rest).mp
        hwalk).1⟩
  | succ k ih =>
    intro start steps hwalk hk
    cases steps with
    | nil => simp at hk
    | cons step rest =>
      have hrest := ((M.ee_isBondWalk_cons hbond start step rest).mp hwalk).2
      have hklt : k < rest.length := by
        simp only [List.length_cons] at hk
        omega
      obtain ⟨bond, hb, hjoin⟩ := ih step.2 rest hrest hklt
      exact ⟨bond, hb, hjoin⟩

/-- A walk in the bond multigraph: the atoms of a bond walk, with bond
orientation and bond identity forgotten. -/
def eeIsWalk (M : RawIncidence) (walk : List M.Atom) : Prop :=
  List.IsChain M.BondAdjacent walk

/-- Unfolding lemma for `eeIsWalk`. -/
theorem ee_isWalk_iff (M : RawIncidence) (walk : List M.Atom) :
    M.eeIsWalk walk ↔ List.IsChain M.BondAdjacent walk :=
  Iff.rfl

/-- Forgetting the traversed bonds of a bond walk leaves a walk. -/
theorem ee_isWalk_of_isBondWalk {hbond : M.BondOrientationWellFormed}
    (steps : List (M.BondEdge × M.Atom)) :
    ∀ start : M.Atom, M.eeIsBondWalk hbond start steps →
      M.eeIsWalk (start :: steps.map Prod.snd) := by
  induction steps with
  | nil => intro start _; exact List.isChain_singleton start
  | cons step rest ih =>
    intro start hwalk
    have hstep := (M.ee_isBondWalk_cons hbond start step rest).mp hwalk
    have htail : List.IsChain M.BondAdjacent (step.2 :: rest.map Prod.snd) :=
      ih step.2 hstep.2
    show List.IsChain M.BondAdjacent (start :: (step :: rest).map Prod.snd)
    rw [List.map_cons]
    exact List.isChain_cons_cons.mpr ⟨ee_bondAdjacent_of_joins hstep.1, htail⟩

/-! ### Components of the restricted bond graph -/

/-- One bond inside `D` puts its two endpoints in the same component. -/
theorem ee_sameComponent_rel {D : Finset M.Atom} {x y : M.AtomIn D}
    (h : M.BondAdjacent x.1 y.1) : M.SameBondComponentWithin D x y :=
  Relation.EqvGen.rel x y h

/-- Every atom of `D` lies in its own component. -/
theorem ee_sameComponent_refl {D : Finset M.Atom} (x : M.AtomIn D) :
    M.SameBondComponentWithin D x x :=
  Relation.EqvGen.refl x

/-- Components inside `D` are transitive. -/
theorem ee_sameComponent_trans {D : Finset M.Atom} {x y z : M.AtomIn D}
    (hxy : M.SameBondComponentWithin D x y)
    (hyz : M.SameBondComponentWithin D y z) :
    M.SameBondComponentWithin D x z :=
  Relation.EqvGen.trans x y z hxy hyz

/-- A stretch of a walk that never leaves `D` stays inside one component of
`D`.  This is the printed "two bonds ... that are connected within `M_D`":
every atom from the first entry to the first exit, those two endpoints
included, lies in `D`, and consecutive ones are bond-adjacent. -/
theorem ee_sameComponent_of_segment {D : Finset M.Atom}
    (atomAt : ℕ → M.Atom) (i d : ℕ) :
    (∀ k : ℕ, k ≤ d → atomAt (i + k) ∈ D) →
      (∀ k : ℕ, k < d →
          M.BondAdjacent (atomAt (i + k)) (atomAt (i + k + 1))) →
        ∀ x y : M.AtomIn D, x.1 = atomAt i → y.1 = atomAt (i + d) →
          M.SameBondComponentWithin D x y := by
  induction d with
  | zero =>
    intro _ _ x y hx hy
    have hxy : x = y := by
      refine Subtype.ext ?_
      rw [hx, hy, Nat.add_zero]
    rw [hxy]
    exact ee_sameComponent_refl y
  | succ d ih =>
    intro hmem hadj x y hx hy
    have hz : atomAt (i + d) ∈ D := hmem d (by omega)
    have hfirst : M.SameBondComponentWithin D x ⟨atomAt (i + d), hz⟩ :=
      ih (fun k hk => hmem k (by omega)) (fun k hk => hadj k (by omega))
        x ⟨atomAt (i + d), hz⟩ hx rfl
    have hlast : M.BondAdjacent (atomAt (i + d)) y.1 := by
      rw [hy]
      exact hadj d (by omega)
    exact ee_sameComponent_trans hfirst (ee_sameComponent_rel hlast)

/-! ### The first entry and the first exit -/

/-- The printed "first entry and first exit", at the level of atoms.

A walk that starts outside `D`, ends outside `D` and meets `D` has two
crossing steps: a step from position `i - 1` to position `i` entering `D`,
and a step from position `j` to position `j + 1` leaving it, with `i <= j`.
Every position below `i` lies outside `D`, every position from `i` to `j`
lies in `D`, and the entry atom and the exit atom lie in one component
of `D`.

The proof is the printed one.  Let `i` be the least position lying in `D`;
it is neither the first nor the last position, so `0 < i < tail.length`.  Let
`m` be the least position at or after `i` lying outside `D`; it exists
because the last position does, and `i < m`.  Put `j = m - 1`.  Minimality of
`m` makes every position from `i` to `j` lie in `D`, and consecutive
positions of a walk are bond-adjacent, so `ee_sameComponent_of_segment`
places the entry atom and the exit atom in one component of `D`. -/
theorem ee_exists_entry_exit {D : Finset M.Atom} {head : M.Atom}
    {tail : List M.Atom} (hwalk : M.eeIsWalk (head :: tail))
    (hstart : head ∉ D) (hend : eeNth head tail tail.length ∉ D)
    (hmeet : ∃ k : ℕ, k ≤ tail.length ∧ eeNth head tail k ∈ D) :
    ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ j < tail.length ∧
      (∀ k : ℕ, k < i → eeNth head tail k ∉ D) ∧
      (∀ k : ℕ, i ≤ k → k ≤ j → eeNth head tail k ∈ D) ∧
      eeNth head tail (j + 1) ∉ D ∧
      M.BondAdjacent (eeNth head tail (i - 1)) (eeNth head tail i) ∧
      M.BondAdjacent (eeNth head tail j) (eeNth head tail (j + 1)) ∧
      ∃ (hi : eeNth head tail i ∈ D) (hj : eeNth head tail j ∈ D),
        M.SameBondComponentWithin D ⟨eeNth head tail i, hi⟩
          ⟨eeNth head tail j, hj⟩ := by
  classical
  have hchain : List.IsChain M.BondAdjacent (head :: tail) := hwalk
  obtain ⟨i, hiLe, hiMem, hiMin⟩ :
      ∃ i : ℕ, i ≤ tail.length ∧ eeNth head tail i ∈ D ∧
        ∀ k : ℕ, k < i → eeNth head tail k ∉ D := by
    refine ⟨Nat.find hmeet, (Nat.find_spec hmeet).1,
      (Nat.find_spec hmeet).2, fun k hk hmem => ?_⟩
    have hle : Nat.find hmeet ≤ tail.length := (Nat.find_spec hmeet).1
    exact Nat.find_min hmeet hk ⟨by omega, hmem⟩
  have hipos : 0 < i := by
    by_contra hcon
    have hzero : i = 0 := by omega
    rw [hzero, ee_nth_zero] at hiMem
    exact hstart hiMem
  have hilt : i < tail.length := by
    rcases Nat.lt_or_ge i tail.length with hlt | hge
    · exact hlt
    · exfalso
      have hEq : i = tail.length := by omega
      rw [hEq] at hiMem
      exact hend hiMem
  have hexists : ∃ m : ℕ, i ≤ m ∧ m ≤ tail.length ∧
      eeNth head tail m ∉ D :=
    ⟨tail.length, by omega, Nat.le_refl _, hend⟩
  obtain ⟨m, hmGe, hmLe, hmOut, hmMin⟩ :
      ∃ m : ℕ, i ≤ m ∧ m ≤ tail.length ∧ eeNth head tail m ∉ D ∧
        ∀ k : ℕ, i ≤ k → k < m → eeNth head tail k ∈ D := by
    refine ⟨Nat.find hexists, (Nat.find_spec hexists).1,
      (Nat.find_spec hexists).2.1, (Nat.find_spec hexists).2.2,
      fun k hk hklt => ?_⟩
    by_contra hcon
    have hle : Nat.find hexists ≤ tail.length :=
      (Nat.find_spec hexists).2.1
    exact Nat.find_min hexists hklt ⟨hk, by omega, hcon⟩
  have hmGt : i < m := by
    rcases Nat.lt_or_ge i m with hlt | hge
    · exact hlt
    · exfalso
      have hEq : m = i := by omega
      rw [hEq] at hmOut
      exact hmOut hiMem
  have hj1 : m - 1 + 1 = m := by omega
  have hjMem : eeNth head tail (m - 1) ∈ D :=
    hmMin (m - 1) (by omega) (by omega)
  have hExitOut : eeNth head tail (m - 1 + 1) ∉ D := by
    rw [hj1]
    exact hmOut
  have hEntryAdj : M.BondAdjacent (eeNth head tail (i - 1))
      (eeNth head tail i) := by
    have hstep := ee_nth_isChain_step (i - 1) head tail hchain (by omega)
    have hsucc : i - 1 + 1 = i := by omega
    rwa [hsucc] at hstep
  have hExitAdj : M.BondAdjacent (eeNth head tail (m - 1))
      (eeNth head tail (m - 1 + 1)) :=
    ee_nth_isChain_step (m - 1) head tail hchain (by omega)
  have hSame : M.SameBondComponentWithin D ⟨eeNth head tail i, hiMem⟩
      ⟨eeNth head tail (m - 1), hjMem⟩ := by
    have hd : i + (m - 1 - i) = m - 1 := by omega
    refine ee_sameComponent_of_segment (eeNth head tail) i (m - 1 - i)
      (fun k hk => hmMin (i + k) (by omega) (by omega))
      (fun k hk => ee_nth_isChain_step (i + k) head tail hchain (by omega))
      _ _ rfl ?_
    exact congrArg (eeNth head tail) hd.symm
  exact ⟨i, m - 1, hipos, by omega, by omega, hiMin,
    fun k hk hk' => hmMin k hk (by omega), hExitOut, hEntryAdj, hExitAdj,
    hiMem, hjMem, hSame⟩

/-! ### Crossing bonds -/

/-- The printed clause (i): the bond `bond` has exactly one endpoint in `D`,
namely `inside`, its other endpoint being `outside`.  The bond identity is
retained, so parallel bonds stay distinct. -/
def eeCrossesAt (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (D : Finset M.Atom) (bond : M.BondEdge) (inside outside : M.Atom) :
    Prop :=
  inside ∈ D ∧ outside ∉ D ∧ M.eeJoins hbond bond inside outside

/-- A crossing bond really has "only one endpoint in `D`": of its parent and
child atoms exactly one lies in `D`. -/
theorem ee_crossesAt_one_endpoint {hbond : M.BondOrientationWellFormed}
    {D : Finset M.Atom} {bond : M.BondEdge} {inside outside : M.Atom}
    (h : M.eeCrossesAt hbond D bond inside outside) :
    (hbond.parentAtom bond ∈ D ∧ hbond.childAtom bond ∉ D) ∨
      (hbond.parentAtom bond ∉ D ∧ hbond.childAtom bond ∈ D) := by
  obtain ⟨hin, hout, hcase⟩ := h
  rcases hcase with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [hp]
      exact hin
    · rw [hc]
      exact hout
  · refine Or.inr ⟨?_, ?_⟩
    · rw [hp]
      exact hout
    · rw [hc]
      exact hin

/-- One bond identity determines its inside and outside endpoints.  Hence two
crossing bonds can only be equal when they cross between the same two
atoms. -/
theorem ee_crossesAt_endpoints_eq {hbond : M.BondOrientationWellFormed}
    {D : Finset M.Atom} {bond : M.BondEdge}
    {inside outside inside' outside' : M.Atom}
    (h : M.eeCrossesAt hbond D bond inside outside)
    (h' : M.eeCrossesAt hbond D bond inside' outside') :
    inside = inside' ∧ outside = outside' := by
  obtain ⟨hin, hout, hcase⟩ := h
  obtain ⟨hin', hout', hcase'⟩ := h'
  rcases hcase with hc | hc <;> rcases hcase' with hc' | hc'
  · exact ⟨hc.1.symm.trans hc'.1, hc.2.symm.trans hc'.2⟩
  · exfalso
    have hEq : inside = outside' := hc.1.symm.trans hc'.1
    rw [hEq] at hin
    exact hout' hin
  · exfalso
    have hEq : outside = inside' := hc.1.symm.trans hc'.1
    rw [hEq] at hout
    exact hout hin'
  · exact ⟨hc.2.symm.trans hc'.2, hc.1.symm.trans hc'.1⟩

/-- Crossing bonds with distinct `D`-endpoints are distinct. -/
theorem ee_crossesAt_ne_of_inside_ne {hbond : M.BondOrientationWellFormed}
    {D : Finset M.Atom} {bond bond' : M.BondEdge}
    {inside outside inside' outside' : M.Atom}
    (h : M.eeCrossesAt hbond D bond inside outside)
    (h' : M.eeCrossesAt hbond D bond' inside' outside')
    (hne : inside ≠ inside') : bond ≠ bond' := by
  intro hEq
  subst hEq
  exact hne (ee_crossesAt_endpoints_eq h h').1

/-- Crossing bonds with distinct outside endpoints are distinct. -/
theorem ee_crossesAt_ne_of_outside_ne {hbond : M.BondOrientationWellFormed}
    {D : Finset M.Atom} {bond bond' : M.BondEdge}
    {inside outside inside' outside' : M.Atom}
    (h : M.eeCrossesAt hbond D bond inside outside)
    (h' : M.eeCrossesAt hbond D bond' inside' outside')
    (hne : outside ≠ outside') : bond ≠ bond' := by
  intro hEq
  subst hEq
  exact hne (ee_crossesAt_endpoints_eq h h').2

/-- The printed conclusion at the level of bond identities: "Consider the
first entry and first exit to `M~_{zD}`, then we can find two bonds `e` and
`e'` such that (i) each has only one endpoint in `M~_{zD}` and these two
endpoints (say `n` and `n'`) belong to the same component `X` of `M~_{zD}`".

The two bonds are the ones the walk traverses at its entry step and at its
exit step, read off by `eeBondAt`, so parallel bonds between the same two
atoms are told apart.  Nothing here forces them to be distinct: a walk may
leave `D` by the very bond it entered by.  The two variants below add a
hypothesis that rules this out. -/
theorem ee_exists_crossing_bonds (hbond : M.BondOrientationWellFormed)
    {D : Finset M.Atom} {head : M.Atom}
    {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps) (hstart : head ∉ D)
    (hend : M.eeAtomAt head steps steps.length ∉ D)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧ M.eeAtomAt head steps k ∈ D) :
    ∃ (i j : ℕ) (entryBond exitBond : M.BondEdge) (n n' : M.AtomIn D),
      0 < i ∧ i ≤ j ∧ j < steps.length ∧
        M.eeBondAt steps (i - 1) = some entryBond ∧
        M.eeBondAt steps j = some exitBond ∧
        n.1 = M.eeAtomAt head steps i ∧ n'.1 = M.eeAtomAt head steps j ∧
        M.eeCrossesAt hbond D entryBond n.1
          (M.eeAtomAt head steps (i - 1)) ∧
        M.eeCrossesAt hbond D exitBond n'.1
          (M.eeAtomAt head steps (j + 1)) ∧
        M.SameBondComponentWithin D n n' ∧
        (∀ k : ℕ, k < i → M.eeAtomAt head steps k ∉ D) ∧
        (∀ k : ℕ, i ≤ k → k ≤ j → M.eeAtomAt head steps k ∈ D) := by
  have hatoms : M.eeIsWalk (head :: steps.map Prod.snd) :=
    ee_isWalk_of_isBondWalk steps head hwalk
  have hlen : (steps.map Prod.snd).length = steps.length := by simp
  have hend' : eeNth head (steps.map Prod.snd)
      (steps.map Prod.snd).length ∉ D := by
    rw [hlen]
    exact hend
  have hmeet' : ∃ k : ℕ, k ≤ (steps.map Prod.snd).length ∧
      eeNth head (steps.map Prod.snd) k ∈ D := by
    obtain ⟨k, hk, hkmem⟩ := hmeet
    exact ⟨k, by rw [hlen]; exact hk, hkmem⟩
  obtain ⟨i, j, hipos, hij, hjlt, hprefix, hsegment, hexitOut, _, _,
    hiMem, hjMem, hsame⟩ := ee_exists_entry_exit hatoms hstart hend' hmeet'
  rw [hlen] at hjlt
  obtain ⟨entryBond, hentryAt, hentryJoin⟩ :=
    ee_bondWalk_step (i - 1) head steps hwalk (by omega)
  obtain ⟨exitBond, hexitAt, hexitJoin⟩ :=
    ee_bondWalk_step j head steps hwalk (by omega)
  have hidx : i - 1 + 1 = i := by omega
  rw [hidx] at hentryJoin
  exact ⟨i, j, entryBond, exitBond, ⟨M.eeAtomAt head steps i, hiMem⟩,
    ⟨M.eeAtomAt head steps j, hjMem⟩, hipos, hij, hjlt, hentryAt, hexitAt,
    rfl, rfl, ⟨hiMem, hprefix (i - 1) (by omega), ee_joins_symm hentryJoin⟩,
    ⟨hjMem, hexitOut, hexitJoin⟩, hsame, hprefix, hsegment⟩

/-! ### Forests -/

/-- The distance from a selected atom to the fixed representative of its bond
component: its depth in the rooted spanning forest that `recollisionCardMap`
selects.  Atoms outside `D` are given the value `0`, which is never used. -/
noncomputable def eeDepth (M : RawIncidence) (D : Finset M.Atom)
    (a : M.Atom) : ℕ :=
  if h : a ∈ D then
    (M.bondSimpleGraph D).dist ⟨a, h⟩
      (M.atomComponentRepresentative D ⟨a, h⟩)
  else 0

/-- The depth of a selected atom. -/
theorem ee_depth_of_mem (M : RawIncidence) {D : Finset M.Atom} {a : M.Atom}
    (h : a ∈ D) :
    M.eeDepth D a = (M.bondSimpleGraph D).dist ⟨a, h⟩
      (M.atomComponentRepresentative D ⟨a, h⟩) :=
  dite_eq_left h

/-- The component count of Definition 3.13 as a cardinality of the component
type, for any `Fintype` instance on it. -/
theorem ee_card_bondComponent (M : RawIncidence) (D : Finset M.Atom)
    [inst : Fintype (M.BondComponent D)] :
    Fintype.card (M.BondComponent D) = M.bondComponentNumber D := by
  unfold bondComponentNumber
  exact congrArg (fun i => @Fintype.card (M.BondComponent D) i)
    (Subsingleton.elim inst _)

/-- In a forest the vertex-to-bond-or-component map behind Remark 3.14 is
surjective: the injection of `recollisionCardMap_injective` is a bijection
exactly when the circuit rank vanishes. -/
theorem ee_forest_cardMap_surjective (hbond : M.BondOrientationWellFormed)
    {D : Finset M.Atom} (hforest : M.recollisionNumber hbond D = 0) :
    Function.Surjective (M.recollisionCardMap hbond D) := by
  classical
  have hcard : Fintype.card (M.AtomIn D) =
      Fintype.card (M.BondIn hbond D ⊕ M.BondComponent D) := by
    rw [Fintype.card_sum, M.card_atomIn, M.card_bondIn,
      M.ee_card_bondComponent D]
    have h : (M.bondNumberWithin hbond D : ℤ) - (D.card : ℤ) +
        (M.bondComponentNumber D : ℤ) = 0 := hforest
    omega
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨M.recollisionCardMap_injective hbond D, hcard⟩).2

/-- Bond-joined atoms of `D` have the same component representative. -/
theorem ee_representative_eq_of_joins {hbond : M.BondOrientationWellFormed}
    {D : Finset M.Atom} {bond : M.BondEdge} {x y : M.Atom} (hx : x ∈ D)
    (hy : y ∈ D) (hjoin : M.eeJoins hbond bond x y) :
    M.atomComponentRepresentative D ⟨x, hx⟩ =
      M.atomComponentRepresentative D ⟨y, hy⟩ :=
  M.atomComponentRepresentative_eq_of_same D
    (ee_sameComponent_rel (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (ee_bondAdjacent_of_joins hjoin))

/-- The forest step.  In a forest every bond with both endpoints in `D` is
the descent bond of exactly one of its endpoints, namely the endpoint that is
farther from the fixed component representative; the other endpoint is the
chosen neighbour of that one. -/
theorem ee_forest_descent_of_joins (hbond : M.BondOrientationWellFormed)
    {D : Finset M.Atom} (hforest : M.recollisionNumber hbond D = 0)
    {bond : M.BondEdge} {x y : M.Atom} (hx : x ∈ D) (hy : y ∈ D)
    (hjoin : M.eeJoins hbond bond x y) :
    (∃ hne : (⟨x, hx⟩ : M.AtomIn D) ≠
        M.atomComponentRepresentative D ⟨x, hx⟩,
      (M.bondDescent hbond D ⟨x, hx⟩ hne).bond.1 = bond ∧
        (M.bondDescent hbond D ⟨x, hx⟩ hne).neighbor.1 = y ∧
        M.eeDepth D y < M.eeDepth D x) ∨
    (∃ hne : (⟨y, hy⟩ : M.AtomIn D) ≠
        M.atomComponentRepresentative D ⟨y, hy⟩,
      (M.bondDescent hbond D ⟨y, hy⟩ hne).bond.1 = bond ∧
        (M.bondDescent hbond D ⟨y, hy⟩ hne).neighbor.1 = x ∧
        M.eeDepth D x < M.eeDepth D y) := by
  classical
  have hmem : bond ∈ M.bondsWithin hbond D := by
    rw [M.mem_bondsWithin]
    rcases hjoin with ⟨hp, hc⟩ | ⟨hp, hc⟩
    · exact ⟨by rw [hp]; exact hx, by rw [hc]; exact hy⟩
    · exact ⟨by rw [hp]; exact hy, by rw [hc]; exact hx⟩
  obtain ⟨a, ha⟩ :=
    M.ee_forest_cardMap_surjective hbond hforest (Sum.inl ⟨bond, hmem⟩)
  by_cases hrep : a = M.atomComponentRepresentative D a
  · rw [M.recollisionCardMap_of_representative hbond D a hrep] at ha
    exact absurd ha (by simp)
  · rw [M.recollisionCardMap_of_nonrepresentative hbond D a hrep] at ha
    have hbondEq : (M.bondDescent hbond D a hrep).bond =
        (⟨bond, hmem⟩ : M.BondIn hbond D) := Sum.inl.inj ha
    have hconn : M.BondConnectsWithin hbond D ⟨bond, hmem⟩ a
        (M.bondDescent hbond D a hrep).neighbor := by
      rw [← hbondEq]
      exact (M.bondDescent hbond D a hrep).connects
    have hjoin' : M.BondConnectsWithin hbond D ⟨bond, hmem⟩
        ⟨x, hx⟩ ⟨y, hy⟩ := hjoin
    have hcloser := (M.bondDescent hbond D a hrep).closer
    rcases hconn.order_eq_or_swap hjoin' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      refine Or.inl ⟨hrep, congrArg Subtype.val hbondEq,
        congrArg Subtype.val h2, ?_⟩
      rw [M.ee_depth_of_mem hy, M.ee_depth_of_mem hx,
        ee_representative_eq_of_joins (hbond := hbond) hy hx
          (ee_joins_symm hjoin)]
      rw [h2] at hcloser
      exact hcloser
    · subst h1
      refine Or.inr ⟨hrep, congrArg Subtype.val hbondEq,
        congrArg Subtype.val h2, ?_⟩
      rw [M.ee_depth_of_mem hx, M.ee_depth_of_mem hy,
        ee_representative_eq_of_joins (hbond := hbond) hx hy hjoin]
      rw [h2] at hcloser
      exact hcloser

/-- In a forest the two endpoints of a bond of `D` have different depths. -/
theorem ee_forest_depth_lt_of_joins (hbond : M.BondOrientationWellFormed)
    {D : Finset M.Atom} (hforest : M.recollisionNumber hbond D = 0)
    {bond : M.BondEdge} {x y : M.Atom} (hx : x ∈ D) (hy : y ∈ D)
    (hjoin : M.eeJoins hbond bond x y) :
    M.eeDepth D y < M.eeDepth D x ∨ M.eeDepth D x < M.eeDepth D y := by
  rcases ee_forest_descent_of_joins hbond hforest hx hy hjoin with
    ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- A bond of a forest joins two distinct atoms: a forest has no loop. -/
theorem ee_forest_ne_of_joins (hbond : M.BondOrientationWellFormed)
    {D : Finset M.Atom} (hforest : M.recollisionNumber hbond D = 0)
    {bond : M.BondEdge} {x y : M.Atom} (hx : x ∈ D) (hy : y ∈ D)
    (hjoin : M.eeJoins hbond bond x y) : x ≠ y := by
  intro hEq
  rcases ee_forest_depth_lt_of_joins hbond hforest hx hy hjoin with h | h <;>
    rw [hEq] at h <;> omega

/-- At an atom of a forest, every bond of `D` that leads strictly closer to
the component representative is one and the same bond, leading to one and the
same atom. -/
theorem ee_forest_bond_unique (hbond : M.BondOrientationWellFormed)
    {D : Finset M.Atom} (hforest : M.recollisionNumber hbond D = 0)
    {e f : M.BondEdge} {v x y : M.Atom} (hv : v ∈ D) (hx : x ∈ D)
    (hy : y ∈ D) (he : M.eeJoins hbond e v x) (hf : M.eeJoins hbond f v y)
    (hxv : M.eeDepth D x < M.eeDepth D v)
    (hyv : M.eeDepth D y < M.eeDepth D v) : e = f ∧ x = y := by
  rcases ee_forest_descent_of_joins hbond hforest hv hx he with
    ⟨_, hb1, hn1, _⟩ | ⟨_, _, _, hlt1⟩
  · rcases ee_forest_descent_of_joins hbond hforest hv hy hf with
      ⟨_, hb2, hn2, _⟩ | ⟨_, _, _, hlt2⟩
    · exact ⟨hb1.symm.trans hb2, hn1.symm.trans hn2⟩
    · exact absurd hlt2 (Nat.lt_asymm hyv)
  · exact absurd hlt1 (Nat.lt_asymm hxv)

/-- Printed page 123: "`M_D` by itself does not contain a cycle".

In a forest no walk that never leaves an atom by the bond it arrived on can
close up: if every atom of the walk lies in `D`, if consecutive atoms are
joined by the recorded bonds, and if consecutive steps traverse distinct
bonds, then the last atom differs from the first.

The proof is the standard one.  Take a position of maximal depth.  If it is
an interior position, the two bonds of the walk at that position both lead
strictly closer to the component representative, so they are equal by
`ee_forest_bond_unique`, contradicting the no-backtracking hypothesis.  If it
is an endpoint then, the walk being closed, both endpoints are of maximal
depth; a walk of length one would be a loop, a walk of length two would
traverse one bond twice in a row, and in every other case the first and last
bonds coincide, so the walk from position one to position `length - 1` is
again a closed walk of the same kind and is shorter. -/
theorem ee_forest_no_closed_walk (hbond : M.BondOrientationWellFormed)
    {D : Finset M.Atom} (hforest : M.recollisionNumber hbond D = 0) :
    ∀ length : ℕ, 0 < length → ∀ (atomAt : ℕ → M.Atom)
      (bondAt : ℕ → M.BondEdge),
      (∀ k : ℕ, k ≤ length → atomAt k ∈ D) →
      (∀ k : ℕ, k < length →
        M.eeJoins hbond (bondAt k) (atomAt k) (atomAt (k + 1))) →
      (∀ k : ℕ, k + 1 < length → bondAt k ≠ bondAt (k + 1)) →
      atomAt 0 ≠ atomAt length := by
  intro length
  induction length using Nat.strong_induction_on with
  | _ length ih =>
    intro hpos atomAt bondAt hmem hjoin hback hclosed
    classical
    obtain ⟨peak, hpeakMem, hpeakMax⟩ :=
      Finset.exists_max_image (Finset.range (length + 1))
        (fun k => M.eeDepth D (atomAt k))
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    rw [Finset.mem_range] at hpeakMem
    have hmax : ∀ k : ℕ, k ≤ length →
        M.eeDepth D (atomAt k) ≤ M.eeDepth D (atomAt peak) := fun k hk =>
      hpeakMax k (Finset.mem_range.mpr (by omega))
    by_cases hinterior : 0 < peak ∧ peak < length
    · obtain ⟨hlow, hhigh⟩ := hinterior
      have hmemPeak : atomAt peak ∈ D := hmem peak (by omega)
      have hmemPrev : atomAt (peak - 1) ∈ D := hmem (peak - 1) (by omega)
      have hmemNext : atomAt (peak + 1) ∈ D := hmem (peak + 1) (by omega)
      have hjoinPrev : M.eeJoins hbond (bondAt (peak - 1)) (atomAt peak)
          (atomAt (peak - 1)) := by
        have h := hjoin (peak - 1) (by omega)
        rw [Nat.sub_add_cancel hlow] at h
        exact ee_joins_symm h
      have hjoinNext : M.eeJoins hbond (bondAt peak) (atomAt peak)
          (atomAt (peak + 1)) := hjoin peak hhigh
      have hlePrev := hmax (peak - 1) (by omega)
      have hleNext := hmax (peak + 1) (by omega)
      have hltPrev : M.eeDepth D (atomAt (peak - 1)) <
          M.eeDepth D (atomAt peak) := by
        rcases ee_forest_depth_lt_of_joins hbond hforest hmemPeak hmemPrev
          hjoinPrev with h | h
        · exact h
        · omega
      have hltNext : M.eeDepth D (atomAt (peak + 1)) <
          M.eeDepth D (atomAt peak) := by
        rcases ee_forest_depth_lt_of_joins hbond hforest hmemPeak hmemNext
          hjoinNext with h | h
        · exact h
        · omega
      obtain ⟨hbondEq, _⟩ := ee_forest_bond_unique hbond hforest hmemPeak
        hmemPrev hmemNext hjoinPrev hjoinNext hltPrev hltNext
      refine hback (peak - 1) (by omega) ?_
      rw [Nat.sub_add_cancel hlow]
      exact hbondEq
    · have hcases : peak = 0 ∨ peak = length := by
        rcases Nat.eq_zero_or_pos peak with hzero | hposPeak
        · exact Or.inl hzero
        · rcases Nat.lt_or_ge peak length with hlt | hge
          · exact absurd ⟨hposPeak, hlt⟩ hinterior
          · exact Or.inr (by omega)
      have hmax0 : ∀ k : ℕ, k ≤ length →
          M.eeDepth D (atomAt k) ≤ M.eeDepth D (atomAt 0) := by
        intro k hk
        have hpeak0 : M.eeDepth D (atomAt peak) = M.eeDepth D (atomAt 0) := by
          rcases hcases with h | h
          · rw [h]
          · rw [h, ← hclosed]
        rw [← hpeak0]
        exact hmax k hk
      rcases Nat.lt_or_ge length 2 with hsmall | hbig
      · have hone : length = 1 := by omega
        have hj : M.eeJoins hbond (bondAt 0) (atomAt 0) (atomAt 1) :=
          hjoin 0 (by omega)
        refine ee_forest_ne_of_joins hbond hforest (hmem 0 (by omega))
          (hmem 1 (by omega)) hj ?_
        rw [hclosed, hone]
      · have hjoin0 : M.eeJoins hbond (bondAt 0) (atomAt 0) (atomAt 1) :=
          hjoin 0 (by omega)
        have hjoinLast : M.eeJoins hbond (bondAt (length - 1)) (atomAt 0)
            (atomAt (length - 1)) := by
          have h := hjoin (length - 1) (by omega)
          rw [Nat.sub_add_cancel hpos, ← hclosed] at h
          exact ee_joins_symm h
        have hmem0 : atomAt 0 ∈ D := hmem 0 (by omega)
        have hmem1 : atomAt 1 ∈ D := hmem 1 (by omega)
        have hmemLast : atomAt (length - 1) ∈ D := hmem (length - 1) (by omega)
        have hle1 := hmax0 1 (by omega)
        have hleLast := hmax0 (length - 1) (by omega)
        have hlt1 : M.eeDepth D (atomAt 1) < M.eeDepth D (atomAt 0) := by
          rcases ee_forest_depth_lt_of_joins hbond hforest hmem0 hmem1
            hjoin0 with h | h
          · exact h
          · omega
        have hltLast : M.eeDepth D (atomAt (length - 1)) <
            M.eeDepth D (atomAt 0) := by
          rcases ee_forest_depth_lt_of_joins hbond hforest hmem0 hmemLast
            hjoinLast with h | h
          · exact h
          · omega
        obtain ⟨hbondEq, hatomEq⟩ := ee_forest_bond_unique hbond hforest
          hmem0 hmem1 hmemLast hjoin0 hjoinLast hlt1 hltLast
        rcases Nat.lt_or_ge length 3 with htwo | hthree
        · have h2 : length = 2 := by omega
          refine hback 0 (by omega) ?_
          rw [hbondEq, h2]
        · refine ih (length - 2) (by omega) (by omega)
            (fun k => atomAt (k + 1)) (fun k => bondAt (k + 1))
            (fun k hk => hmem (k + 1) (by omega))
            (fun k hk => hjoin (k + 1) (by omega))
            (fun k hk => hback (k + 1) (by omega)) ?_
          show atomAt (0 + 1) = atomAt (length - 2 + 1)
          have hidx : length - 2 + 1 = length - 1 := by omega
          rw [hidx]
          exact hatomEq

/-- The printed `e != e'` clause, with the printed reason.  Page 149: "note
that `M~_{zD}` itself is a forest, we can still find the `e` and `e'`
satisfying (a)-(c) above with `e != e'`".

`D` is a forest (`recollisionNumber hbond D = 0`), and the walk never leaves
an atom by the bond it arrived on, which is true of the printed cycle since a
cycle traverses no bond twice.  Then the first entry bond and the first exit
bond are distinct: were they equal, the stretch of the walk from the entry
atom to the exit atom would be a closed walk of the same kind inside the
forest `D`, which `ee_forest_no_closed_walk` excludes, unless entry and exit
are the same step, which the no-backtracking hypothesis excludes. -/
theorem ee_exists_crossing_bonds_of_forest
    (hbond : M.BondOrientationWellFormed) {D : Finset M.Atom}
    (hforest : M.recollisionNumber hbond D = 0) {head : M.Atom}
    {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hnoback : M.eeNoBacktrack steps) (hstart : head ∉ D)
    (hend : M.eeAtomAt head steps steps.length ∉ D)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧ M.eeAtomAt head steps k ∈ D) :
    ∃ (i j : ℕ) (entryBond exitBond : M.BondEdge) (n n' : M.AtomIn D),
      0 < i ∧ i ≤ j ∧ j < steps.length ∧
        M.eeBondAt steps (i - 1) = some entryBond ∧
        M.eeBondAt steps j = some exitBond ∧
        n.1 = M.eeAtomAt head steps i ∧ n'.1 = M.eeAtomAt head steps j ∧
        M.eeCrossesAt hbond D entryBond n.1
          (M.eeAtomAt head steps (i - 1)) ∧
        M.eeCrossesAt hbond D exitBond n'.1
          (M.eeAtomAt head steps (j + 1)) ∧
        M.SameBondComponentWithin D n n' ∧ entryBond ≠ exitBond := by
  obtain ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, hentryAt,
    hexitAt, hn, hn', hentry, hexit, hsame, _, hsegment⟩ :=
    ee_exists_crossing_bonds hbond hwalk hstart hend hmeet
  refine ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, hentryAt,
    hexitAt, hn, hn', hentry, hexit, hsame, ?_⟩
  intro hEq
  rw [hEq] at hentry hentryAt
  obtain ⟨hinside, _⟩ := ee_crossesAt_endpoints_eq hentry hexit
  have hclosed : M.eeAtomAt head steps i = M.eeAtomAt head steps j := by
    rw [← hn, ← hn', hinside]
  rcases Nat.eq_or_lt_of_le hij with hEqij | hltij
  · refine hnoback (i - 1) exitBond exitBond (by omega) hentryAt ?_ rfl
    have hidx : i - 1 + 1 = j := by omega
    rw [hidx]
    exact hexitAt
  · have hbondVal : ∀ (m : ℕ) (bond : M.BondEdge),
        M.eeBondAt steps (i + m) = some bond →
          (M.eeBondAt steps (i + m)).getD entryBond = bond := by
      intro m bond hb
      rw [hb]
      rfl
    have hne := ee_forest_no_closed_walk hbond hforest (j - i) (by omega)
      (fun m => M.eeAtomAt head steps (i + m))
      (fun m => (M.eeBondAt steps (i + m)).getD entryBond)
      (fun m hm => hsegment (i + m) (by omega) (by omega))
      (by
        intro m hm
        obtain ⟨bond, hb, hjoin⟩ :=
          ee_bondWalk_step (i + m) head steps hwalk (by omega)
        show M.eeJoins hbond ((M.eeBondAt steps (i + m)).getD entryBond)
          (M.eeAtomAt head steps (i + m))
          (M.eeAtomAt head steps (i + (m + 1)))
        rw [hbondVal m bond hb]
        have hidx : i + (m + 1) = i + m + 1 := by omega
        rw [hidx]
        exact hjoin)
      (by
        intro m hm
        obtain ⟨b1, hb1, _⟩ :=
          ee_bondWalk_step (i + m) head steps hwalk (by omega)
        obtain ⟨b2, hb2, _⟩ :=
          ee_bondWalk_step (i + (m + 1)) head steps hwalk (by omega)
        show (M.eeBondAt steps (i + m)).getD entryBond ≠
          (M.eeBondAt steps (i + (m + 1))).getD entryBond
        rw [hbondVal m b1 hb1, hbondVal (m + 1) b2 hb2]
        refine hnoback (i + m) b1 b2 (by omega) hb1 ?_
        have hidx : i + m + 1 = i + (m + 1) := by omega
        rw [hidx]
        exact hb2)
    refine hne ?_
    show M.eeAtomAt head steps (i + 0) = M.eeAtomAt head steps (i + (j - i))
    have hidx : i + (j - i) = j := by omega
    rw [hidx, Nat.add_zero]
    exact hclosed

/-- The printed cycle case of page 149 in one statement: for a closed walk
that never leaves an atom by the bond it arrived on, starts outside the
forest `D` and meets `D`, the first entry bond and the first exit bond are
distinct.  Here the printed "it must then exit" is free: the walk ends where
it started, outside `D`. -/
theorem ee_exists_crossing_bonds_of_cycle
    (hbond : M.BondOrientationWellFormed) {D : Finset M.Atom}
    (hforest : M.recollisionNumber hbond D = 0) {head : M.Atom}
    {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hnoback : M.eeNoBacktrack steps) (hstart : head ∉ D)
    (hclosed : M.eeAtomAt head steps steps.length = head)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧ M.eeAtomAt head steps k ∈ D) :
    ∃ (i j : ℕ) (entryBond exitBond : M.BondEdge) (n n' : M.AtomIn D),
      0 < i ∧ i ≤ j ∧ j < steps.length ∧
        M.eeBondAt steps (i - 1) = some entryBond ∧
        M.eeBondAt steps j = some exitBond ∧
        n.1 = M.eeAtomAt head steps i ∧ n'.1 = M.eeAtomAt head steps j ∧
        M.eeCrossesAt hbond D entryBond n.1
          (M.eeAtomAt head steps (i - 1)) ∧
        M.eeCrossesAt hbond D exitBond n'.1
          (M.eeAtomAt head steps (j + 1)) ∧
        M.SameBondComponentWithin D n n' ∧ entryBond ≠ exitBond :=
  ee_exists_crossing_bonds_of_forest hbond hforest hwalk hnoback hstart
    (by rw [hclosed]; exact hstart) hmeet

/-- An auxiliary variant of the same conclusion for a walk that repeats no
atom: such a walk cannot leave `D` by the bond it entered by, because the two
outside endpoints sit at the distinct positions `i - 1` and `j + 1`.  This is
NOT the printed `e != e'` clause: the walk of that clause is the closed cycle
of page 149, whose first and last atoms are equal, so it is never `Nodup`.
This variant applies to a simple path instead. -/
theorem ee_exists_crossing_bonds_of_nodup
    (hbond : M.BondOrientationWellFormed) {D : Finset M.Atom}
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hnodup : (head :: steps.map Prod.snd).Nodup) (hstart : head ∉ D)
    (hend : M.eeAtomAt head steps steps.length ∉ D)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧ M.eeAtomAt head steps k ∈ D) :
    ∃ (i j : ℕ) (entryBond exitBond : M.BondEdge) (n n' : M.AtomIn D),
      0 < i ∧ i ≤ j ∧ j < steps.length ∧
        M.eeBondAt steps (i - 1) = some entryBond ∧
        M.eeBondAt steps j = some exitBond ∧
        n.1 = M.eeAtomAt head steps i ∧ n'.1 = M.eeAtomAt head steps j ∧
        M.eeCrossesAt hbond D entryBond n.1
          (M.eeAtomAt head steps (i - 1)) ∧
        M.eeCrossesAt hbond D exitBond n'.1
          (M.eeAtomAt head steps (j + 1)) ∧
        M.SameBondComponentWithin D n n' ∧ entryBond ≠ exitBond := by
  obtain ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, hentryAt,
    hexitAt, hn, hn', hentry, hexit, hsame, _, _⟩ :=
    ee_exists_crossing_bonds hbond hwalk hstart hend hmeet
  refine ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, hentryAt,
    hexitAt, hn, hn', hentry, hexit, hsame, ?_⟩
  intro hEq
  rw [hEq] at hentry
  obtain ⟨_, houtside⟩ := ee_crossesAt_endpoints_eq hentry hexit
  have hlen : (steps.map Prod.snd).length = steps.length := by simp
  have hidx : i - 1 = j + 1 :=
    ee_nth_inj_of_nodup (i - 1) (j + 1) head (steps.map Prod.snd) hnodup
      (by rw [hlen]; omega) (by rw [hlen]; omega) houtside
  omega

/-! ### Producing a walk from a connectivity hypothesis -/

/-- Reachability by a symmetric relation is symmetric. -/
theorem ee_reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ x y : α, r x y → r y x) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymm _ _ hstep) ih

/-- For a symmetric relation the equivalence closure is reachability. -/
theorem ee_reflTransGen_of_eqvGen {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ x y : α, r x y → r y x) {a b : α}
    (h : Relation.EqvGen r a b) : Relation.ReflTransGen r a b := by
  induction h with
  | rel _ _ hxy => exact Relation.ReflTransGen.single hxy
  | refl _ => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact ee_reflTransGen_symm hsymm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The printed "there exists a path going from an atom on `p` to an atom on
..." turned into a bond walk: bond connectivity between two atoms produces a
walk from one to the other, recording a bond identity at every step. -/
theorem ee_reachable_walk (hbond : M.BondOrientationWellFormed)
    {a b : M.Atom} (h : Relation.ReflTransGen M.BondAdjacent a b) :
    ∃ steps : List (M.BondEdge × M.Atom), M.eeIsBondWalk hbond a steps ∧
      M.eeAtomAt a steps steps.length = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], trivial, rfl⟩
  | head hstep _ ih =>
    obtain ⟨steps, hwalk, hlast⟩ := ih
    obtain ⟨bond, hjoin⟩ := ee_exists_joins hbond hstep
    exact ⟨(bond, _) :: steps, ⟨hjoin, hwalk⟩, by simpa using hlast⟩

/-- The same bridge starting from the component relation of a larger atom set
`S`, which is how the paper supplies its path: "`p ~_{zD} p'`, we consider a
path going from an atom on `p` to an atom on `p'` within `M~_[zD:z0]`".  The
resulting walk stays inside `S`. -/
theorem ee_reachable_walk_within (hbond : M.BondOrientationWellFormed)
    {S : Finset M.Atom} {x y : M.AtomIn S}
    (h : M.SameBondComponentWithin S x y) :
    ∃ steps : List (M.BondEdge × M.Atom), M.eeIsBondWalk hbond x.1 steps ∧
      (∀ atom ∈ x.1 :: steps.map Prod.snd, atom ∈ S) ∧
      M.eeAtomAt x.1 steps steps.length = y.1 := by
  have hreach : Relation.ReflTransGen
      (fun u v : M.AtomIn S => M.BondAdjacent u.1 v.1) x y :=
    ee_reflTransGen_of_eqvGen (fun _ _ huv => M.bondAdjacent_symm huv) h
  clear h
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[], trivial, ?_, rfl⟩
    intro atom hatom
    rw [List.map_nil, List.mem_singleton] at hatom
    rw [hatom]
    exact y.2
  | @head u _ hstep _ ih =>
    obtain ⟨steps, hwalk, hmem, hlast⟩ := ih
    obtain ⟨bond, hjoin⟩ := ee_exists_joins hbond hstep
    refine ⟨(bond, _) :: steps, ⟨hjoin, hwalk⟩, ?_, by simpa using hlast⟩
    intro atom hatom
    rw [List.map_cons] at hatom
    rcases List.mem_cons.mp hatom with rfl | hatom'
    · exact u.2
    · exact hmem atom hatom'

/-- Every position of a walk contained in `S` is an atom of `S`. -/
theorem ee_atomAt_mem_of_subset (M : RawIncidence) {S : Finset M.Atom}
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hsub : ∀ atom ∈ head :: steps.map Prod.snd, atom ∈ S) (k : ℕ)
    (hk : k ≤ steps.length) : M.eeAtomAt head steps k ∈ S :=
  hsub _ (M.ee_atomAt_mem head steps k hk)

/-- A crossing bond of a walk contained in `S` runs between `D` and `S \ D`.
-/
theorem ee_crossesAt_mem_sdiff {hbond : M.BondOrientationWellFormed}
    {D S : Finset M.Atom} {bond : M.BondEdge} {inside outside : M.Atom}
    (h : M.eeCrossesAt hbond D bond inside outside) (hmem : outside ∈ S) :
    inside ∈ D ∧ outside ∈ S \ D :=
  ⟨h.1, Finset.mem_sdiff.mpr ⟨hmem, h.2.1⟩⟩

/-- The printed "we obtain two bonds between `M_U` and `M_D`" for a walk
contained in an ambient atom set `S`: each of the two crossing bonds has its
inner endpoint in `D` and its outer endpoint in `S \ D`.  Which atoms of `S`
make up the printed `M_U` is left to the caller; all that is proved is that
the two outer endpoints avoid `D` and belong to `S`. -/
theorem ee_exists_crossing_bonds_within
    (hbond : M.BondOrientationWellFormed) {D S : Finset M.Atom}
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hsub : ∀ atom ∈ head :: steps.map Prod.snd, atom ∈ S)
    (hstart : head ∉ D)
    (hend : M.eeAtomAt head steps steps.length ∉ D)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧ M.eeAtomAt head steps k ∈ D) :
    ∃ (i j : ℕ) (entryBond exitBond : M.BondEdge) (n n' : M.AtomIn D),
      0 < i ∧ i ≤ j ∧ j < steps.length ∧
        M.eeBondAt steps (i - 1) = some entryBond ∧
        M.eeBondAt steps j = some exitBond ∧
        n.1 = M.eeAtomAt head steps i ∧ n'.1 = M.eeAtomAt head steps j ∧
        M.eeCrossesAt hbond D entryBond n.1
          (M.eeAtomAt head steps (i - 1)) ∧
        M.eeCrossesAt hbond D exitBond n'.1
          (M.eeAtomAt head steps (j + 1)) ∧
        M.SameBondComponentWithin D n n' ∧
        M.eeAtomAt head steps (i - 1) ∈ S \ D ∧
        M.eeAtomAt head steps (j + 1) ∈ S \ D := by
  obtain ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, hentryAt,
    hexitAt, hn, hn', hentry, hexit, hsame, _, _⟩ :=
    ee_exists_crossing_bonds hbond hwalk hstart hend hmeet
  refine ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, hentryAt,
    hexitAt, hn, hn', hentry, hexit, hsame, ?_, ?_⟩
  · exact (ee_crossesAt_mem_sdiff hentry
      (M.ee_atomAt_mem_of_subset hsub (i - 1) (by omega))).2
  · exact (ee_crossesAt_mem_sdiff hexit
      (M.ee_atomAt_mem_of_subset hsub (j + 1) (by omega))).2

/-- Printed clause (ii), second alternative: "the other endpoint of `e`
belongs to `Z`".  The outer endpoint of the first entry bond sits at position
`i - 1`, and every position below `i` lies outside `D`, so that endpoint and
the first atom of the walk lie in one component of `S \ D`, for any atom set
`S` that contains the walk.  Nothing of the kind is proved for the exit bond:
after the first exit the walk may re-enter `D`. -/
theorem ee_prefix_sameComponent_outside
    (hbond : M.BondOrientationWellFormed) {D S : Finset M.Atom}
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps) {i : ℕ} (hipos : 0 < i)
    (hile : i ≤ steps.length)
    (hprefix : ∀ k : ℕ, k < i → M.eeAtomAt head steps k ∉ D)
    (hsub : ∀ k : ℕ, k ≤ steps.length → M.eeAtomAt head steps k ∈ S)
    (x y : M.AtomIn (S \ D)) (hx : x.1 = head)
    (hy : y.1 = M.eeAtomAt head steps (i - 1)) :
    M.SameBondComponentWithin (S \ D) x y := by
  refine ee_sameComponent_of_segment (M.eeAtomAt head steps) 0 (i - 1)
    ?_ ?_ x y ?_ ?_
  · intro k hk
    rw [Nat.zero_add]
    exact Finset.mem_sdiff.mpr ⟨hsub k (by omega), hprefix k (by omega)⟩
  · intro k hk
    rw [Nat.zero_add]
    obtain ⟨_, _, hjoin⟩ := ee_bondWalk_step k head steps hwalk (by omega)
    exact ee_bondAdjacent_of_joins hjoin
  · exact hx
  · rw [hy, Nat.zero_add]

end RawIncidence

end Boltzmann.Molecule
