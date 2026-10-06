module

public import Boltzmann.Molecule.Recollision
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic

/-!
# The post-refining (PL) argument with exceptions

Locked source: arXiv:2408.07818v3, proof of (12.17) inside the proof of
Proposition 12.11, printed page 141:

> "this is proved by repeating the (PL) argument in the proof of Proposition
> 12.3 but using Proposition 12.9 (3), (6) and (7).  In fact, start from any
> component `Z` in `M~_[(l1,0):z]`; by dividing each layer `l' > l1` into thin
> layers and using Proposition 12.9 (3), with at most `(Gamma + 1) sum_{l' >
> l1} R_l'` exceptions, we may assume `Z` contains a component of
> `M~_(l',0)` for some `l' >= l1` (note that the layer `l1` or `(l1, 0)` is
> unrefined).  Then by Proposition 12.9 (6) and Proposition 10.4 (5), this `Z`
> must intersect a particle line `p in r(M_l') subset p(M_{l'+1})`.  By
> Proposition 12.9 (7), with at most `2 R_{l'+1}` exceptions, this `p` must
> either intersect a component of `M~_(l'+1,0)` ..., or intersect a component
> of `M~_(l'+1,k)` (`k >= 1`) ..., or belong to `r(M_{l'+1})`.  In any case, by
> excluding the `2 R_{l'+1} + (Gamma + 1) R_{l'+1}` exceptions, this `Z` must
> intersect a particle line `p' in r(M_{l'+1})` ...  Repeating this process
> until reaching `r(M_l) = H` (at which time `Z` will intersect one of the
> `|H|` particle lines, leading to at most `|H|` choices) will then lead to at
> most
>
>     |H| + (Gamma + 1) sum_{l' > l1} R_l'
>            + sum_{l' >= l1} (2 R_{l'+1} + (Gamma + 1) R_{l'+1})
>
> choices for `Z`, which proves (12.17)."

and printed page 144, the proof of Proposition 12.13, which repeats the same
argument: "by repeating the (PL) argument using Proposition 12.9 (3), (6) and
(7) as in the proof of (12.17) in Proposition 12.11, we can bound the number of
components of `M`, `M~_>zU` and `M~_>zD` by `|H| + (2 Gamma + 4) R`".

The injectivity input of the printed argument is Remark 10.5, printed page 98:

> "Let `A` be a layer interval `M_[l1:l2]` (Definition 10.3), or any union of
> connected components of a layer interval, or the same for thin layers
> (defined in Definition 12.8 below). ...  This implies that (i) any particle
> line `p` can intersect at most one component of `A` ..."

## What this file contains

The printed argument is one counting scheme used repeatedly in Section 12: the
objects being counted are mapped to a set of targets, the map is injective on
the objects that are not "exceptions", and the count of the objects is then
bounded by the count of the targets plus the count of the exceptions.
Repeating the step along the layers accumulates the exception counts
additively.  In the statements below the map `f` is a total function; an
"exception" is an object excluded from the membership and injectivity
hypotheses, not a point where `f` fails to be defined.

* `plexcCardLeOfInjOn` is the one-step bound over a `Finset` source.
* `plexcCardLeOfNotGood` is the same over a source type assumed only `Finite`,
  with the non-exceptional objects singled out by a predicate `Good` that is
  *not* assumed decidable, and with the exceptions counted as `Nat.card` of
  the subtype `{a // not Good a}`; this is the form the component counts need,
  since `bondComponentNumber` is a `Fintype.card`.
* `plexcComponentNumber_le` specialises it to `M.bondComponentNumber`.
* `plexcAscent` iterates the step along a finite chain of levels: this is the
  printed "repeating this process until reaching `r(M_l) = H`".
* `PLComponentAscent`, `plexcAscentDataOfPick` and
  `plexcComponentAscentCardLe` record the structural condition of Remark 10.5
  that makes the injectivity field of `PLAscentData` satisfiable, and derive
  the printed "at most `|H|` choices" bound from it.
* `plexcCardLeMulOfFibre` and `plexcCardDivLeOfFibre` are the bounded-fibre
  steps of printed pages 139 and 150.

Nothing in this file is specific to layers, particle lines or thin layers: it
is the combinatorial skeleton only.  Which sets play the role of the targets
and which objects are the exceptions is supplied by the caller, from
Proposition 12.9(3), (6), (7) and Proposition 10.4(5), (7); the injectivity
input is supplied by the caller from Remark 10.5.

## Gaps

1. Remark 10.5 is printed only for `A` a layer interval `M_[l1:l2]`, a union
   of connected components of a layer interval, or the thin-layer analogue.
   `plexcComponentNumber_le` and `plexcComponentNumber_le_ascent` take an
   arbitrary `A : Finset M.Atom` and assume the injectivity outright; that
   `A` has the printed shape is never checked here.
2. `PLAscentData.step_injOn` asks that a map from targets to targets be
   injective off the exceptions.  Remark 10.5 does not supply this: it
   supplies injectivity of component-to-line.  The field is satisfiable when
   `tgt k` is the set of lines chosen one per component still in play at
   level `k`, and is in general unsatisfiable when `tgt k` is taken to be all
   of `r(M_l')`, in which case `plexcAscent` becomes vacuous for that
   instantiation.  `PLComponentAscent` records the printed structural
   condition and `plexcAscentDataOfPick` proves that it produces a
   `PLAscentData`; `plexcAscent` itself does not force a caller to go through
   that route.
3. Proposition 12.9(7)'s trichotomy -- "this `p` must either intersect a
   component of `M~_(l'+1,0)` ..., or intersect a component of
   `M~_(l'+1,k)` (`k >= 1`) ..., or belong to `r(M_{l'+1})`", with the
   parenthetical "in which case this component must be contained in `Z`" --
   is not formalised: the three cases are collapsed into a single
   unconstrained carrying map.
4. The printed exception numbers `(Gamma + 1) sum_{l' > l1} R_l'`,
   `2 R_{l'+1}`, `2 R_{l'+1} + (Gamma + 1) R_{l'+1}` and page 144's
   `(2 Gamma + 4) R` do not occur here; neither do `Gamma`, `R_l`, `H`,
   layers or thin layers.  The exception counts are cardinalities of the
   caller's own sets, and the arithmetic identity turning the printed
   two-piece sum into `|H| + (2 Gamma + 4) sum_{l' > l1} R_l'` is done at the
   caller (`Proposition1211.p1211_printed_sum_eq`).
5. Proposition 12.9(3), (6) and Proposition 10.4(5), (7) are inputs here, not
   results: the printed content of one step ("`Z` contains a component of
   `M~_(l',0)` for some `l' >= l1`"; "this `Z` must intersect a particle line
   `p in r(M_l')`") is assumed by the caller.
6. That the ascent terminates at `r(M_l) = H` is a hypothesis, not a theorem:
   `htop` of `plexcComponentAscentCardLe` here, and the caller's own `htop`
   for `plexcAscent`.
7. (12.17)'s strict bound `N_z < C2* (C6*)^{-1} R_l1`, and its left-hand side
   `N_z` of (12.16) -- "the number of components of `M~_[(l1,0):z]` that
   contains some `X_j`" -- are not formalised here: the theorems bound
   `M.bondComponentNumber A`, an unrestricted component count.  The
   restriction to components containing some `X_j` is put back by the caller
   (`Proposition1211.p1211ComponentNumber`).
-/

@[expose] public section

namespace Boltzmann.Molecule

set_option autoImplicit false
set_option warningAsError true

namespace RawIncidence

variable {M : RawIncidence}

/-- **One step of the (PL) argument.**

`s` is the set of objects being counted, `tgt` the set of targets and `exc`
the exceptions.  `f` sends every object of `s` outside `exc` to a target, and
is injective on those objects.  Then the number of objects is at most the
number of targets plus the number of exceptions.

In the printed applications the injectivity hypothesis comes from Remark 10.5,
"any particle line `p` can intersect at most one component of `A`" (printed
page 98), which the paper states only for `A` a layer interval, a union of
connected components of one, or the thin-layer analogue.  Here it is a
hypothesis and nothing about `A` is checked. -/
theorem plexcCardLeOfInjOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s exc : Finset α) (f : α → β) (tgt : Finset β)
    (hmem : ∀ a ∈ s, a ∉ exc → f a ∈ tgt)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, a₁ ∉ exc → a₂ ∉ exc → f a₁ = f a₂ →
      a₁ = a₂) :
    s.card ≤ tgt.card + exc.card := by
  classical
  have hgood : (s \ exc).card ≤ tgt.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_sdiff] at ha
      simpa only [Finset.mem_coe] using hmem a ha.1 ha.2
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_coe, Finset.mem_sdiff] at ha₁ ha₂
      exact hinj a₁ ha₁.1 a₂ ha₂.1 ha₁.2 ha₂.2 heq
  have hsplit : (s \ exc).card + (s ∩ exc).card = s.card :=
    Finset.card_sdiff_add_card_inter s exc
  have hinter : (s ∩ exc).card ≤ exc.card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- **One step of the (PL) argument, over a whole finite type of objects.**

This is the form the component counts need: `bondComponentNumber` is a
cardinality of a type, so the objects come as a type and the exceptions are
singled out by a predicate.  The predicate `Good` is not assumed decidable
(the proof opens with `classical`), and the exception count is `Nat.card` of
the subtype of exceptional objects.  The only instances assumed are `Finite`
on the source and `DecidableEq` on the target. -/
theorem plexcCardLeOfNotGood {α β : Type*} [Finite α] [DecidableEq β]
    (Good : α → Prop) (f : α → β) (tgt : Finset β)
    (hmem : ∀ a, Good a → f a ∈ tgt)
    (hinj : ∀ a₁ a₂, Good a₁ → Good a₂ → f a₁ = f a₂ → a₁ = a₂) :
    Nat.card α ≤ tgt.card + Nat.card {a : α // ¬ Good a} := by
  classical
  have hfin : Fintype α := Fintype.ofFinite α
  have hcardα : Nat.card α = (Finset.univ : Finset α).card := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have hcardbad :
      Nat.card {a : α // ¬ Good a} =
        (Finset.univ.filter fun a => ¬ Good a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit :
      (Finset.univ.filter fun a => Good a).card +
          (Finset.univ.filter fun a => ¬ Good a).card =
        (Finset.univ : Finset α).card :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun a => Good a)
  have hgood : (Finset.univ.filter fun a => Good a).card ≤ tgt.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha
      simpa only [Finset.mem_coe] using hmem a ha.2
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      exact hinj a₁ a₂ ha₁.2 ha₂.2 heq
  omega

/-- **The (PL) bound for a component count.**

`M.bondComponentNumber A` is bounded by the number of targets plus the number
of exceptional components, whenever every non-exceptional component of `A` is
assigned a target and distinct non-exceptional components get distinct
targets.

`A : Finset M.Atom` is arbitrary: the paper's Remark 10.5, which is what
supplies `hinj` in the printed applications, holds only for `A` a layer
interval, a union of connected components of one, or the thin-layer analogue,
and that restriction is the caller's obligation, not a hypothesis here. -/
theorem plexcComponentNumber_le {β : Type*} [DecidableEq β]
    (M : RawIncidence) (A : Finset M.Atom)
    (Good : M.BondComponent A → Prop)
    (f : M.BondComponent A → β) (tgt : Finset β)
    (hmem : ∀ c, Good c → f c ∈ tgt)
    (hinj : ∀ c₁ c₂, Good c₁ → Good c₂ → f c₁ = f c₂ → c₁ = c₂) :
    M.bondComponentNumber A ≤
      tgt.card + Nat.card {c : M.BondComponent A // ¬ Good c} := by
  classical
  have hcard : M.bondComponentNumber A = Nat.card (M.BondComponent A) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  rw [hcard]
  exact plexcCardLeOfNotGood Good f tgt hmem hinj

/-- The data of one level of the printed ascent: at level `k` the objects
still in play are `tgt k`, the exceptions are `exc k`, and `step k` carries a
non-exceptional object of level `k` to an object of level `k + 1`.

`step_injOn` is a genuine assumption and is *not* Remark 10.5: the printed
argument nowhere asserts that the carrying map from particle lines to particle
lines is injective, and it is false if `tgt k` is read as the whole of
`r(M_l')`.  It is satisfiable when `tgt k` is the set of lines chosen one per
component still in play at level `k`; `PLComponentAscent` below records that
condition and `plexcAscentDataOfPick` proves that it yields a
`PLAscentData`. -/
structure PLAscentData (β : Type*) (n : ℕ) where
  /-- The objects in play at each level. -/
  tgt : ℕ → Finset β
  /-- The exceptional objects of each level. -/
  exc : ℕ → Finset β
  /-- The map carrying a non-exceptional object one level up. -/
  step : ℕ → β → β
  /-- A non-exceptional object of level `k` is carried into level `k + 1`. -/
  step_mem : ∀ k, k < n → ∀ b ∈ tgt k, b ∉ exc k → step k b ∈ tgt (k + 1)
  /-- The carrying map is injective off the exceptions.  See the structure
  docstring and gap 2 of the module header: this is an assumption on the
  instantiation of `tgt`, not a consequence of Remark 10.5. -/
  step_injOn : ∀ k, k < n → ∀ b₁ ∈ tgt k, ∀ b₂ ∈ tgt k, b₁ ∉ exc k →
    b₂ ∉ exc k → step k b₁ = step k b₂ → b₁ = b₂

/-- **The iterated (PL) argument, by induction on the number of levels still
to climb.** -/
theorem plexcAscentAux {β : Type*} [DecidableEq β] {n : ℕ}
    (D : PLAscentData β n) :
    ∀ d : ℕ, ∀ k : ℕ, k + d = n →
      (D.tgt k).card ≤
        (D.tgt n).card + ∑ j ∈ Finset.Ico k n, (D.exc j).card := by
  classical
  intro d
  induction d with
  | zero =>
      intro k hk
      have hkn : k = n := by omega
      subst hkn
      simp
  | succ d ih =>
      intro k hk
      have hlt : k < n := by omega
      have hstep : (D.tgt k).card ≤ (D.tgt (k + 1)).card + (D.exc k).card :=
        plexcCardLeOfInjOn (D.tgt k) (D.exc k) (D.step k) (D.tgt (k + 1))
          (fun b hb hgood => D.step_mem k hlt b hb hgood)
          (fun b₁ hb₁ b₂ hb₂ hg₁ hg₂ heq =>
            D.step_injOn k hlt b₁ hb₁ b₂ hb₂ hg₁ hg₂ heq)
      have hrec :
          (D.tgt (k + 1)).card ≤
            (D.tgt n).card + ∑ j ∈ Finset.Ico (k + 1) n, (D.exc j).card :=
        ih (k + 1) (by omega)
      have hsum :
          ∑ j ∈ Finset.Ico k n, (D.exc j).card =
            (D.exc k).card + ∑ j ∈ Finset.Ico (k + 1) n, (D.exc j).card :=
        Finset.sum_eq_sum_Ico_succ_bot hlt (fun j => (D.exc j).card)
      omega

/-- **The iterated (PL) argument.**

"Repeating this process until reaching `r(M_l) = H` ... will then lead to at
most `|H| + ...` choices."  The count at level `k` is at most the count at the
top level `n` plus the accumulated exception counts of the levels
`k, ..., n - 1`.

This is only the per-step half of the printed sum.  The printed bound has two
structurally different pieces: a one-time `(Gamma + 1) sum_{l' > l1} R_l'`,
incurred once at the start of the ascent and summed over `l' > l1`, and a
per-step `sum_{l' >= l1} (2 R_{l'+1} + (Gamma + 1) R_{l'+1})`.  Only the
second is the sum over `Finset.Ico k n` here; the first lands in the separate
`Nat.card {c // not Good c}` slot of `plexcComponentNumber_le`, and the
index-range offset between `Ioc l1 ellHi` and `Ico l1 ellHi` is repackaged by
the caller (`Proposition1211.p1211_printed_sum_eq`). -/
theorem plexcAscent {β : Type*} [DecidableEq β] {n : ℕ}
    (D : PLAscentData β n) (k : ℕ) (hk : k ≤ n) :
    (D.tgt k).card ≤
      (D.tgt n).card + ∑ j ∈ Finset.Ico k n, (D.exc j).card :=
  plexcAscentAux D (n - k) k (by omega)

/-! ## The structural condition behind `step_injOn`

Remark 10.5 (printed page 98) says "any particle line `p` can intersect at
most one component of `A`", so what it supplies is injectivity of the map
*component to particle line*, not injectivity of a map from particle lines to
particle lines.  The printed ascent holds one component `Z` fixed and moves
the particle line it is made to intersect up one layer at a time, so the data
it actually produces is: a set of components still in play at each level, one
chosen particle line per component at each level, and a set of exceptional
lines at each level.  The structure below records exactly that. -/

/-- The printed input of the ascent: `carr k` is the set of components still
in play at level `k`, `pick k c` is the particle line that the component `c`
is made to intersect at level `k`, and `exc k` is the set of exceptional lines
of level `k`. -/
structure PLComponentAscent (β γ : Type*) (n : ℕ) where
  /-- The components still in play at each level. -/
  carr : ℕ → Finset γ
  /-- The particle line chosen for a component at each level. -/
  pick : ℕ → γ → β
  /-- The exceptional lines of each level. -/
  exc : ℕ → Finset β
  /-- Remark 10.5: a particle line intersects at most one component, so
  distinct components still in play carry distinct chosen lines. -/
  pick_injOn : ∀ k, ∀ c₁ ∈ carr k, ∀ c₂ ∈ carr k,
    pick k c₁ = pick k c₂ → c₁ = c₂
  /-- A component whose level-`k` line is not exceptional stays in play at
  level `k + 1`: the printed "by excluding the exceptions, this `Z` must
  intersect a particle line `p' in r(M_{l'+1})`". -/
  carr_step : ∀ k, k < n → ∀ c ∈ carr k, pick k c ∉ exc k → c ∈ carr (k + 1)

/-- **The printed structural condition produces a `PLAscentData`.**

From the data of a `PLComponentAscent` one builds a `PLAscentData` whose
level-`k` targets are exactly the lines chosen for the components still in
play at level `k` and whose exceptions are the exceptional lines.  The
carrying map sends the line chosen for a component `c` at level `k` to the
line chosen for the same `c` at level `k + 1`; its injectivity off the
exceptions comes from Remark 10.5 applied at level `k + 1`.  This is what
makes `PLAscentData.step_injOn` satisfiable in the printed situation. -/
theorem plexcAscentDataOfPick {β γ : Type*} [DecidableEq β] {n : ℕ}
    (A : PLComponentAscent β γ n) :
    ∃ D : PLAscentData β n,
      (∀ k, D.tgt k = (A.carr k).image (A.pick k)) ∧
        ∀ k, D.exc k = A.exc k := by
  classical
  obtain ⟨step, hstepdef⟩ :
      ∃ step : ℕ → β → β, step = fun k b =>
        if h : ∃ c, c ∈ A.carr k ∧ A.pick k c = b then A.pick (k + 1) h.choose
        else b := ⟨_, rfl⟩
  have key : ∀ k, k < n → ∀ b ∈ (A.carr k).image (A.pick k), b ∉ A.exc k →
      ∃ c ∈ A.carr (k + 1),
        A.pick k c = b ∧ step k b = A.pick (k + 1) c := by
    intro k hkn b hb hbexc
    have hex : ∃ c, c ∈ A.carr k ∧ A.pick k c = b := by
      simpa only [Finset.mem_image] using hb
    have hcarr : hex.choose ∈ A.carr (k + 1) :=
      A.carr_step k hkn hex.choose hex.choose_spec.1
        (by rw [hex.choose_spec.2]; exact hbexc)
    refine ⟨hex.choose, hcarr, hex.choose_spec.2, ?_⟩
    simp only [hstepdef]
    exact dite_eq_left hex
  refine ⟨⟨fun k => (A.carr k).image (A.pick k), A.exc, step, ?_, ?_⟩,
    fun _ => rfl, fun _ => rfl⟩
  · intro k hkn b hb hbexc
    obtain ⟨c, hc, _, hcs⟩ := key k hkn b hb hbexc
    rw [hcs]
    exact Finset.mem_image_of_mem _ hc
  · intro k hkn b₁ hb₁ b₂ hb₂ he₁ he₂ heq
    obtain ⟨c₁, hc₁, hp₁, hs₁⟩ := key k hkn b₁ hb₁ he₁
    obtain ⟨c₂, hc₂, hp₂, hs₂⟩ := key k hkn b₂ hb₂ he₂
    rw [hs₁, hs₂] at heq
    have hcc : c₁ = c₂ := A.pick_injOn (k + 1) c₁ hc₁ c₂ hc₂ heq
    rw [← hp₁, ← hp₂, hcc]

/-- **The printed ascent, for the components it actually counts.**

"Repeating this process until reaching `r(M_l) = H` (at which time `Z` will
intersect one of the `|H|` particle lines, leading to at most `|H|` choices)":
the number of components still in play at level `k` is at most `|H|` plus the
number of exceptional lines of the levels `k, ..., n - 1`.  `htop` is the
printed `r(M_l) = H`, here in the weaker form "at level `n` every chosen line
lies in `H`". -/
theorem plexcComponentAscentCardLe {β γ : Type*} [DecidableEq β] {n : ℕ}
    (A : PLComponentAscent β γ n) (k : ℕ) (hk : k ≤ n) (H : Finset β)
    (htop : ∀ c ∈ A.carr n, A.pick n c ∈ H) :
    (A.carr k).card ≤ H.card + ∑ j ∈ Finset.Ico k n, (A.exc j).card := by
  classical
  obtain ⟨D, htgt, hexc⟩ := plexcAscentDataOfPick A
  have hasc := plexcAscent D k hk
  rw [htgt k, htgt n] at hasc
  have himg : ((A.carr k).image (A.pick k)).card = (A.carr k).card :=
    Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h =>
      A.pick_injOn k c₁ hc₁ c₂ hc₂ h
  have htopcard : ((A.carr n).image (A.pick n)).card ≤ H.card := by
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨c, hc, hbc⟩ := Finset.mem_image.mp hb
    rw [← hbc]
    exact htop c hc
  have hsum : ∑ j ∈ Finset.Ico k n, (D.exc j).card =
      ∑ j ∈ Finset.Ico k n, (A.exc j).card :=
    Finset.sum_congr rfl fun j _ => by rw [hexc j]
  omega

/-- **The one-step bound and the ascent, composed.**

Each non-exceptional component of `A` is assigned an object of level `0`
injectively, and level `0` is then carried up to level `n` with bounded
exceptions at each step; the bound is the size of the top level plus the
accumulated exception counts, plus the components that were exceptional to
begin with.

This is a convenience composition of `plexcComponentNumber_le` and
`plexcAscent` and it is not used anywhere in this development: the callers
start the ascent at a level `l1` that need not be `0`, so they compose the two
theorems by hand. -/
theorem plexcComponentNumber_le_ascent {β : Type*} [DecidableEq β] {n : ℕ}
    (M : RawIncidence) (A : Finset M.Atom) (D : PLAscentData β n)
    (Good : M.BondComponent A → Prop) (f : M.BondComponent A → β)
    (hmem : ∀ c, Good c → f c ∈ D.tgt 0)
    (hinj : ∀ c₁ c₂, Good c₁ → Good c₂ → f c₁ = f c₂ → c₁ = c₂) :
    M.bondComponentNumber A ≤
      (D.tgt n).card + ∑ j ∈ Finset.Ico 0 n, (D.exc j).card +
        Nat.card {c : M.BondComponent A // ¬ Good c} := by
  have hstep := M.plexcComponentNumber_le A Good f (D.tgt 0) hmem hinj
  have hasc := plexcAscent D 0 (Nat.zero_le n)
  omega

/-! ## Bounded fibres

Section 12 repeatedly turns "each target is obtained from at most `k` sources"
into a lower bound on the number of targets: "each `{33A}` molecule can be so
obtained by at most 4 components, so `#{33A} >= #cyc.comp(MD)/4`" (printed page
139), "each bottom end may be involved in two initial links" and "the `B`
weakly degenerate atoms and pairs lead to at least `B/4` good molecules"
(printed page 150).  The following two statements are that step. -/

/-- **Bounded fibres, natural-number form.**  If every source is sent to a
target and no target has more than `k` sources, then `|s| <= k * |t|`. -/
theorem plexcCardLeMulOfFibre {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (k : ℕ)
    (hmem : ∀ a ∈ s, f a ∈ t)
    (hfibre : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ k) :
    s.card ≤ k * t.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to hmem k hfibre

/-- **Bounded fibres, the division form the paper writes.**  `|s| / k <= |t|`
over the reals.  Positivity of `k` is not needed: for `k = 0` the hypotheses
force `s` to be empty, and `x / 0 = 0` in Lean in any case. -/
theorem plexcCardDivLeOfFibre {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (k : ℕ)
    (hmem : ∀ a ∈ s, f a ∈ t)
    (hfibre : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ k) :
    (s.card : ℝ) / (k : ℝ) ≤ (t.card : ℝ) := by
  have hcard := plexcCardLeMulOfFibre s t f k hmem hfibre
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ hkR]
    have hle : ((s.card : ℝ)) ≤ ((k * t.card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_mul] at hle
    rw [mul_comm]
    exact hle

end RawIncidence

end Boltzmann.Molecule
