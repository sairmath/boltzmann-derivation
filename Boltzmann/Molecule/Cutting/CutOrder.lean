module

public import Boltzmann.Molecule.Cutting.Prop122

/-!
# Definition 8.16 and Remark 8.17: ordering the components after cutting

Locked source: arXiv:2408.07818v3, printed pages 71--74.

The paragraph that motivates the ordering, printed page 73:

> "Note that the operators `IM1` and `IM2` in Proposition 8.14 in general do
> not commute (unless `M` has no fixed end).  Therefore, it is important to
> order the resulting components after cutting, such that `M1` which is cut as
> free always occurs to the left of `M2` which is cut as fixed (i.e. the
> operator `IM2` is applied first, and the corresponding variables are
> integrated first in the iterated integral).  This ordering is defined in the
> following definition."

Definition 8.16, printed page 74:

> "**Definition 8.16** (Ordering components after cutting).  Suppose a molecule
> `M` becomes a new molecule `M'` after a sequence of cutting operations; we
> refer to the connected components of `M'` as final components.  We define a
> total ordering `≺cut` between these final components inductively, as follows
> (see Figure 46 for an example):
>   (1) In the first cutting operation, suppose `M` is cut into `M1` (as free)
>       and `M2` (as fixed).  Then for any final component `X`, `Y` of `M'`, we
>       require that `X ≺cut Y` if `X ⊆ M1` and `Y ⊆ M2`.
>   (2) For the final components that are contained in `M1` (resp. in `M2`),
>       order them inductively using `≺cut` defined for the subsequent sequence
>       of cutting operations applied to `M1` (resp. to `M2`).
> If `M'` is the result of `M` after (deleting and) cutting, and `M'` is the
> disjoint union of its final components, i.e. `M' = M1 ⊔ ... ⊔ Mk` with
> `M1 ≺cut ... ≺cut Mk`, then we define the associated integral operator by
> `IM' = IM1 ∘ IM2 ∘ ... ∘ IMk`."

Remark 8.17, printed page 74:

> "**Remark 8.17.**  As explained above, if `Mi ≺cut Mj`, then the operator
> `IMj` is applied first, and the `Mj` variables are integrated first.  In many
> cases of the algorithm below, each time we will cut an elementary component
> as free, and work on the remaining molecule (cf. Remark 10.7 below); in this
> case `≺cut` is just the order of being cut, i.e. `Y ≺cut X` if and only if
> `Y` is cut before `X`.  This ordering will be useful in identifying a good
> molecule after splitting, see Definition 9.4 (3a), (3e).
>   Suppose we have a cutting sequence, and one of the cuttings breaks a
> maximal ov-segment `σ` as in Definition 8.3 and creates free and fixed ends.
> Then for any such fixed end `e`, there always exists a free end or bond `e'`
> such that `ze = ze'`, and we have `Y ≺cut X` where `X` and `Y` are the final
> components containing `e` and `e'` respectively.  In fact, we can choose `e'`
> to be the image of `e` under the mapping in Definition 8.12 (3), then
> `Y ≺cut X` follows from Definition 8.16 (1).  This will also be helpful in
> getting good molecules below."

The mapping that Remark 8.17 refers to, printed pages 71--72:

> "In order to define `IM'(Q)` and `IM1 ∘ IM2 (Q)` for the same `Q`, we need to
> match the vector variables for `M'` with those for `M`.  More precisely, we
> need to define the following two mappings:
>   * A mapping from the set of bonds plus free ends of `M` to that of `M'`;
>     this decides how we transform the function `Q` in (7.6) between the
>     integral variables of `M` and those of `M'`.
>   * A mapping from the set of new fixed ends of `M2` to the set of new bonds
>     plus free ends of `M1`; this decides, while evaluating `IM2 (Q)`, the
>     value that `zf` is fixed to be, for each fixed end `f` of `M2`."

> "**Definition 8.12** (Transformation of associated variables under cutting
> and deleting).  Suppose `M'` is formed from `M` by deleting or cutting.
> Define the following mappings: ...
>   (2) The case of cutting: no O-atoms.  As in Definition 8.3 (1), for each
>       bond `e` between `A` and `M\A` that is turned into a free end `e1 ∈ M1`
>       and a fixed end `e2 ∈ M2`, we define the mapping `e ↦ e1` and
>       `e2 ↦ e1`.  This means, we identify `ze` before cutting with `ze1`
>       after cutting, and also fix the fixed end variable `ze2` to be `ze1`.
>   (3) The case of cutting: general.  Let `σ` and related notions be as in
>       Definition 8.3 (2), we define the mapping as follows.  For each bond
>       `e ∈ σ`, consider the two atoms of `e`, and the one that is closer to
>       `p1`; we then map `e` to the free end `e' ∈ M'` at this atom.  For each
>       fixed end `e ∈ M2`, we map it to the same bottom edge `e' ∈ M1 ∩ σ` at
>       `p1` (it could be a free end or a bond).  For example, in Figure 16, we
>       have `ej ↦ e'j` and `fj ↦ e'1`.  We also identify and fix the relevant
>       variables as in (1)-(2)."

## What is formalized here, and what is not

*The order.*  A cutting sequence is recorded by the binary tree of its cuts:
`CutTree.cut l r` is one application of Definition 8.3, whose free side is cut
further by `l` and whose fixed side is cut further by `r`; `CutTree.piece s` is
a molecule that the sequence cuts no further.  `CutPrecedes` is then Definition
8.16 verbatim: its constructor `split` is clause (1), and its constructors
`free` and `fixed` are the two halves of clause (2).  The relation is stated for
arbitrary atom sets `X`, `Y`, exactly as the paper states clause (1) ("for any
final component `X`, `Y` of `M'`, we require that `X ≺cut Y` if `X ⊆ M1` and
`Y ⊆ M2`"); a final component of `M'` is one such set.

The order properties the paper asserts are proved, not assumed:
`cutPrecedes_irrefl`, `cutPrecedes_trans`, `cutPrecedes_asymm` (a strict partial
order on nonempty sets, once the two sides of every cut are disjoint, which is
what Definition 8.3 produces) and `cutPrecedes_total` together with
`cutPrecedes_trichotomy` (a strict total order).  Totality is proved at the
level of the pieces the sequence produces, which is where the paper's claim is
correct: Definition 8.16 never compares two distinct final components lying
inside one and the same uncut piece, and the algorithms of Sections 10--12
always cut connected pieces, so each piece carries exactly one final component.

*The order of being cut.*  The special case of Remark 8.17, where one piece is
cut off as free at each step and the work continues on the remaining molecule,
is the right spine `cutSpine`, and `cutPrecedes_cutSpine_append` together with
`not_cutPrecedes_cutSpine_append` is the remark's "`≺cut` is just the order of
being cut".

*The variables.*  The equality `ze = ze'` of Remark 8.17 is an identity between
Section 7 integration variables, which this layer does not carry; what is
carried is the combinatorial correspondence that supports it.  Cutting neither
creates nor destroys ports, so Definition 8.12's first mapping is the identity
on every port whose maximal ov-segment survives (`portForm_eq_of_segmentIntact`
here, and `piecePortForm_of_inside` for a segment lying inside the free side),
and its whole content sits on the segments that the cut breaks.  There
`CutFreeSidePartner` records a legitimate value of both of Definition 8.12's
mappings: a port at an atom of the free side, on the same maximal ov-segment of
the original molecule, carrying a bond or a free end in the piece -- the
paper's "(it could be a free end or a bond)".  Existence is
`exists_cutFreeSidePartner`, and `cutFreeSidePartner_of_portAtom_mem` says that
the paper's named representative (the bottom edge at `p1` in `M1 ∩ σ`) is one of
them whenever it exists.  Existence rather than a named choice is the robust
statement: when the highest atom `p1` of `A ∩ σ` is also the lowest atom `n-` of
`σ` and is a C-atom, `M1 ∩ σ` has no bottom edge at `p1` at all, while the
conclusion the paper draws from the mapping -- that all the `ze` along `σ`
coincide -- is insensitive to which port of `σ ∩ A` is chosen.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Cutting sequences as trees of cuts -/

/-- A cutting sequence of Definition 8.10, recorded as the binary tree of its
cutting operations. -/
inductive CutTree (M : RawIncidence) where
  /-- A molecule that the sequence cuts no further, given by its atom set. -/
  | piece (s : Finset M.Atom) : CutTree M
  /-- One cutting operation of Definition 8.3: `freeSide` records the
  subsequent cutting operations applied to the part `M1` cut as free, and
  `fixedSide` those applied to the part `M2` cut as fixed. -/
  | cut (freeSide fixedSide : CutTree M) : CutTree M

/-- The atoms of the molecule that a cutting sequence acts on. -/
def CutTree.support : CutTree M → Finset M.Atom
  | .piece s => s
  | .cut l r => l.support ∪ r.support

/-- The atoms of an uncut piece are its own atom set. -/
@[simp] theorem CutTree.support_piece (s : Finset M.Atom) :
    (CutTree.piece s).support = s := rfl

/-- Definition 8.3 splits the atoms of a molecule between its two sides. -/
@[simp] theorem CutTree.support_cut (l r : CutTree M) :
    (CutTree.cut l r).support = l.support ∪ r.support := rfl

/-- The atom set of one of the molecules that a cutting sequence cuts no
further.  Every final component of the resulting molecule lies inside exactly
one of these. -/
def CutTree.IsPiece : CutTree M → Finset M.Atom → Prop
  | .piece s, X => X = s
  | .cut l r, X => l.IsPiece X ∨ r.IsPiece X

/-- Definition 8.3 cuts `A` as free and `M\A` as fixed, so the two sides of
every cutting operation of a cutting sequence are disjoint. -/
def CutTree.Disjointed : CutTree M → Prop
  | .piece _ => True
  | .cut l r => Disjoint l.support r.support ∧ l.Disjointed ∧ r.Disjointed

/-- **Definition 8.16.**  The ordering `≺cut` of the final components after a
cutting sequence.

`split` is clause (1): in the cutting operation at hand, everything inside the
part cut as free precedes everything inside the part cut as fixed.  `free` and
`fixed` are the two halves of clause (2): final components lying inside `M1`
(resp. inside `M2`) are ordered by the ordering defined for the subsequent
cutting operations applied to `M1` (resp. to `M2`). -/
inductive CutPrecedes (M : RawIncidence) :
    CutTree M → Finset M.Atom → Finset M.Atom → Prop
  /-- Definition 8.16(1): `X ≺cut Y` if `X ⊆ M1` and `Y ⊆ M2`. -/
  | split {l r : CutTree M} {X Y : Finset M.Atom} :
      X ⊆ l.support → Y ⊆ r.support → CutPrecedes M (.cut l r) X Y
  /-- Definition 8.16(2) for the final components contained in `M1`. -/
  | free {l r : CutTree M} {X Y : Finset M.Atom} :
      CutPrecedes M l X Y → CutPrecedes M (.cut l r) X Y
  /-- Definition 8.16(2) for the final components contained in `M2`. -/
  | fixed {l r : CutTree M} {X Y : Finset M.Atom} :
      CutPrecedes M r X Y → CutPrecedes M (.cut l r) X Y

/-! ## The order properties of Definition 8.16 -/

/-- A nonempty set cannot lie inside both sides of a cutting operation. -/
theorem not_subset_both_of_disjoint {X L R : Finset M.Atom}
    (hd : Disjoint L R) (hne : X.Nonempty) (hL : X ⊆ L) (hR : X ⊆ R) :
    False := by
  obtain ⟨x, hx⟩ := hne
  exact Finset.disjoint_left.mp hd (hL hx) (hR hx)

/-- Both sets compared by `≺cut` lie inside the molecule being cut. -/
theorem cutPrecedes_subset (M : RawIncidence) :
    ∀ (t : CutTree M) {X Y : Finset M.Atom}, M.CutPrecedes t X Y →
      X ⊆ t.support ∧ Y ⊆ t.support := by
  intro t
  induction t with
  | piece _s => intro X Y h; cases h
  | cut _l _r ihl ihr =>
      intro X Y h
      cases h with
      | split hl hr =>
          exact ⟨fun x hx => Finset.mem_union_left _ (hl hx),
            fun x hx => Finset.mem_union_right _ (hr hx)⟩
      | free h' =>
          exact ⟨fun x hx => Finset.mem_union_left _ ((ihl h').1 hx),
            fun x hx => Finset.mem_union_left _ ((ihl h').2 hx)⟩
      | fixed h' =>
          exact ⟨fun x hx => Finset.mem_union_right _ ((ihr h').1 hx),
            fun x hx => Finset.mem_union_right _ ((ihr h').2 hx)⟩

/-- An uncut piece lies inside the molecule being cut. -/
theorem isPiece_subset (M : RawIncidence) :
    ∀ (t : CutTree M) {X : Finset M.Atom}, t.IsPiece X → X ⊆ t.support := by
  intro t
  induction t with
  | piece _s =>
      intro X hX
      subst hX
      exact Finset.Subset.refl _
  | cut _l _r ihl ihr =>
      intro X hX
      rcases hX with hl | hr
      · exact fun x hx => Finset.mem_union_left _ (ihl hl hx)
      · exact fun x hx => Finset.mem_union_right _ (ihr hr hx)

/-- **Definition 8.16 is irreflexive.**  No nonempty set precedes itself. -/
theorem cutPrecedes_irrefl (M : RawIncidence) :
    ∀ (t : CutTree M) {X : Finset M.Atom}, t.Disjointed → X.Nonempty →
      ¬ M.CutPrecedes t X X := by
  intro t
  induction t with
  | piece _s => intro X _ _ h; cases h
  | cut _l _r ihl ihr =>
      intro X hd hne h
      cases h with
      | split hl hr => exact not_subset_both_of_disjoint hd.1 hne hl hr
      | free h' => exact ihl hd.2.1 hne h'
      | fixed h' => exact ihr hd.2.2 hne h'

/-- **Definition 8.16 is transitive.** -/
theorem cutPrecedes_trans (M : RawIncidence) :
    ∀ (t : CutTree M) {X Y Z : Finset M.Atom}, t.Disjointed → Y.Nonempty →
      M.CutPrecedes t X Y → M.CutPrecedes t Y Z → M.CutPrecedes t X Z := by
  intro t
  induction t with
  | piece _s => intro X Y Z _ _ h₁ _; cases h₁
  | cut _l _r ihl ihr =>
      intro X Y Z hd hne h₁ h₂
      cases h₁ with
      | split hXl hYr =>
          cases h₂ with
          | split hYl _ =>
              exact (not_subset_both_of_disjoint hd.1 hne hYl hYr).elim
          | free h₂' =>
              exact (not_subset_both_of_disjoint hd.1 hne
                (M.cutPrecedes_subset _ h₂').1 hYr).elim
          | fixed h₂' =>
              exact CutPrecedes.split hXl (M.cutPrecedes_subset _ h₂').2
      | free h₁' =>
          cases h₂ with
          | split _ hZr =>
              exact CutPrecedes.split (M.cutPrecedes_subset _ h₁').1 hZr
          | free h₂' => exact CutPrecedes.free (ihl hd.2.1 hne h₁' h₂')
          | fixed h₂' =>
              exact (not_subset_both_of_disjoint hd.1 hne
                (M.cutPrecedes_subset _ h₁').2
                (M.cutPrecedes_subset _ h₂').1).elim
      | fixed h₁' =>
          cases h₂ with
          | split hYl _ =>
              exact (not_subset_both_of_disjoint hd.1 hne hYl
                (M.cutPrecedes_subset _ h₁').2).elim
          | free h₂' =>
              exact (not_subset_both_of_disjoint hd.1 hne
                (M.cutPrecedes_subset _ h₂').1
                (M.cutPrecedes_subset _ h₁').2).elim
          | fixed h₂' => exact CutPrecedes.fixed (ihr hd.2.2 hne h₁' h₂')

/-- **Definition 8.16 is asymmetric.** -/
theorem cutPrecedes_asymm (M : RawIncidence) (t : CutTree M)
    {X Y : Finset M.Atom} (hd : t.Disjointed) (hXne : X.Nonempty)
    (hYne : Y.Nonempty) (h : M.CutPrecedes t X Y) :
    ¬ M.CutPrecedes t Y X := fun h' =>
  M.cutPrecedes_irrefl t hd hXne (M.cutPrecedes_trans t hd hYne h h')

/-- **Definition 8.16 is total on the pieces produced by the sequence.**  Any
two distinct pieces of a cutting sequence are comparable. -/
theorem cutPrecedes_total (M : RawIncidence) :
    ∀ (t : CutTree M) {X Y : Finset M.Atom}, t.IsPiece X → t.IsPiece Y →
      X ≠ Y → M.CutPrecedes t X Y ∨ M.CutPrecedes t Y X := by
  intro t
  induction t with
  | piece _s =>
      intro X Y hX hY hne
      exact absurd (hX.trans hY.symm) hne
  | cut _l _r ihl ihr =>
      intro X Y hX hY hne
      rcases hX with hXl | hXr
      · rcases hY with hYl | hYr
        · exact (ihl hXl hYl hne).imp CutPrecedes.free CutPrecedes.free
        · exact Or.inl (CutPrecedes.split (M.isPiece_subset _ hXl)
            (M.isPiece_subset _ hYr))
      · rcases hY with hYl | hYr
        · exact Or.inr (CutPrecedes.split (M.isPiece_subset _ hYl)
            (M.isPiece_subset _ hXr))
        · exact (ihr hXr hYr hne).imp CutPrecedes.fixed CutPrecedes.fixed

/-- **Definition 8.16 is a strict total ordering of the pieces.**  Together
with `cutPrecedes_irrefl` and `cutPrecedes_asymm` this is trichotomy: at most
one of the three alternatives can hold for nonempty pieces of a cutting
sequence whose cuts are disjoint. -/
theorem cutPrecedes_trichotomy (M : RawIncidence) (t : CutTree M)
    {X Y : Finset M.Atom} (hX : t.IsPiece X) (hY : t.IsPiece Y) :
    M.CutPrecedes t X Y ∨ X = Y ∨ M.CutPrecedes t Y X := by
  by_cases hne : X = Y
  · exact Or.inr (Or.inl hne)
  · rcases M.cutPrecedes_total t hX hY hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-! ## Remark 8.17: cutting one piece as free at a time -/

/-- The cutting sequence of Remark 8.17: at each step one piece is cut off as
free and the work continues on the remaining molecule.  `M.cutSpine A cs` cuts
`A` first and then the pieces of `cs` in order. -/
def cutSpine (M : RawIncidence) : Finset M.Atom → List (Finset M.Atom) →
    CutTree M
  | A, [] => .piece A
  | A, B :: cs => .cut (.piece A) (M.cutSpine B cs)

/-- A one-step sequence cuts nothing. -/
theorem cutSpine_nil (M : RawIncidence) (A : Finset M.Atom) :
    M.cutSpine A [] = .piece A := rfl

/-- Each step of Remark 8.17's sequence cuts one piece as free and leaves the
rest of the sequence to the fixed side. -/
theorem cutSpine_cons (M : RawIncidence) (A B : Finset M.Atom)
    (cs : List (Finset M.Atom)) :
    M.cutSpine A (B :: cs) = .cut (.piece A) (M.cutSpine B cs) := rfl

/-- The atoms of Remark 8.17's sequence are the atoms of its pieces. -/
theorem mem_support_cutSpine (M : RawIncidence) :
    ∀ (A : Finset M.Atom) (cs : List (Finset M.Atom)) (x : M.Atom),
      x ∈ (M.cutSpine A cs).support ↔ ∃ X ∈ A :: cs, x ∈ X := by
  intro A cs
  induction cs generalizing A with
  | nil =>
      intro x
      constructor
      · intro hx; exact ⟨A, by simp, hx⟩
      · rintro ⟨Y, hY, hxY⟩
        rw [List.mem_singleton] at hY
        rw [cutSpine_nil, CutTree.support_piece]
        exact hY ▸ hxY
  | cons B cs' ih =>
      intro x
      rw [cutSpine_cons, CutTree.support_cut, CutTree.support_piece]
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxrest
        · exact ⟨A, by simp, hxA⟩
        · obtain ⟨Y, hY, hxY⟩ := (ih B x).mp hxrest
          exact ⟨Y, List.mem_cons_of_mem A hY, hxY⟩
      · rintro ⟨Y, hY, hxY⟩
        rcases List.mem_cons.mp hY with rfl | hY'
        · exact Finset.mem_union_left _ hxY
        · exact Finset.mem_union_right _ ((ih B x).mpr ⟨Y, hY', hxY⟩)

/-- Every member of Remark 8.17's sequence is a piece of it. -/
theorem isPiece_cutSpine_of_mem (M : RawIncidence) :
    ∀ (A : Finset M.Atom) (cs : List (Finset M.Atom)) {X : Finset M.Atom},
      X ∈ A :: cs → (M.cutSpine A cs).IsPiece X := by
  intro A cs
  induction cs generalizing A with
  | nil =>
      intro X hX
      rw [List.mem_singleton] at hX
      exact hX
  | cons B cs' ih =>
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact Or.inl rfl
      · exact Or.inr (ih B hX')

/-- Every member of Remark 8.17's sequence lies inside the molecule it cuts. -/
theorem subset_support_cutSpine_of_mem (M : RawIncidence) (A : Finset M.Atom)
    (cs : List (Finset M.Atom)) {X : Finset M.Atom} (hX : X ∈ A :: cs) :
    X ⊆ (M.cutSpine A cs).support :=
  M.isPiece_subset _ (M.isPiece_cutSpine_of_mem A cs hX)

/-- Successive cuts of Definition 8.3 remove disjoint sets of atoms, so
Remark 8.17's sequence has disjoint cuts. -/
theorem disjointed_cutSpine (M : RawIncidence) :
    ∀ (A : Finset M.Atom) (cs : List (Finset M.Atom)),
      (A :: cs).Pairwise (fun X Y => Disjoint X Y) →
        (M.cutSpine A cs).Disjointed := by
  intro A cs
  induction cs generalizing A with
  | nil => intro _; trivial
  | cons B cs' ih =>
      intro h
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
      refine ⟨?_, trivial, ih B htail⟩
      rw [CutTree.support_piece, Finset.disjoint_left]
      intro x hxA hxrest
      obtain ⟨Y, hY, hxY⟩ := (M.mem_support_cutSpine B cs' x).mp hxrest
      exact Finset.disjoint_left.mp (hhead Y hY) hxA hxY

/-- **Remark 8.17: `≺cut` is the order of being cut.**  If the sequence cuts
the pieces of `A :: cs` and then those of `ds`, then every piece of `A :: cs`
precedes every piece of `ds`. -/
theorem cutPrecedes_cutSpine_append (M : RawIncidence) :
    ∀ (A : Finset M.Atom) (cs ds : List (Finset M.Atom))
      {X Y : Finset M.Atom}, X ∈ A :: cs → Y ∈ ds →
        M.CutPrecedes (M.cutSpine A (cs ++ ds)) X Y := by
  intro A cs
  induction cs generalizing A with
  | nil =>
      intro ds X Y hX hY
      rw [List.mem_singleton] at hX
      subst hX
      cases ds with
      | nil => simp at hY
      | cons B ds' =>
          rw [List.nil_append, cutSpine_cons]
          exact CutPrecedes.split (Finset.Subset.refl _)
            (M.subset_support_cutSpine_of_mem B ds' hY)
  | cons C cs' ih =>
      intro ds X Y hX hY
      rw [List.cons_append, cutSpine_cons]
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact CutPrecedes.split (Finset.Subset.refl _)
          (M.subset_support_cutSpine_of_mem C (cs' ++ ds) (by simp [hY]))
      · exact CutPrecedes.fixed (ih C ds hX' hY)

/-- **Remark 8.17: the piece cut first precedes every later piece.** -/
theorem cutPrecedes_cutSpine_head (M : RawIncidence) (A : Finset M.Atom)
    (cs : List (Finset M.Atom)) {Y : Finset M.Atom} (hY : Y ∈ cs) :
    M.CutPrecedes (M.cutSpine A cs) A Y :=
  M.cutPrecedes_cutSpine_append A [] cs (by simp) hY

/-- **Remark 8.17: the converse half.**  A piece cut later never precedes a
piece cut earlier, so `≺cut` really is the order of being cut. -/
theorem not_cutPrecedes_cutSpine_append (M : RawIncidence)
    (A : Finset M.Atom) (cs ds : List (Finset M.Atom)) {X Y : Finset M.Atom}
    (hpair : (A :: (cs ++ ds)).Pairwise (fun U V => Disjoint U V))
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hX : X ∈ A :: cs) (hY : Y ∈ ds) :
    ¬ M.CutPrecedes (M.cutSpine A (cs ++ ds)) Y X :=
  M.cutPrecedes_asymm _ (M.disjointed_cutSpine A (cs ++ ds) hpair) hXne hYne
    (M.cutPrecedes_cutSpine_append A cs ds hX hY)

/-! ## Definition 8.3(2): the maximal ov-segments a cut affects -/

/-- **Definition 8.3(2).**  A maximal ov-segment is affected by cutting `A` as
free out of the state `S` when it is still intact in `S` and "contains an atom
in `A` and an atom in `M\A`". -/
def SegmentAffected (M : RawIncidence) (S A : Finset M.Atom) (e : M.Edge) :
    Prop :=
  M.SegmentIntact S e ∧ ¬ M.SegmentIntact A e ∧ ∃ b ∈ M.segmentAtoms e, b ∈ A

/-- Being affected depends only on the maximal ov-segment, not on the edge
chosen to name it. -/
theorem segmentAffected_congr (M : RawIncidence) (S A : Finset M.Atom)
    {e f : M.Edge} (h : M.SameMaximalOvSegment e f) :
    M.SegmentAffected S A e ↔ M.SegmentAffected S A f := by
  unfold SegmentAffected
  rw [M.segmentIntact_congr S h, M.segmentIntact_congr A h,
    M.segmentAtoms_congr h]

/-- An affected maximal ov-segment carries a port at an atom of the free side,
and that port sees the same broken segment. -/
theorem exists_freeSide_port_of_segmentAffected (M : RawIncidence)
    {S A : Finset M.Atom} {f : M.Port}
    (h : M.SegmentAffected S A (M.portEdge f)) :
    ∃ g : M.Port, M.portAtom g ∈ A ∧
      M.SameMaximalOvSegment (M.portEdge f) (M.portEdge g) ∧
      M.SegmentIntact S (M.portEdge g) ∧
      ¬ M.SegmentIntact A (M.portEdge g) := by
  obtain ⟨hS, hA, b, hb, hbA⟩ := h
  obtain ⟨g, hgatom, hgsame⟩ := (M.mem_segmentAtoms _ _).mp hb
  refine ⟨g, by rw [hgatom]; exact hbA, hgsame,
    (M.segmentIntact_congr S hgsame).mp hS, ?_⟩
  intro hint
  exact hA ((M.segmentIntact_congr A hgsame).mpr hint)

/-! ## Definition 8.12: the correspondence of variables under cutting -/

/-- **Definition 8.12(2)-(3), the target of both mappings.**  A port `g` that
Definition 8.12 may send a port `f` of an affected maximal ov-segment to: it
sits at an atom of the set `A` cut as free, it lies on the same maximal
ov-segment of the original molecule, and in the piece cut off as free it carries
a bond or a free end -- the paper's "(it could be a free end or a bond)". -/
def CutFreeSidePartner (M : RawIncidence) (S A : Finset M.Atom)
    (f g : M.Port) : Prop :=
  M.portAtom g ∈ A ∧
    M.SameMaximalOvSegment (M.portEdge f) (M.portEdge g) ∧
    (M.piecePortForm S A g = .bond ∨
      M.piecePortForm S A g = .nonemptyEnd .free)

/-- Any port at an atom of the free side, lying on a maximal ov-segment that
the cut breaks, is a legitimate value of Definition 8.12's mappings.  In
particular the representative the paper names -- the bottom edge at `p1` in
`M1 ∩ σ`, where `p1` is the highest atom of `A ∩ σ` -- is one of them. -/
theorem cutFreeSidePartner_of_portAtom_mem (M : RawIncidence)
    {S A : Finset M.Atom} {f g : M.Port} (hg : M.portAtom g ∈ A)
    (hsame : M.SameMaximalOvSegment (M.portEdge f) (M.portEdge g))
    (hS : M.SegmentIntact S (M.portEdge g))
    (hA : ¬ M.SegmentIntact A (M.portEdge g)) :
    M.CutFreeSidePartner S A f g := by
  classical
  refine ⟨hg, hsame, ?_⟩
  by_cases hnext : ∃ target ∈ A, target ≠ M.portAtom g ∧ M.SeesAtom g target
  · exact Or.inl (M.piecePortForm_eq_bond hS hA hnext)
  · exact Or.inr (M.piecePortForm_eq_free hS hA hnext)

/-- **Definition 8.12(2)-(3), first mapping.**  Every port of a maximal
ov-segment that the cut affects has a partner on the free side. -/
theorem exists_cutFreeSidePartner (M : RawIncidence) {S A : Finset M.Atom}
    {f : M.Port} (h : M.SegmentAffected S A (M.portEdge f)) :
    ∃ g : M.Port, M.CutFreeSidePartner S A f g := by
  obtain ⟨g, hgA, hgsame, hgS, hgA'⟩ :=
    M.exists_freeSide_port_of_segmentAffected h
  exact ⟨g, M.cutFreeSidePartner_of_portAtom_mem hgA hgsame hgS hgA'⟩

/-- **Definition 8.12, first mapping on the unaffected edges.**  A port whose
maximal ov-segment survives the cut carries the same edge form as before, so
its variable is unchanged. -/
theorem portForm_eq_of_segmentIntact (M : RawIncidence) {S T : Finset M.Atom}
    (hsub : T ⊆ S) {q : M.Port} (h : M.SegmentIntact T (M.portEdge q)) :
    M.portForm T q = M.portForm S q := by
  rw [M.portForm_of_intact h, M.portForm_of_intact (h.mono hsub)]

/-- A new fixed end created on the fixed side sits on a maximal ov-segment that
the cut affects, in the sense of Definition 8.3(2). -/
theorem segmentAffected_of_newlyFixed (M : RawIncidence)
    {S A : Finset M.Atom} {f : M.Port} (hfA : M.portAtom f ∉ A)
    (hS : M.portForm S f ≠ .nonemptyEnd .fixed)
    (hT : M.portForm (S \ A) f = .nonemptyEnd .fixed) :
    M.SegmentAffected S A (M.portEdge f) := by
  classical
  have hmem : f ∈ M.newlyFixedPortsAt S (S \ A) (M.portAtom f) :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, hS, hT⟩
  obtain ⟨hSint, -, b, hb, hbS, hbT⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt Finset.sdiff_subset hmem
  have hbA : b ∈ A := by
    by_contra hbA
    exact hbT (Finset.mem_sdiff.mpr ⟨hbS, hbA⟩)
  refine ⟨hSint, ?_, b, hb, hbA⟩
  intro hint
  exact hfA (hint (M.portAtom_mem_segmentAtoms f))

/-- **Definition 8.12(3), second mapping.**  Every new fixed end that a cut
creates on the fixed side has a partner on the free side: a port at an atom of
the set cut as free, on the same maximal ov-segment of the original molecule,
carrying a bond or a free end in the piece. -/
theorem exists_cutFreeSidePartner_of_newlyFixed (M : RawIncidence)
    {S A : Finset M.Atom} {f : M.Port} (hfA : M.portAtom f ∉ A)
    (hS : M.portForm S f ≠ .nonemptyEnd .fixed)
    (hT : M.portForm (S \ A) f = .nonemptyEnd .fixed) :
    ∃ g : M.Port, M.CutFreeSidePartner S A f g :=
  M.exists_cutFreeSidePartner (M.segmentAffected_of_newlyFixed hfA hS hT)

/-! ## Remark 8.17 for a one-atom piece -/

/-- On a maximal ov-segment broken by cutting a single atom as free, that
atom's ports carry free ends in the piece: Definition 8.3(2a) draws a bond only
when the cut set continues along the segment, which a one-atom set never
does. -/
theorem piecePortForm_singleton_eq_free (M : RawIncidence)
    {S : Finset M.Atom} {p : M.Atom} {g : M.Port} (hg : M.portAtom g = p)
    (hS : M.SegmentIntact S (M.portEdge g))
    (hA : ¬ M.SegmentIntact {p} (M.portEdge g)) :
    M.piecePortForm S {p} g = .nonemptyEnd .free := by
  classical
  refine M.piecePortForm_eq_free hS hA ?_
  rintro ⟨target, htarget, hne, -⟩
  exact hne ((Finset.mem_singleton.mp htarget).trans hg.symm)

/-- **Remark 8.17 in the port representation.**  If the atom `p` is cut as free
out of the state `S`, then every fixed end created by that cut at another atom
has a free end of the piece `{p}` on the same maximal ov-segment of the
original molecule.  This is the correspondence that Remark 8.17 uses, with
`e'` the image of `e` under the mapping of Definition 8.12(3). -/
theorem exists_free_end_of_newlyFixed_singleton (M : RawIncidence)
    {S : Finset M.Atom} {p : M.Atom} {f : M.Port} (hfp : M.portAtom f ≠ p)
    (hS : M.portForm S f ≠ .nonemptyEnd .fixed)
    (hT : M.portForm (S.erase p) f = .nonemptyEnd .fixed) :
    ∃ g : M.Port, M.portAtom g = p ∧
      M.SameMaximalOvSegment (M.portEdge f) (M.portEdge g) ∧
      M.piecePortForm S {p} g = .nonemptyEnd .free := by
  classical
  have hSp : S \ {p} = S.erase p := by rw [Finset.erase_eq]
  have hT' : M.portForm (S \ {p}) f = .nonemptyEnd .fixed := by
    rw [hSp]; exact hT
  have haff : M.SegmentAffected S {p} (M.portEdge f) :=
    M.segmentAffected_of_newlyFixed (by simpa using hfp) hS hT'
  obtain ⟨g, hgA, hgsame, hgS, hgA'⟩ :=
    M.exists_freeSide_port_of_segmentAffected haff
  have hgp : M.portAtom g = p := Finset.mem_singleton.mp hgA
  exact ⟨g, hgp, hgsame, M.piecePortForm_singleton_eq_free hgp hgS hgA'⟩

/-- **Remark 8.17, the statement used by the proof of Proposition 12.2(4).**
Suppose an atom `p` is cut as free, as the first step of a cutting sequence
that afterwards cuts the pieces of `cs`, and let `N` be one of those later
pieces.  Then for every fixed end `e` of `N` created when `p` was cut there is
a free end `e'` in the piece `{p}` lying on the same maximal ov-segment of the
original molecule, and the final components `Y = {p}` and `X = N` containing
`e'` and `e` satisfy `Y ≺cut X`.

Elementarity of `N` plays no role in this correspondence, so it is not
assumed. -/
theorem exists_free_end_and_cutPrecedes (M : RawIncidence)
    {S : Finset M.Atom} {p : M.Atom} (cs : List (Finset M.Atom))
    {N : Finset M.Atom} (hN : N ∈ cs) (hpN : p ∉ N) {f : M.Port}
    (hfN : M.portAtom f ∈ N)
    (hS : M.portForm S f ≠ .nonemptyEnd .fixed)
    (hT : M.portForm (S.erase p) f = .nonemptyEnd .fixed) :
    (∃ g : M.Port, M.portAtom g = p ∧
        M.SameMaximalOvSegment (M.portEdge f) (M.portEdge g) ∧
        M.piecePortForm S {p} g = .nonemptyEnd .free) ∧
      M.CutPrecedes (M.cutSpine {p} cs) {p} N := by
  refine ⟨M.exists_free_end_of_newlyFixed_singleton ?_ hS hT,
    M.cutPrecedes_cutSpine_head {p} cs hN⟩
  intro hEq
  exact hpN (hEq ▸ hfN)

end RawIncidence

end Boltzmann.Molecule
