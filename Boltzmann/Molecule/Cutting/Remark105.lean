module

public import Boltzmann.Molecule.Cutting.PLAscentBase
public import Boltzmann.Molecule.Cutting.Prop1215Counting
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.LineTraversalAtomOrder
public import Boltzmann.Molecule.Clusters

/-!
# Remark 10.5: line convexity, and the two consequences printed from it

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), Remark 10.5, printed page
98, verbatim:

> "Remark 10.5.  Let `A` be a layer interval `M_[l1:l2]` (Definition 10.3), or
> any union of connected components of a layer interval, or the same for thin
> layers (defined in Definition 12.8 below).  It is easy to see that: for any
> atoms `n`, `n'` in `A` that belong to the same particle line, and any atom
> `m` in the same particle line between `n` and `n'`, we must have `m` in `A`.
> This implies that (i) any particle line `p` can intersect at most one
> component of `A`, and (ii) if two particle lines `p1`, `p2` are both
> connected to a particle line `p` via `A` (Definition 3.19), then `p1` and
> `p2` are also connected via `A`."

This module follows that printed structure.  The first printed sentence is
`r105LineConvex` below.  Consequence (i) is `r105Remark105i` and its two
repository spellings `c1215Remark105` / `b1213Remark105`; consequence (ii) is
`r105Remark105ii`.  The printed examples of `A` are treated in the crux
sections below, which are the only place where anything specific to layers is
used, and where the two halves of the crux part company: see the next section
but one.

## How "between" is formalized

The print does not define "between" formally.  This module reads it through
the repository's own bottom-to-top edge order `RawIncidence.EdgePrecedes`
(`Boltzmann/Molecule/EdgeOrder.lean`), whose numerical avatar is
`LinePathWellFormed.edgePosition`:

* `R105BottomEdge n e` says `e` is a bottom-side edge of the atom `n` that is
  serial at `n`, i.e. `n` sits immediately above `e` on the particle line that
  owns `e`.  An atom lies on two particle lines and therefore has two such
  edges, one per line; `R105Between` pins the line down by naming the owner of
  the lowest of the three edges.
* `R105Between line n m n'` says: `n`, `m`, `n'` have bottom edges on `line`
  with `EdgePrecedes` holding from `n`'s to `m`'s and from `m`'s to `n'`'s.
  Since `EdgePrecedes` is a strict order which is total on each line fiber
  (`LinePathWellFormed.edgePrecedes_total_of_same_line`) and is recovered by
  `edgePosition` (`edgePosition_lt_iff_edgePrecedes_of_same_line`), this says
  exactly that `m` sits strictly above `n` and strictly below `n'` along
  `line`.
* `r105LineConvex A` quantifies over ordered triples only.  Nothing is lost:
  the unordered printed statement is obtained by instantiating the
  universally quantified `n`, `n'` in the other order.

## What this module proves, and what it does not

The crux of Remark 10.5 -- that the printed examples of `A` are line convex --
splits into two halves here, and only one of them is proved.

**The layer-interval half is proved unconditionally.**  For the layer
intervals of Definition 10.3 (`r105LineConvex_atomsIcc`, `_atomsIoo`,
`_atomsIio`, `_atomsIoi`) and for one physical layer (`_atomsAt`), line
convexity follows from `M.LinePathWellFormed` and Definition 3.1(5c)
(`LayerData.ParentLayersMonotone`), and from nothing else.  This is the
module's main result.

**The thin-layer half is NOT discharged.**  Every theorem here about the thin
layers of Definition 12.8 carries the extra hypothesis
`hsurv : M.r105LineConvex Rf.survivors`, and that hypothesis is EQUIVALENT,
given the same `hpath`, `hwf`, `hmono` those theorems already assume, to the
family of conclusions it is used to prove:

> `M.r105LineConvex Rf.survivors`
> `  <-> forall zeta xi, M.r105LineConvex (Rf.atomsThinIcc zeta xi)`

(`r105LineConvex_survivors_iff_atomsThinIcc`), and the right-to-left half
(`r105LineConvex_survivors_of_forall_atomsThinIcc`) uses no certificate at
all: instantiate the interval at the two endpoints' own thin layers.  By this
project's own criterion a hypothesis equivalent to the conclusions given the
other hypotheses is a smuggled conclusion, so the thin-layer statements are
NOT presented as discharges.  The EQUIVALENCE is the result of that section,
and the individual thin-layer statements are kept only as corollaries of it,
each saying so in its own docstring.  The same equivalence holds for the
`Iic`, `Iio` and four `layerSelection*` families; it is not claimed for
`atomsAtThin`, `atomsThinIoo`, `atomsThinIoi` or
`layerSelectionAtomsThinIoc`.  The section head of "The crux for thin layers"
below says exactly which family recovers the certificate and why.

## The seven `remark105...` fields of `b1213Hypotheses`

`Prop1213Bounds.lean` is NOT edited by this module.  Its structure
`b1213Hypotheses` assumes Remark 10.5(i) in seven fields.  Exactly ONE of them
is genuinely DISCHARGEABLE here.  The field itself is not removed from
`b1213Hypotheses` by this module, and every consumer still supplies it.

* `remark105AtomsAt`, for the original layer `M_l1`, is PROVED outright from
  `M.LinePathWellFormed` and `data.ParentLayersMonotone`, by
  `r105Remark105i_atomsAt`.  Nothing further is assumed.
* `remark105Survivors`, `remark105AboveU`, `remark105AboveD`,
  `remark105Closed`, `remark105HalfOpen` and `remark105Middle` STAY ASSUMED.
  This module does not reduce them.  What it offers for them is the
  implication from `hsurv`, and by the equivalence above that certificate is
  the family of conclusions itself in a different spelling.

`hsurv` is strictly STRONGER than the field it would replace, not weaker.
Fewer hypotheses is not a weaker hypothesis: there is a three-atom molecule,
with every certificate used here, on which `M.b1213Remark105 Rf.survivors`
holds while `M.r105LineConvex Rf.survivors` fails.  That molecule and both
facts are recorded in `docs/CLAUDE_SECTION12_STATUS.md`, finding 49, which
names the compiled witnesses.  The honest gain from the
certificate is therefore not a reduction in assumed strength; it is
identifiability -- `hsurv` is the printed first sentence of Remark 10.5
itself, one named statement about one set, rather than six separate
assumed fields whose printed source has to be reconstructed.

## Why the thin-layer half cannot be proved in this encoding

Definition 8.1(1), printed page 67, verbatim:

> "Delete an O-atom.  Let `o` be an O-atom with 4 edges `ei` (1 <= i <= 4)
> connected to other atoms `ni`, where `e1` and `e3` are serial and same for
> `e2` and `e4`.  By deleting the O-atom `o`, we remove `o` and the 4 edges
> `ej` from `M`, and add two bonds `e1'` between `n1` and `n3`, and `e2'`
> between `n2` and `n4`, with the same top/bottom assignment as `(e1, e3)`
> and `(e2, e4)`."

Definition 12.8, printed page 137, refines layers by deleting O-atoms "as in
Definition 8.1".  So in the print the deleted atom is gone from `M~` and its
two serial neighbours have been REJOINED by a replacement bond: a printed
"atom between `n` and `n'` on a particle line of `M~`" is automatically a
surviving atom, and two survivors separated by a deleted atom are adjacent.
Here a `LayerData.Refinement` keeps the ambient molecule `M` and only marks
`Rf.deleted`; no replacement bond is ever added.  A particle line of `M` still
runs through its deleted atoms, and two survivors separated by a deleted atom
are NOT `BondAdjacent` in this model although the print joins them.  The
printed convexity sentence, read literally in `M`, is therefore false for
`Rf.survivors` whenever a deletion separates, and `hsurv` is exactly the
assumption that no deletion does.

That omission is worth naming because it recurs: the same missing replacement
bonds cost Proposition 12.9(8) its printed constant in `Prop129Transfer.lean`,
where the add-back step is carried with the constant `6`
(`tr129addBackBound_six`) against the print's `2`.

## What the certificate costs

`hsurv : M.r105LineConvex Rf.survivors` says exactly: no deleted atom lies
strictly between two surviving atoms on a particle line; equivalently, on
every particle line the survivors form an order-convex block.  That is a real
restriction on the refinements Definition 12.8(1) allows, and it is neither
vacuous nor automatic.

* It holds for `Rf.deleted = empty`; whenever the deletions leave a single
  surviving atom; and for every deletion of a whole upper layer interval
  `M_>k`, that is, deletions taken only from the TOP of each particle line --
  so arbitrarily large nonempty deletions satisfy it.
* It FAILS for a refinement that deletes one interior O-atom of a particle
  line while both of its line neighbours survive.  Deleting a single atom is
  therefore not in itself safe.  A three-atom molecule carrying both cases is
  compiled -- see `docs/CLAUDE_SECTION12_STATUS.md`, finding 49 -- and of
  its four deletion sets admitted by `Refinement.WellFormed`,
  three satisfy `hsurv` and exactly one -- the interior deletion --
  falsifies it, and that same refinement still satisfies
  `M.b1213Remark105 Rf.survivors`.

So the certificate is satisfiable with nonempty deletions, and it excludes
refinements that this development's `Refinement.WellFormed` admits.

WHICH IS NOT THE SAME AS EXCLUDING REFINEMENTS THE PAPER ADMITS.  Printed
Definition 12.8(1), page 137, deletes O-atoms "as long as each deletion
disconnects two cyclic clusters `Q_j` (i.e. these two clusters belong to
different components after deletion)".  `Refinement.WellFormed` of
`RefinedLayers.lean` carries no such field -- `deleted_isOverlap` says only
that deleted atoms are O-atoms -- so it is BROADER than the printed
definition, and the interior deletion above is one the print would forbid:
there the two neighbours stay joined by a bond of a second particle line, so
that deletion disconnects nothing.  Whether `hsurv` holds for every
refinement the PRINT permits is open, and adding the printed disconnection
criterion to `Refinement.WellFormed` is the repair this suggests.

## Certificate needed for the bond steps

Consecutive atoms along a particle line are joined by an edge, and `ParentVia`
demands `M.edgeForm edge = .bond`.  Not every edge of a particle line is a
bond in this model: by `LineEndWellFormed` each line also owns a bottom end and
a top end, whose `edgeForm` is `nonemptyEnd` or `emptyEnd`, and those two are
not bonds.  The step is nevertheless legitimate without a new hypothesis,
because it is never taken on an end edge: the certificate
`M.LinePathWellFormed` presents each nonempty line as a `LineTraversal` whose
every recursive step carries an explicit `ParentVia bond parent child`
witness, so bond-ness of the interior edges is part of the path certificate
already.  This is why every theorem below that produces a bond path takes
`M.LinePathWellFormed`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The printed betweenness relation along a particle line -/

/-- `e` is the bottom-side edge of a serial pair at the atom `n`.

On the particle line owning `e`, this says `n` is the atom sitting immediately
above `e`.  An atom lies on two particle lines, so it has exactly two such
edges; `M.serialAt_edges_eq_of_same_atom_line` says the edge is unique once
the line is fixed. -/
def R105BottomEdge (M : RawIncidence) (n : M.Atom) (e : M.Edge) : Prop :=
  ∃ upper : M.Edge, M.SerialAt n e upper

/-- **The printed betweenness of Remark 10.5, printed page 98**: "any atom `m`
in the same particle line between `n` and `n'`".

Read through the repository's bottom-to-top edge order: the bottom edges of
`n`, `m`, `n'` on `line` are strictly increasing for `M.EdgePrecedes`.  The
owner of the lowest edge is named; the other two are on `line` as well, by
`M.lineOfEdge_eq_of_edgePrecedes`. -/
def R105Between (M : RawIncidence) (line : M.Line) (n m n' : M.Atom) : Prop :=
  ∃ edgeN edgeM edgeN' : M.Edge,
    M.lineOfEdge edgeN = line ∧
      M.R105BottomEdge n edgeN ∧ M.R105BottomEdge m edgeM ∧
        M.R105BottomEdge n' edgeN' ∧
          M.EdgePrecedes edgeN edgeM ∧ M.EdgePrecedes edgeM edgeN'

/-- **Remark 10.5, printed page 98, first sentence**, verbatim:

> "for any atoms `n`, `n'` in `A` that belong to the same particle line, and
> any atom `m` in the same particle line between `n` and `n'`, we must have
> `m` in `A`."

"Belong to the same particle line" is carried by `R105Between`, which names
the line and puts all three atoms on it.  Only ordered triples are quantified
over; the unordered printed statement follows by instantiating `n` and `n'`
the other way round. -/
def r105LineConvex (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ (line : M.Line) (n m n' : M.Atom), n ∈ A → n' ∈ A →
    M.R105Between line n m n' → m ∈ A

/-- An atom with a bottom edge on a line lies on that line. -/
theorem atomOnLine_of_r105BottomEdge {n : M.Atom} {e : M.Edge} {line : M.Line}
    (h : M.R105BottomEdge n e) (hline : M.lineOfEdge e = line) :
    M.AtomOnLine n line := by
  rcases h with ⟨upper, hserial⟩
  rcases (M.edgeAtAtomOnSide_iff n .bottom e).mp hserial.1 with
    ⟨port, hatom, _, hedge⟩
  exact ⟨port, hatom, by rw [hedge]; exact hline⟩

/-- **The printed betweenness is not vacuous.**  Three atoms that are serially
consecutive along one particle line -- exactly the shape produced by two
`LineTraversal.step` constructors followed by a `finish` -- realize
`R105Between`.  Without this, `r105LineConvex` would be an empty hypothesis and
everything below would be worthless. -/
theorem r105Between_of_serial_chain {first second third fourth : M.Edge}
    {a b c : M.Atom} (ha : M.SerialAt a first second)
    (hb : M.SerialAt b second third) (hc : M.SerialAt c third fourth) :
    M.R105Between (M.lineOfEdge first) a b c :=
  ⟨first, second, third, rfl, ⟨second, ha⟩, ⟨third, hb⟩, ⟨fourth, hc⟩,
    Relation.TransGen.single ⟨a, ha⟩, Relation.TransGen.single ⟨b, hb⟩⟩

/-- The bottom edge of an atom on a fixed particle line is unique. -/
theorem r105BottomEdge_unique (hpath : M.LinePathWellFormed) {n : M.Atom}
    {first second : M.Edge} {line : M.Line}
    (hfirst : M.R105BottomEdge n first) (hsecond : M.R105BottomEdge n second)
    (hfirstLine : M.lineOfEdge first = line)
    (hsecondLine : M.lineOfEdge second = line) :
    first = second := by
  rcases hfirst with ⟨upperFirst, hserialFirst⟩
  rcases hsecond with ⟨upperSecond, hserialSecond⟩
  exact (M.serialAt_edges_eq_of_same_atom_line hpath hfirstLine hsecondLine
    hserialFirst hserialSecond).1

/-! ## Traversal lemmas: the printed chain of atoms along one particle line

A `LineTraversal` is the repository's presentation of a nonempty particle line
(`LinePathWellFormed.exists_traversal_of_bottom_not_emptyEnd`).  Its `step`
constructor carries an explicit `ParentVia` witness, so the atoms it lists are
consecutive along the line and each consecutive pair is joined by a genuine
parent bond. -/

namespace LineTraversal

variable {M : RawIncidence}

/-- The incoming edge of a traversal is a bottom edge of its starting atom. -/
theorem r105BottomEdge_incoming {inc topE : M.Edge} {st : M.Atom}
    (walk : M.LineTraversal inc st topE) : M.R105BottomEdge st inc := by
  cases walk with
  | finish serial => exact ⟨_, serial⟩
  | step serial _ _ => exact ⟨_, serial⟩

/-- **Every atom of a traversal sits at or above its starting atom.**  Stated
through bottom edges: the bottom edge of any listed atom is the traversal's
incoming edge (exactly when the atom is the starting atom) or strictly later
in the bottom-to-top order. -/
theorem r105_start_or_edgePrecedes (hpath : M.LinePathWellFormed)
    {line : M.Line} :
    ∀ {inc topE : M.Edge} {st : M.Atom} (walk : M.LineTraversal inc st topE),
      M.lineOfEdge inc = line → ∀ {y : M.Atom}, y ∈ walk.atoms →
        ∀ {edgeY : M.Edge}, M.R105BottomEdge y edgeY →
          M.lineOfEdge edgeY = line →
            (y = st ∧ edgeY = inc) ∨ M.EdgePrecedes inc edgeY := by
  intro inc topE st walk
  induction walk with
  | @finish inc topE st serial =>
      intro hinc y hy edgeY hedgeY hedgeYLine
      simp only [atoms, List.mem_singleton] at hy
      subst hy
      exact Or.inl ⟨rfl, M.r105BottomEdge_unique hpath hedgeY ⟨topE, serial⟩
        hedgeYLine hinc⟩
  | @step inc bond topE child parent serial parentVia rest ih =>
      intro hinc y hy edgeY hedgeY hedgeYLine
      have hbond : M.lineOfEdge bond = line := serial.2.2 ▸ hinc
      have hstep : M.EdgePrecedes inc bond :=
        Relation.TransGen.single ⟨child, serial⟩
      simp only [atoms, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Or.inl ⟨rfl, M.r105BottomEdge_unique hpath hedgeY ⟨bond, serial⟩
          hedgeYLine hinc⟩
      · rcases ih hbond hy hedgeY hedgeYLine with ⟨_, hEq⟩ | hlater
        · exact Or.inr (hEq ▸ hstep)
        · exact Or.inr (hstep.trans hlater)

/-- **Two listed atoms can be reached from one of them.**  Given two atoms of a
traversal, one of them starts a sub-traversal that still lists the other.  The
sub-traversal's incoming edge still belongs to the same particle line. -/
theorem r105Split {line : M.Line} :
    ∀ {inc topE : M.Edge} {st : M.Atom} (walk : M.LineTraversal inc st topE),
      M.lineOfEdge inc = line → ∀ {a b : M.Atom}, a ∈ walk.atoms →
        b ∈ walk.atoms →
          (∃ (incA : M.Edge) (sub : M.LineTraversal incA a topE),
              M.lineOfEdge incA = line ∧ b ∈ sub.atoms) ∨
            (∃ (incB : M.Edge) (sub : M.LineTraversal incB b topE),
              M.lineOfEdge incB = line ∧ a ∈ sub.atoms) := by
  intro inc topE st walk
  induction walk with
  | @finish inc topE st serial =>
      intro hinc a b ha hb
      simp only [atoms, List.mem_singleton] at ha
      subst ha
      exact Or.inl ⟨inc, LineTraversal.finish serial, hinc, hb⟩
  | @step inc bond topE child parent serial parentVia rest ih =>
      intro hinc a b ha hb
      have hbond : M.lineOfEdge bond = line := serial.2.2 ▸ hinc
      simp only [atoms, List.mem_cons] at ha hb
      rcases ha with rfl | ha
      · exact Or.inl ⟨inc, LineTraversal.step serial parentVia rest, hinc,
          by simpa only [atoms, List.mem_cons] using hb⟩
      · rcases hb with rfl | hb
        · exact Or.inr ⟨inc, LineTraversal.step serial parentVia rest, hinc,
            by simpa only [atoms, List.mem_cons] using Or.inr ha⟩
        · exact ih hbond ha hb

/-- **The printed chain of atoms between two atoms of one particle line.**
Cutting a traversal off at a listed atom `b` leaves a traversal with the same
start, still listing `b`, every atom of which is the start, or `b`, or lies
strictly between the two in the bottom-to-top order. -/
theorem r105Truncate :
    ∀ {inc topE : M.Edge} {st : M.Atom} (walk : M.LineTraversal inc st topE)
      {b : M.Atom}, b ∈ walk.atoms →
        ∃ (topB : M.Edge) (sub : M.LineTraversal inc st topB) (edgeB : M.Edge),
          b ∈ sub.atoms ∧ M.R105BottomEdge b edgeB ∧
            ((b = st ∧ edgeB = inc) ∨ M.EdgePrecedes inc edgeB) ∧
              ∀ x ∈ sub.atoms, x = st ∨ x = b ∨
                ∃ edgeX : M.Edge, M.R105BottomEdge x edgeX ∧
                  M.EdgePrecedes inc edgeX ∧ M.EdgePrecedes edgeX edgeB := by
  intro inc topE st walk
  induction walk with
  | @finish inc topE st serial =>
      intro b hb
      simp only [atoms, List.mem_singleton] at hb
      subst hb
      refine ⟨topE, LineTraversal.finish serial, inc, by simp [atoms],
        ⟨topE, serial⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro x hx
      simp only [atoms, List.mem_singleton] at hx
      exact Or.inl hx
  | @step inc bond topE child parent serial parentVia rest ih =>
      intro b hb
      have hstep : M.EdgePrecedes inc bond :=
        Relation.TransGen.single ⟨child, serial⟩
      simp only [atoms, List.mem_cons] at hb
      rcases hb with rfl | hb
      · refine ⟨bond, LineTraversal.finish serial, inc, by simp [atoms],
          ⟨bond, serial⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
        intro x hx
        simp only [atoms, List.mem_singleton] at hx
        exact Or.inl hx
      · rcases ih hb with ⟨topB, restSub, edgeB, hbSub, hbEdge, hbCase, hall⟩
        refine ⟨topB, LineTraversal.step serial parentVia restSub, edgeB,
          by simpa only [atoms, List.mem_cons] using Or.inr hbSub, hbEdge,
          ?_, ?_⟩
        · rcases hbCase with ⟨_, hEq⟩ | hlater
          · exact Or.inr (hEq ▸ hstep)
          · exact Or.inr (hstep.trans hlater)
        · intro x hx
          simp only [atoms, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · rcases hall x hx with rfl | hxb | ⟨edgeX, hxEdge, hlow, hhigh⟩
            · rcases hbCase with ⟨hbEq, _⟩ | hlater
              · exact Or.inr (Or.inl hbEq.symm)
              · exact Or.inr (Or.inr ⟨bond, restSub.r105BottomEdge_incoming,
                  hstep, hlater⟩)
            · exact Or.inr (Or.inl hxb)
            · exact Or.inr (Or.inr ⟨edgeX, hxEdge, hstep.trans hlow, hhigh⟩)

/-- **Consecutive atoms of a traversal are joined by genuine parent bonds.**
Every listed atom is reached from the starting atom by a chain of `M.Parent`
steps all of whose endpoints satisfy any property that holds on the whole
traversal.  This is where the printed "chain of bonds along the particle line"
is produced; the bond-ness of each edge is supplied by the `ParentVia` witness
that the `step` constructor carries. -/
theorem r105ParentChain {P : M.Atom → Prop} :
    ∀ {inc topE : M.Edge} {st : M.Atom} (walk : M.LineTraversal inc st topE),
      (∀ x ∈ walk.atoms, P x) → ∀ {b : M.Atom}, b ∈ walk.atoms →
        Relation.ReflTransGen
          (fun parent child => M.Parent parent child ∧ P parent ∧ P child)
          b st := by
  intro inc topE st walk
  induction walk with
  | @finish inc topE st serial =>
      intro _ b hb
      simp only [atoms, List.mem_singleton] at hb
      subst hb
      exact Relation.ReflTransGen.refl
  | @step inc bond topE child parent serial parentVia rest ih =>
      intro hall b hb
      have hrest : ∀ x ∈ rest.atoms, P x := fun x hx =>
        hall x (by simpa only [atoms, List.mem_cons] using Or.inr hx)
      simp only [atoms, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact Relation.ReflTransGen.refl
      · refine (ih hrest hb).tail ⟨⟨bond, parentVia⟩,
          hrest parent rest.current_mem_atoms, ?_⟩
        exact hall child (LineTraversal.step serial parentVia rest).current_mem_atoms

end LineTraversal

/-! ## The particle line as a whole -/

/-- **A particle line carrying an atom is presented by a traversal that reaches
every atom on it.**  Packaging of
`LinePathWellFormed.exists_traversal_of_bottom_not_emptyEnd` with
`atomsOnLine_subset_traversal_atoms`. -/
theorem r105_exists_lineTraversal (hpath : M.LinePathWellFormed)
    {line : M.Line} {a : M.Atom} (ha : M.AtomOnLine a line) :
    ∃ (inc topE : M.Edge) (st : M.Atom) (walk : M.LineTraversal inc st topE),
      M.lineOfEdge inc = line ∧
        ∀ x : M.Atom, M.AtomOnLine x line → x ∈ walk.atoms := by
  classical
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · refine absurd ((M.mem_atomsOnLine line a).mpr ha) ?_
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty]
    exact Finset.notMem_empty a
  · obtain ⟨_, st, walk, _, _, hfinset⟩ :=
      hpath.exists_traversal_of_bottom_not_emptyEnd line hempty
    refine ⟨_, _, st, walk, hpath.lineEnds.lineOfEdge_bottomEndOf line, ?_⟩
    intro x hx
    exact List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hfinset
        ((M.mem_atomsOnLine line x).mpr hx))

/-- **Every atom on a particle line has a bottom edge on that line.**  The
serial pair at the atom is produced by the path certificate. -/
theorem r105_exists_bottomEdge (hpath : M.LinePathWellFormed) {a : M.Atom}
    {line : M.Line} (ha : M.AtomOnLine a line) :
    ∃ e : M.Edge, M.R105BottomEdge a e ∧ M.lineOfEdge e = line := by
  rcases ha with ⟨port, hportAtom, hportLine⟩
  have hincidence : M.EdgeAtAtomOnSide a (M.portSide port) (M.portEdge port) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hportAtom, rfl, rfl⟩
  rcases hpath.exists_serialAt_of_incidence hincidence with
    ⟨lower, upper, hserial, hchoice⟩
  refine ⟨lower, ⟨upper, hserial⟩, ?_⟩
  rcases hchoice with hEq | hEq
  · rw [← hEq]; exact hportLine
  · rw [hserial.2.2, ← hEq]; exact hportLine

/-- **Two atoms of one particle line are comparable.**  Either they coincide
together with their bottom edges, or one bottom edge strictly precedes the
other in the bottom-to-top order.  No edge-arity hypothesis is used: the
comparison is read off the certified traversal of the line. -/
theorem r105_comparison (hpath : M.LinePathWellFormed) {line : M.Line}
    {a b : M.Atom} {edgeA edgeB : M.Edge}
    (hA : M.R105BottomEdge a edgeA) (hB : M.R105BottomEdge b edgeB)
    (hAline : M.lineOfEdge edgeA = line) (hBline : M.lineOfEdge edgeB = line) :
    (a = b ∧ edgeA = edgeB) ∨
      M.EdgePrecedes edgeA edgeB ∨ M.EdgePrecedes edgeB edgeA := by
  obtain ⟨inc, topE, st, walk, hinc, hcover⟩ :=
    r105_exists_lineTraversal hpath (M.atomOnLine_of_r105BottomEdge hA hAline)
  have ha : a ∈ walk.atoms :=
    hcover a (M.atomOnLine_of_r105BottomEdge hA hAline)
  have hb : b ∈ walk.atoms :=
    hcover b (M.atomOnLine_of_r105BottomEdge hB hBline)
  rcases LineTraversal.r105Split walk hinc ha hb with
    ⟨incA, sub, hincA, hbSub⟩ | ⟨incB, sub, hincB, haSub⟩
  · have hincAeq : incA = edgeA :=
      M.r105BottomEdge_unique hpath sub.r105BottomEdge_incoming hA hincA hAline
    rcases LineTraversal.r105_start_or_edgePrecedes hpath sub hincA hbSub hB
      hBline with ⟨hba, hEq⟩ | hlater
    · exact Or.inl ⟨hba.symm, (hEq.trans hincAeq).symm⟩
    · exact Or.inr (Or.inl (hincAeq ▸ hlater))
  · have hincBeq : incB = edgeB :=
      M.r105BottomEdge_unique hpath sub.r105BottomEdge_incoming hB hincB hBline
    rcases LineTraversal.r105_start_or_edgePrecedes hpath sub hincB haSub hA
      hAline with ⟨hab, hEq⟩ | hlater
    · exact Or.inl ⟨hab, hEq.trans hincBeq⟩
    · exact Or.inr (Or.inr (hincBeq ▸ hlater))

/-! ## The printed deduction: convexity gives a bond path along the line -/

/-- `m` is weakly between `n` and `n'`: one of the two endpoints, or strictly
between them.  This is the property that the atoms of the printed chain
enjoy. -/
def R105WeaklyBetween (M : RawIncidence) (line : M.Line) (n m n' : M.Atom) :
    Prop :=
  m = n ∨ m = n' ∨ M.R105Between line n m n'

/-- **The printed chain of bonds between two atoms of one particle line.**

Printed page 98: "any atom `m` in the same particle line between `n` and
`n'`".  Given two atoms of one particle line whose bottom edges are ordered,
the higher one is reached from the lower one by a chain of genuine `M.Parent`
bonds, every atom of which is weakly between the two.  This is the content of
the printed "it is easy to see"; the bond-ness of each step comes from the
`ParentVia` witnesses carried by the certified traversal of the line. -/
theorem r105ParentChain_of_edgePrecedes (hpath : M.LinePathWellFormed)
    {line : M.Line} {low high : M.Atom} {edgeLow edgeHigh : M.Edge}
    (hlow : M.R105BottomEdge low edgeLow)
    (hhigh : M.R105BottomEdge high edgeHigh)
    (hlowLine : M.lineOfEdge edgeLow = line)
    (hlt : M.EdgePrecedes edgeLow edgeHigh) :
    Relation.ReflTransGen
      (fun parent child => M.Parent parent child ∧
        M.R105WeaklyBetween line low parent high ∧
          M.R105WeaklyBetween line low child high)
      high low := by
  have hhighLine : M.lineOfEdge edgeHigh = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hlt).symm.trans hlowLine
  have hLowOn : M.AtomOnLine low line :=
    M.atomOnLine_of_r105BottomEdge hlow hlowLine
  have hHighOn : M.AtomOnLine high line :=
    M.atomOnLine_of_r105BottomEdge hhigh hhighLine
  obtain ⟨inc, topE, st, walk, hinc, hcover⟩ :=
    r105_exists_lineTraversal hpath hLowOn
  rcases LineTraversal.r105Split walk hinc (hcover low hLowOn)
    (hcover high hHighOn) with
    ⟨incA, sub, hincA, hhighSub⟩ | ⟨incB, sub, hincB, hlowSub⟩
  · have hincAeq : incA = edgeLow :=
      M.r105BottomEdge_unique hpath sub.r105BottomEdge_incoming hlow hincA
        hlowLine
    obtain ⟨topB, sub2, edgeB, hhigh2, hBE, hcase, hall⟩ :=
      LineTraversal.r105Truncate sub hhighSub
    have hBline : M.lineOfEdge edgeB = line := by
      rcases hcase with ⟨_, hEq⟩ | hlater
      · rw [hEq]; exact hincA
      · exact (M.lineOfEdge_eq_of_edgePrecedes hlater).symm.trans hincA
    have hBeq : edgeB = edgeHigh :=
      M.r105BottomEdge_unique hpath hBE hhigh hBline hhighLine
    refine LineTraversal.r105ParentChain sub2 ?_ hhigh2
    intro x hx
    rcases hall x hx with rfl | rfl | ⟨edgeX, hxEdge, hxLow, hxHigh⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨edgeLow, edgeX, edgeHigh, hlowLine, hlow, hxEdge,
        hhigh, hincAeq ▸ hxLow, hBeq ▸ hxHigh⟩)
  · have hincBeq : incB = edgeHigh :=
      M.r105BottomEdge_unique hpath sub.r105BottomEdge_incoming hhigh hincB
        hhighLine
    rcases LineTraversal.r105_start_or_edgePrecedes hpath sub hincB hlowSub
      hlow hlowLine with ⟨_, hEq⟩ | hlater
    · exact absurd (by rw [hEq, hincBeq] at hlt; exact hlt)
        (hpath.edgePrecedes_irrefl edgeHigh)
    · exact absurd hlt (hpath.edgePrecedes_asymm (hincBeq ▸ hlater))

/-- A chain of parent bonds all of whose atoms lie in `A` is a path in the
bond graph induced by `A`. -/
theorem r105SameBondComponentWithin_of_chain {A : Finset M.Atom}
    {Q : M.Atom → Prop} (hQ : ∀ x : M.Atom, Q x → x ∈ A) {high low : M.Atom}
    (h : Relation.ReflTransGen
      (fun parent child => M.Parent parent child ∧ Q parent ∧ Q child)
      high low) :
    ∀ (hhigh : high ∈ A) (hlow : low ∈ A),
      M.SameBondComponentWithin A ⟨high, hhigh⟩ ⟨low, hlow⟩ := by
  induction h with
  | refl => intro _ _; exact Relation.EqvGen.refl _
  | @tail b c _ hstep ih =>
      intro hhigh hc
      have hb : b ∈ A := hQ b hstep.2.1
      exact Relation.EqvGen.trans _ _ _ (ih hhigh hb)
        (Relation.EqvGen.rel (⟨b, hb⟩ : M.AtomIn A) ⟨c, hc⟩ (Or.inl hstep.1))

/-! ## Remark 10.5(i) and (ii) -/

/-- **Remark 10.5(i)**, printed page 98, verbatim:

> "This implies that (i) any particle line `p` can intersect at most one
> component of `A`."

Stated here as the equivalent positive form used in
`Prop1215Counting.lean`: any two atoms of `A` on one particle line lie in one
connected component of the bond graph induced by `A`.  The proof is the
printed one: the two atoms are joined along the line by the chain of atoms
between them, every atom of the chain is in `A` by `r105LineConvex`, and
consecutive atoms of the chain are joined by genuine bonds.

Certificates used: `M.LinePathWellFormed` (which supplies both the traversal
of each particle line and the `edgeForm = .bond` witness at every step of it)
and the printed convexity hypothesis.  No layer data is used. -/
theorem r105Remark105i (hpath : M.LinePathWellFormed) {A : Finset M.Atom}
    (hconv : M.r105LineConvex A) : M.c1215Remark105 A := by
  intro line a b ha hb
  obtain ⟨edgeA, hAedge, hAline⟩ := r105_exists_bottomEdge hpath ha
  obtain ⟨edgeB, hBedge, hBline⟩ := r105_exists_bottomEdge hpath hb
  rcases r105_comparison hpath hAedge hBedge hAline hBline with
    ⟨hab, _⟩ | hlt | hgt
  · have hEq : a = b := Subtype.ext hab
    rw [hEq]
    exact Relation.EqvGen.refl _
  · have hQ : ∀ x : M.Atom, M.R105WeaklyBetween line a.1 x b.1 → x ∈ A := by
      rintro x (rfl | rfl | hbetween)
      · exact a.2
      · exact b.2
      · exact hconv line a.1 x b.1 a.2 b.2 hbetween
    exact Relation.EqvGen.symm _ _
      (r105SameBondComponentWithin_of_chain hQ
        (r105ParentChain_of_edgePrecedes hpath hAedge hBedge hAline hlt)
        b.2 a.2)
  · have hQ : ∀ x : M.Atom, M.R105WeaklyBetween line b.1 x a.1 → x ∈ A := by
      rintro x (rfl | rfl | hbetween)
      · exact b.2
      · exact a.2
      · exact hconv line b.1 x a.1 b.2 a.2 hbetween
    exact r105SameBondComponentWithin_of_chain hQ
      (r105ParentChain_of_edgePrecedes hpath hBedge hAedge hBline hgt) a.2 b.2

/-- The two repository spellings of Remark 10.5(i) are NOT literally the same
statement: `PLAscentBase.b1213Remark105` says that a particle line meets at
most one member of the component quotient `M.BondComponent A`, while
`Prop1215Counting.c1215Remark105` says that two atoms of `A` on one line are
joined inside `A`.  They are however equivalent, and this is the bridge. -/
theorem r105b1213_iff_c1215 (A : Finset M.Atom) :
    M.b1213Remark105 A ↔ M.c1215Remark105 A := by
  constructor
  · intro h line a b ha hb
    have hmemA : a.1 ∈ M.componentOfClass A (M.atomBondComponent A a) :=
      (M.mem_componentOfClass A _ a.1).mpr ⟨a.2, rfl⟩
    have hmemB : b.1 ∈ M.componentOfClass A (M.atomBondComponent A b) :=
      (M.mem_componentOfClass A _ b.1).mpr ⟨b.2, rfl⟩
    have hclass : M.atomBondComponent A a = M.atomBondComponent A b :=
      h line _ _ ⟨a.1, hmemA, ha⟩ ⟨b.1, hmemB, hb⟩
    exact (M.bondComponentSetoid_rel_iff A a b).mp (Quotient.exact hclass)
  · rintro h line c d ⟨x, hxc, hxline⟩ ⟨y, hyd, hyline⟩
    rcases (M.mem_componentOfClass A c x).mp hxc with ⟨hxA, hxclass⟩
    rcases (M.mem_componentOfClass A d y).mp hyd with ⟨hyA, hyclass⟩
    rw [← hxclass, ← hyclass]
    exact Quotient.sound (h line ⟨x, hxA⟩ ⟨y, hyA⟩ hxline hyline)

/-- **Remark 10.5(i)** in the spelling assumed by `Prop1213Bounds.lean`. -/
theorem r105Remark105i_b1213 (hpath : M.LinePathWellFormed) {A : Finset M.Atom}
    (hconv : M.r105LineConvex A) : M.b1213Remark105 A :=
  (M.r105b1213_iff_c1215 A).mpr (r105Remark105i hpath hconv)

/-- **Remark 10.5(ii)**, printed page 98, verbatim:

> "(ii) if two particle lines `p1`, `p2` are both connected to a particle line
> `p` via `A` (Definition 3.19), then `p1` and `p2` are also connected via
> `A`."

The printed proof is the one used here: the two atoms of `A` on `p` that
witness the two connections lie in one component of `A` by part (i), so the
two witnessing components are one component. -/
theorem r105Remark105ii (hpath : M.LinePathWellFormed) {A : Finset M.Atom}
    (hconv : M.r105LineConvex A) {p p1 p2 : M.Line}
    (h1 : M.LinesConnectedVia A p1 p) (h2 : M.LinesConnectedVia A p2 p) :
    M.LinesConnectedVia A p1 p2 := by
  obtain ⟨a1, c1, ha1, hc1, ha1line, hc1line, hchain1⟩ := h1
  obtain ⟨a2, c2, ha2, hc2, ha2line, hc2line, hchain2⟩ := h2
  refine ⟨a1, a2, ha1, ha2, ha1line, ha2line, ?_⟩
  refine Relation.EqvGen.trans _ _ _ hchain1 ?_
  refine Relation.EqvGen.trans _ _ _
    (r105Remark105i hpath hconv p ⟨c1, hc1⟩ ⟨c2, hc2⟩ hc1line hc2line) ?_
  exact Relation.EqvGen.symm _ _ hchain2

/-! ## Transitivity of the printed betweenness -/

/-- If `x` is between `n` and `m`, and `m` is between `n` and `n'`, then `x`
is between `n` and `n'`. -/
theorem r105Between_trans_left (hpath : M.LinePathWellFormed) {line : M.Line}
    {n x m n' : M.Atom} (hx : M.R105Between line n x m)
    (hm : M.R105Between line n m n') : M.R105Between line n x n' := by
  obtain ⟨e1, e2, e3, hl1, hBn1, hBx, hBm3, h12, h23⟩ := hx
  obtain ⟨f1, f2, f3, hlf1, hBn, hBm, hBn', hf12, hf23⟩ := hm
  have hl2 : M.lineOfEdge e2 = line :=
    (M.lineOfEdge_eq_of_edgePrecedes h12).symm.trans hl1
  have hl3 : M.lineOfEdge e3 = line :=
    (M.lineOfEdge_eq_of_edgePrecedes h23).symm.trans hl2
  have hlf2 : M.lineOfEdge f2 = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hf12).symm.trans hlf1
  have he1 : e1 = f1 := M.r105BottomEdge_unique hpath hBn1 hBn hl1 hlf1
  have he3 : e3 = f2 := M.r105BottomEdge_unique hpath hBm3 hBm hl3 hlf2
  exact ⟨f1, e2, f3, hlf1, hBn, hBx, hBn', he1 ▸ h12,
    (he3 ▸ h23).trans hf23⟩

/-- If `x` is between `m` and `n'`, and `m` is between `n` and `n'`, then `x`
is between `n` and `n'`. -/
theorem r105Between_trans_right (hpath : M.LinePathWellFormed) {line : M.Line}
    {n m x n' : M.Atom} (hx : M.R105Between line m x n')
    (hm : M.R105Between line n m n') : M.R105Between line n x n' := by
  obtain ⟨e1, e2, e3, hl1, hBm1, hBx, hBn'3, h12, h23⟩ := hx
  obtain ⟨f1, f2, f3, hlf1, hBn, hBm, hBn', hf12, hf23⟩ := hm
  have hl2 : M.lineOfEdge e2 = line :=
    (M.lineOfEdge_eq_of_edgePrecedes h12).symm.trans hl1
  have hl3 : M.lineOfEdge e3 = line :=
    (M.lineOfEdge_eq_of_edgePrecedes h23).symm.trans hl2
  have hlf2 : M.lineOfEdge f2 = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hf12).symm.trans hlf1
  have hlf3 : M.lineOfEdge f3 = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hf23).symm.trans hlf2
  have he1 : e1 = f2 := M.r105BottomEdge_unique hpath hBm1 hBm hl1 hlf2
  have he3 : e3 = f3 := M.r105BottomEdge_unique hpath hBn'3 hBn' hl3 hlf3
  exact ⟨f1, e2, f3, hlf1, hBn, hBx, hBn', hf12.trans (he1 ▸ h12),
    he3 ▸ h23⟩

/-! ## The crux: the printed examples of `A` are line convex

A layer interval is convex along every particle line because Definition
3.1(5c) makes the physical layer monotone along every parent bond, hence
monotone along the printed chain of bonds that runs up a particle line; and a
monotone sequence that starts and ends inside an interval stays inside it. -/

/-- **Definition 3.1(5c) along the printed chain.**  The physical layer never
decreases going up a chain of parent bonds. -/
theorem r105_atomLayer_le_of_chain {data : LayerData M}
    (hmono : data.ParentLayersMonotone) {Q : M.Atom → Prop}
    {high low : M.Atom}
    (h : Relation.ReflTransGen
      (fun parent child => M.Parent parent child ∧ Q parent ∧ Q child)
      high low) :
    (data.atomLayer low).1 ≤ (data.atomLayer high).1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hstep ih => exact Nat.le_trans (hmono hstep.1) ih

/-- **The physical layer is monotone along every particle line.**  This is the
real content of Remark 10.5's first sentence for layer intervals. -/
theorem r105_atomLayer_le_of_between (hpath : M.LinePathWellFormed)
    {data : LayerData M} (hmono : data.ParentLayersMonotone) {line : M.Line}
    {n m n' : M.Atom} (h : M.R105Between line n m n') :
    (data.atomLayer n).1 ≤ (data.atomLayer m).1 ∧
      (data.atomLayer m).1 ≤ (data.atomLayer n').1 := by
  obtain ⟨edgeN, edgeM, edgeN', hlineN, hBEn, hBEm, hBEn', hnm, hmn'⟩ := h
  have hlineM : M.lineOfEdge edgeM = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hnm).symm.trans hlineN
  exact ⟨r105_atomLayer_le_of_chain hmono
      (r105ParentChain_of_edgePrecedes hpath hBEn hBEm hlineN hnm),
    r105_atomLayer_le_of_chain hmono
      (r105ParentChain_of_edgePrecedes hpath hBEm hBEn' hlineM hmn')⟩

/-- **Remark 10.5 for a closed layer interval `M_[l1:l2]` (Definition 10.3).**
Printed page 98: "Let `A` be a layer interval `M_[l1:l2]` (Definition 10.3)".
Certificates: `M.LinePathWellFormed` and Definition 3.1(5c). -/
theorem r105LineConvex_atomsIcc (hpath : M.LinePathWellFormed)
    {data : LayerData M} (hmono : data.ParentLayersMonotone) (lo hi : ℕ) :
    M.r105LineConvex (data.atomsIcc lo hi) := by
  intro line n m n' hn hn' hbetween
  rw [data.mem_atomsIcc] at hn hn' ⊢
  obtain ⟨hlow, hhigh⟩ := r105_atomLayer_le_of_between hpath hmono hbetween
  omega

/-- **Remark 10.5 for an open layer interval `M_(l1:l2)`.** -/
theorem r105LineConvex_atomsIoo (hpath : M.LinePathWellFormed)
    {data : LayerData M} (hmono : data.ParentLayersMonotone) (lo hi : ℕ) :
    M.r105LineConvex (data.atomsIoo lo hi) := by
  intro line n m n' hn hn' hbetween
  rw [data.mem_atomsIoo] at hn hn' ⊢
  obtain ⟨hlow, hhigh⟩ := r105_atomLayer_le_of_between hpath hmono hbetween
  omega

/-- **Remark 10.5 for a lower layer interval `M_<l1`.** -/
theorem r105LineConvex_atomsIio (hpath : M.LinePathWellFormed)
    {data : LayerData M} (hmono : data.ParentLayersMonotone) (hi : ℕ) :
    M.r105LineConvex (data.atomsIio hi) := by
  intro line n m n' hn hn' hbetween
  rw [data.mem_atomsIio] at hn hn' ⊢
  obtain ⟨hlow, hhigh⟩ := r105_atomLayer_le_of_between hpath hmono hbetween
  omega

/-- **Remark 10.5 for an upper layer interval `M_>l1`.** -/
theorem r105LineConvex_atomsIoi (hpath : M.LinePathWellFormed)
    {data : LayerData M} (hmono : data.ParentLayersMonotone) (lo : ℕ) :
    M.r105LineConvex (data.atomsIoi lo) := by
  intro line n m n' hn hn' hbetween
  rw [data.mem_atomsIoi] at hn hn' ⊢
  obtain ⟨hlow, hhigh⟩ := r105_atomLayer_le_of_between hpath hmono hbetween
  omega

/-- **Remark 10.5 for one physical layer `M_l`.**  The degenerate layer
interval `M_[l:l]`. -/
theorem r105LineConvex_atomsAt (hpath : M.LinePathWellFormed)
    {data : LayerData M} (hmono : data.ParentLayersMonotone)
    (layer : AtomLayer data.bounds) :
    M.r105LineConvex (data.atomsAt layer) := by
  intro line n m n' hn hn' hbetween
  rw [data.mem_atomsAt] at hn hn' ⊢
  obtain ⟨hlow, hhigh⟩ := r105_atomLayer_le_of_between hpath hmono hbetween
  refine Subtype.ext ?_
  have hnval : (data.atomLayer n).1 = layer.1 := congrArg Subtype.val hn
  have hn'val : (data.atomLayer n').1 = layer.1 := congrArg Subtype.val hn'
  omega

/-! ## The crux for thin layers (Definition 12.8): an EQUIVALENCE, not a
discharge

The thin layer of an atom is the pair `(l', k)` of Definition 12.8, ordered
lexicographically, and `Refinement.WellFormed.thinLayer_le_of_parent` is its
analogue of Definition 3.1(5c): the thin layer never decreases along a parent
bond, PROVIDED both endpoints survive the deletions of Definition 12.8(1).

That proviso is the whole difference from the original layering, and it cannot
be removed in this encoding: Definition 8.1(1) rejoins the serial neighbours
of a deleted O-atom by a replacement bond and this model never draws one, so a
particle line of `M` still runs through its deleted atoms.  See the module
docstring.  Every statement below that concludes line convexity of a
thin-layer set therefore carries the hypothesis
`hsurv : M.r105LineConvex Rf.survivors`.

**`hsurv` is not an extra input that buys these conclusions; it IS these
conclusions.**  Given the same `hpath`, `hwf`, `hmono` that the statements
below already assume,

> `M.r105LineConvex Rf.survivors`
> `  <-> forall zeta xi, M.r105LineConvex (Rf.atomsThinIcc zeta xi)`

(`r105LineConvex_survivors_iff_atomsThinIcc`), and the right-to-left half
(`r105LineConvex_survivors_of_forall_atomsThinIcc`) uses no certificate at
all.  The equivalence is the result of this section.  Each thin-layer
statement that follows is a corollary of it -- one direction of it -- and not
an independent discharge of anything.

The criterion behind every converse is `r105LineConvex_of_covering`: a family
of subsets of a set `A` recovers line convexity of `A` exactly when any two
atoms of `A` lie in a common member of the family.  For the thin-layer
families that gives:

* RECOVERS `hsurv`, hence is equivalent to it: `atomsThinIcc` (take the closed
  interval spanned by the two endpoints' own thin layers),
  `layerSelectionAtomsThinIic` (take their maximum), `atomsThinIio` (take the
  successor of their maximum, which exists because `ThinLayer.index` ranges
  over all of `Nat`), and the four `Option`-indexed families
  `layerSelectionClosedBelow`, `layerSelectionHalfOpenBelow`,
  `layerSelectionMiddle` and `layerSelectionAboveZetaD`, each through its
  `zetaD = none` branch.
* DOES NOT recover it by this argument: `atomsAtThin`, since no member holds
  two atoms of different thin layers; and `atomsThinIoo`, `atomsThinIoi`,
  `layerSelectionAtomsThinIoc`, since each needs a thin layer STRICTLY below
  both endpoints and the least thin layer has none
  (`r105thinLayer_not_lt_bottom`).  For those four only the direction from
  `hsurv` is proved here, and no converse is claimed for them. -/

/-- **Definition 12.8's monotonicity along the printed chain.**  The thin
layer never decreases going up a chain of parent bonds all of whose atoms
survive the deletions of Definition 12.8(1). -/
theorem r105_thinLayer_le_of_chain {data : LayerData M} {Rf : data.Refinement}
    {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma) (hmono : data.ParentLayersMonotone)
    {Q : M.Atom → Prop} (hQ : ∀ x : M.Atom, Q x → x ∈ Rf.survivors)
    {high low : M.Atom}
    (h : Relation.ReflTransGen
      (fun parent child => M.Parent parent child ∧ Q parent ∧ Q child)
      high low) :
    (Rf.thinLayer low).Le (Rf.thinLayer high) := by
  induction h with
  | refl => exact ThinLayer.le_refl _
  | tail _ hstep ih =>
      exact ThinLayer.le_trans
        (hwf.thinLayer_le_of_parent hmono (hQ _ hstep.2.1) (hQ _ hstep.2.2)
          hstep.1) ih

/-- **The thin layer is monotone along every particle line**, once the
deletions of Definition 12.8(1) are known not to separate that line.

Like the engine below, this does not buy its hypothesis back for free: the
first conjunct of its conclusion, `m in Rf.survivors`, is `hsurv` applied,
so quantified over its arguments the statement recovers `hsurv` with no
certificate.  The genuine content is the two thin-layer inequalities. -/
theorem r105_thinLayer_le_of_between (hpath : M.LinePathWellFormed)
    {data : LayerData M} {Rf : data.Refinement}
    {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma) (hmono : data.ParentLayersMonotone)
    (hsurv : M.r105LineConvex Rf.survivors) {line : M.Line}
    {n m n' : M.Atom} (hn : n ∈ Rf.survivors) (hn' : n' ∈ Rf.survivors)
    (hbetween : M.R105Between line n m n') :
    m ∈ Rf.survivors ∧ (Rf.thinLayer n).Le (Rf.thinLayer m) ∧
      (Rf.thinLayer m).Le (Rf.thinLayer n') := by
  have hm : m ∈ Rf.survivors := hsurv line n m n' hn hn' hbetween
  have hQ1 : ∀ x : M.Atom, M.R105WeaklyBetween line n x m → x ∈ Rf.survivors := by
    rintro x (rfl | rfl | hx)
    · exact hn
    · exact hm
    · exact hsurv line n x n' hn hn' (r105Between_trans_left hpath hx hbetween)
  have hQ2 : ∀ x : M.Atom, M.R105WeaklyBetween line m x n' →
      x ∈ Rf.survivors := by
    rintro x (rfl | rfl | hx)
    · exact hm
    · exact hn'
    · exact hsurv line n x n' hn hn' (r105Between_trans_right hpath hx hbetween)
  obtain ⟨edgeN, edgeM, edgeN', hlineN, hBEn, hBEm, hBEn', hnm, hmn'⟩ :=
    hbetween
  have hlineM : M.lineOfEdge edgeM = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hnm).symm.trans hlineN
  exact ⟨hm,
    r105_thinLayer_le_of_chain hwf hmono hQ1
      (r105ParentChain_of_edgePrecedes hpath hBEn hBEm hlineN hnm),
    r105_thinLayer_le_of_chain hwf hmono hQ2
      (r105ParentChain_of_edgePrecedes hpath hBEm hBEn' hlineM hmn')⟩

/-- **Every set of surviving atoms cut out by an order-convex condition on
thin layers is line convex, GIVEN `hsurv`.**  This is NOT a discharge of the
thin-layer half of Remark 10.5's first sentence, printed page 98 ("or the
same for thin layers (defined in Definition 12.8 below)"), and it is the
strongest statement in this section: instantiated at `A := Rf.survivors` and
`P := fun _ => True` it returns the hypothesis `hsurv` verbatim, so
quantified over its own arguments it is EQUIVALENT to that hypothesis.  It
is the engine the section's conditional corollaries run on, and like them it
is one direction of `r105LineConvex_survivors_iff_atomsThinIcc`. -/
theorem r105LineConvex_of_thinLayer (hpath : M.LinePathWellFormed)
    {data : LayerData M} {Rf : data.Refinement}
    {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma) (hmono : data.ParentLayersMonotone)
    (hsurv : M.r105LineConvex Rf.survivors) (A : Finset M.Atom)
    (P : ThinLayer data.bounds → Prop)
    (hmem : ∀ a : M.Atom, a ∈ A ↔ a ∉ Rf.deleted ∧ P (Rf.thinLayer a))
    (hP : ∀ zeta xi eta : ThinLayer data.bounds, P zeta → P eta →
      zeta.Le xi → xi.Le eta → P xi) :
    M.r105LineConvex A := by
  intro line n m n' hn hn' hbetween
  rw [hmem] at hn hn' ⊢
  obtain ⟨hm, hlow, hhigh⟩ := r105_thinLayer_le_of_between hpath hwf hmono
    hsurv ((Rf.mem_survivors n).mpr hn.1) ((Rf.mem_survivors n').mpr hn'.1)
    hbetween
  exact ⟨(Rf.mem_survivors m).mp hm, hP _ _ _ hn.2 hn'.2 hlow hhigh⟩

/-! ### The covering criterion, and the converse direction -/

/-- **The exact criterion for a family of subsets to recover line convexity of
the ambient set.**  If every member of the family is line convex, every member
lies inside `A`, and any two atoms of `A` lie in a common member, then `A`
itself is line convex.

This is the engine of every converse below, and it is what turns the
thin-layer hypothesis `M.r105LineConvex Rf.survivors` into an equivalent
restatement of the family of conclusions it is used to prove, rather than an
independent input to them. -/
theorem r105LineConvex_of_covering {iota : Type} {A : Finset M.Atom}
    (F : iota → Finset M.Atom) (hsub : ∀ i : iota, F i ⊆ A)
    (hcover : ∀ n n' : M.Atom, n ∈ A → n' ∈ A →
      ∃ i : iota, n ∈ F i ∧ n' ∈ F i)
    (hF : ∀ i : iota, M.r105LineConvex (F i)) :
    M.r105LineConvex A := by
  intro line n m n' hn hn' hbetween
  obtain ⟨i, hni, hn'i⟩ := hcover n n' hn hn'
  exact hsub i (hF i line n m n' hni hn'i hbetween)

/-- Every thin layer has a strict successor: `ThinLayer.index` ranges over all
of `Nat`, so `(l', k + 1)` is strictly above `(l', k)` in Definition 12.8's
lexicographic order.  There is no matching predecessor, by
`r105thinLayer_not_lt_bottom`. -/
theorem r105thinLayer_lt_succ {bounds : LayerBounds}
    (zeta : ThinLayer bounds) : zeta.Lt ⟨zeta.layer, zeta.index + 1⟩ :=
  Or.inr ⟨rfl, Nat.lt_succ_self _⟩

/-- **The thin layer `(ellLo, 0)` is least: nothing is strictly below it.**
The first component is bounded below by `LayerBounds.ellLo` and the second by
`0`.  This is why the thin-layer families whose members need a thin layer
STRICTLY below both endpoints -- `atomsThinIoo`, `atomsThinIoi` and
`layerSelectionAtomsThinIoc` -- cannot recover the certificate through
`r105LineConvex_of_covering`, while the closed, `Iic` and `Iio` families
can. -/
theorem r105thinLayer_not_lt_bottom {bounds : LayerBounds}
    (zeta : ThinLayer bounds) :
    ¬ zeta.Lt ⟨bounds.bottom, 0⟩ := by
  simp only [ThinLayer.Lt, LayerBounds.bottom]
  have h : bounds.ellLo ≤ zeta.layer.1 := AtomLayer.lower_le zeta.layer
  omega

/-- Any two thin layers are spanned by a closed interval whose endpoints are
the two of them, in whichever order. -/
theorem r105thinLayer_exists_span {bounds : LayerBounds}
    (zeta xi : ThinLayer bounds) :
    ∃ lo hi : ThinLayer bounds,
      lo.Le zeta ∧ zeta.Le hi ∧ lo.Le xi ∧ xi.Le hi := by
  rcases ThinLayer.lt_trichotomy zeta xi with hlt | heq | hgt
  · exact ⟨zeta, xi, ThinLayer.le_refl _, ThinLayer.le_of_lt hlt,
      ThinLayer.le_of_lt hlt, ThinLayer.le_refl _⟩
  · subst heq
    exact ⟨zeta, zeta, ThinLayer.le_refl _, ThinLayer.le_refl _,
      ThinLayer.le_refl _, ThinLayer.le_refl _⟩
  · exact ⟨xi, zeta, ThinLayer.le_of_lt hgt, ThinLayer.le_refl _,
      ThinLayer.le_refl _, ThinLayer.le_of_lt hgt⟩

/-- Any two thin layers have a common STRICT upper bound. -/
theorem r105thinLayer_exists_lt_upper {bounds : LayerBounds}
    (zeta xi : ThinLayer bounds) :
    ∃ eta : ThinLayer bounds, zeta.Lt eta ∧ xi.Lt eta := by
  obtain ⟨_, hi, _, hzeta, _, hxi⟩ := r105thinLayer_exists_span zeta xi
  exact ⟨⟨hi.layer, hi.index + 1⟩,
    ThinLayer.lt_of_le_of_lt hzeta (r105thinLayer_lt_succ hi),
    ThinLayer.lt_of_le_of_lt hxi (r105thinLayer_lt_succ hi)⟩

section ThinConverse

variable {data : LayerData M} {Rf : data.Refinement}

/-- **`layerSelectionAboveZetaD Rf none` IS `Rf.survivors`**, by `rfl`.  Stated
so that no reader has to discover it while reading
`r105LineConvex_layerSelectionAboveZetaD`. -/
theorem r105layerSelectionAboveZetaD_none_eq :
    layerSelectionAboveZetaD Rf none = Rf.survivors := rfl

/-- **The certificate is recovered from convexity of the closed thin
intervals.**  No certificate of any kind is used: instantiate the interval at
the two endpoints' own thin layers.  With
`r105LineConvex_atomsThinIcc` this is the equivalence
`r105LineConvex_survivors_iff_atomsThinIcc`. -/
theorem r105LineConvex_survivors_of_forall_atomsThinIcc
    (h : ∀ zeta xi : ThinLayer data.bounds,
      M.r105LineConvex (Rf.atomsThinIcc zeta xi)) :
    M.r105LineConvex Rf.survivors := by
  refine r105LineConvex_of_covering
    (fun z : ThinLayer data.bounds × ThinLayer data.bounds =>
      Rf.atomsThinIcc z.1 z.2) ?_ ?_ (fun z => h z.1 z.2)
  · intro z a ha
    exact (Rf.mem_survivors a).mpr ((Rf.mem_atomsThinIcc z.1 z.2 a).mp ha).1
  · intro n n' hn hn'
    obtain ⟨lo, hi, hlon, hnhi, hlon', hn'hi⟩ :=
      r105thinLayer_exists_span (Rf.thinLayer n) (Rf.thinLayer n')
    exact ⟨(lo, hi),
      (Rf.mem_atomsThinIcc lo hi n).mpr
        ⟨(Rf.mem_survivors n).mp hn, hlon, hnhi⟩,
      (Rf.mem_atomsThinIcc lo hi n').mpr
        ⟨(Rf.mem_survivors n').mp hn', hlon', hn'hi⟩⟩

/-- **The certificate is recovered from convexity of the thin intervals
unbounded below**, by taking the maximum of the two endpoints' thin layers. -/
theorem r105LineConvex_survivors_of_forall_layerSelectionAtomsThinIic
    (h : ∀ xi : ThinLayer data.bounds,
      M.r105LineConvex (layerSelectionAtomsThinIic Rf xi)) :
    M.r105LineConvex Rf.survivors := by
  refine r105LineConvex_of_covering
    (fun xi : ThinLayer data.bounds => layerSelectionAtomsThinIic Rf xi)
    ?_ ?_ h
  · intro xi a ha
    simp only [layerSelectionAtomsThinIic, Finset.mem_filter] at ha
    exact ha.1
  · intro n n' hn hn'
    obtain ⟨_, hi, _, hnhi, _, hn'hi⟩ :=
      r105thinLayer_exists_span (Rf.thinLayer n) (Rf.thinLayer n')
    refine ⟨hi, ?_, ?_⟩
    · simp only [layerSelectionAtomsThinIic, Finset.mem_filter]
      exact ⟨hn, hnhi⟩
    · simp only [layerSelectionAtomsThinIic, Finset.mem_filter]
      exact ⟨hn', hn'hi⟩

/-- **The certificate is recovered from convexity of the open thin intervals
unbounded below**, by taking the successor of the maximum of the two
endpoints' thin layers, which exists by `r105thinLayer_lt_succ`.

The successor exists because `ThinLayer.index` is a `Nat` and the TYPE bounds
it nowhere.  The PRINT bounds it: Definition 12.8 divides a layer into at
most `Gamma + 2` thin layers, and `Refinement.WellFormed.index_le` carries
that bound.  So this converse instantiates at a thin layer that no atom of a
well-formed refinement inhabits.  Nothing is unsound -- `b1213Hypotheses`
quantifies over all of `ThinLayer data.bounds`, and the headline `Icc` and
`Iic` equivalences use only the endpoints' own thin layers -- but the
recovery here leans on the type being wider than the printed index. -/
theorem r105LineConvex_survivors_of_forall_atomsThinIio
    (h : ∀ xi : ThinLayer data.bounds,
      M.r105LineConvex (Rf.atomsThinIio xi)) :
    M.r105LineConvex Rf.survivors := by
  refine r105LineConvex_of_covering
    (fun xi : ThinLayer data.bounds => Rf.atomsThinIio xi) ?_ ?_ h
  · intro xi a ha
    exact (Rf.mem_survivors a).mpr ((Rf.mem_atomsThinIio xi a).mp ha).1
  · intro n n' hn hn'
    obtain ⟨eta, hn_eta, hn'_eta⟩ :=
      r105thinLayer_exists_lt_upper (Rf.thinLayer n) (Rf.thinLayer n')
    exact ⟨eta,
      (Rf.mem_atomsThinIio eta n).mpr ⟨(Rf.mem_survivors n).mp hn, hn_eta⟩,
      (Rf.mem_atomsThinIio eta n').mpr
        ⟨(Rf.mem_survivors n').mp hn', hn'_eta⟩⟩

/-- **The certificate is recovered from Proposition 12.13(1)'s
`M~_[zD:zU]` family**, through its `zetaD = none` branch, which is the thin
interval unbounded below. -/
theorem r105LineConvex_survivors_of_forall_layerSelectionClosedBelow
    (h : ∀ (zetaD : Option (ThinLayer data.bounds))
      (zetaU : ThinLayer data.bounds),
      M.r105LineConvex (layerSelectionClosedBelow Rf zetaD zetaU)) :
    M.r105LineConvex Rf.survivors :=
  r105LineConvex_survivors_of_forall_layerSelectionAtomsThinIic
    (fun xi => h none xi)

/-- **The certificate is recovered from Proposition 12.13(1)'s
`M~_(zD:zU]` family**, through its `zetaD = none` branch, which is again the
thin interval unbounded below. -/
theorem r105LineConvex_survivors_of_forall_layerSelectionHalfOpenBelow
    (h : ∀ (zetaD : Option (ThinLayer data.bounds))
      (zetaU : ThinLayer data.bounds),
      M.r105LineConvex (layerSelectionHalfOpenBelow Rf zetaD zetaU)) :
    M.r105LineConvex Rf.survivors :=
  r105LineConvex_survivors_of_forall_layerSelectionAtomsThinIic
    (fun xi => h none xi)

/-- **The certificate is recovered from Proposition 12.13's `M~_(zD:zU)`
family**, through its `zetaD = none` branch, which is the open thin interval
unbounded below. -/
theorem r105LineConvex_survivors_of_forall_layerSelectionMiddle
    (h : ∀ (zetaD : Option (ThinLayer data.bounds))
      (zetaU : ThinLayer data.bounds),
      M.r105LineConvex (layerSelectionMiddle Rf zetaD zetaU)) :
    M.r105LineConvex Rf.survivors :=
  r105LineConvex_survivors_of_forall_atomsThinIio (fun xi => h none xi)

/-- **The certificate is recovered from Proposition 12.13(1)'s `M~_>zD`
family** for the trivial reason that the family CONTAINS it:
`layerSelectionAboveZetaD Rf none` is `Rf.survivors` by `rfl`
(`r105layerSelectionAboveZetaD_none_eq`), so this converse is the identity. -/
theorem r105LineConvex_survivors_of_forall_layerSelectionAboveZetaD
    (h : ∀ zetaD : Option (ThinLayer data.bounds),
      M.r105LineConvex (layerSelectionAboveZetaD Rf zetaD)) :
    M.r105LineConvex Rf.survivors := h none

end ThinConverse

/-! ### One direction of the equivalence: the corollaries of `hsurv`

Every theorem in this section is the left-to-right half of one of the
equivalences of the next section.  None of them is an independent discharge:
by those equivalences the hypothesis `hsurv` is the family of conclusions
itself. -/

section ThinIntervals

variable {data : LayerData M} {Rf : data.Refinement}
variable {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
variable (hpath : M.LinePathWellFormed) (hwf : Rf.WellFormed hbond gamma)
variable (hmono : data.ParentLayersMonotone)
variable (hsurv : M.r105LineConvex Rf.survivors)

include hpath hwf hmono hsurv

/-- **Remark 10.5 for one thin layer `M~_z` (Definition 12.8).**

This is one direction of the thin-layer equivalence, not an independent
discharge.  No converse is claimed for this family: no member of it holds two
atoms of different thin layers, so it does not recover `hsurv` through
`r105LineConvex_of_covering`. -/
theorem r105LineConvex_atomsAtThin (zeta : ThinLayer data.bounds) :
    M.r105LineConvex (Rf.atomsAtThin zeta) := by
  refine r105LineConvex_of_thinLayer hpath hwf hmono hsurv _
    (fun z => z = zeta) (fun a => Rf.mem_atomsAtThin zeta a) ?_
  intro zeta0 xi eta hzeta0 heta hlow hhigh
  rw [ThinLayer.ext_iff'] at hzeta0 heta ⊢
  simp only [ThinLayer.Le] at hlow hhigh
  omega

/-- **Remark 10.5 for a closed thin layer interval `M~_[z:x]`.**

This is one direction of `r105LineConvex_survivors_iff_atomsThinIcc`, not an
independent discharge: the other direction,
`r105LineConvex_survivors_of_forall_atomsThinIcc`, recovers the hypothesis
`hsurv` from this family of conclusions with no certificate at all. -/
theorem r105LineConvex_atomsThinIcc (zeta xi : ThinLayer data.bounds) :
    M.r105LineConvex (Rf.atomsThinIcc zeta xi) := by
  refine r105LineConvex_of_thinLayer hpath hwf hmono hsurv _
    (fun z => zeta.Le z ∧ z.Le xi) (fun a => Rf.mem_atomsThinIcc zeta xi a) ?_
  intro _ _ _ hzeta0 heta hlow hhigh
  exact ⟨ThinLayer.le_trans hzeta0.1 hlow, ThinLayer.le_trans hhigh heta.2⟩

/-- **Remark 10.5 for an open thin layer interval `M~_(z:x)`.**

One direction of the thin-layer equivalence, not an independent discharge.
No converse is claimed for this family: recovering `hsurv` from it through
`r105LineConvex_of_covering` would need a thin layer strictly below both
endpoints, and the least thin layer has none
(`r105thinLayer_not_lt_bottom`). -/
theorem r105LineConvex_atomsThinIoo (zeta xi : ThinLayer data.bounds) :
    M.r105LineConvex (Rf.atomsThinIoo zeta xi) := by
  refine r105LineConvex_of_thinLayer hpath hwf hmono hsurv _
    (fun z => zeta.Lt z ∧ z.Lt xi) (fun a => Rf.mem_atomsThinIoo zeta xi a) ?_
  intro _ _ _ hzeta0 heta hlow hhigh
  exact ⟨ThinLayer.lt_of_lt_of_le hzeta0.1 hlow,
    ThinLayer.lt_of_le_of_lt hhigh heta.2⟩

/-- **Remark 10.5 for a lower thin layer interval `M~_<x`.**

One direction of `r105LineConvex_survivors_iff_atomsThinIio`, not an
independent discharge. -/
theorem r105LineConvex_atomsThinIio (xi : ThinLayer data.bounds) :
    M.r105LineConvex (Rf.atomsThinIio xi) := by
  refine r105LineConvex_of_thinLayer hpath hwf hmono hsurv _
    (fun z => z.Lt xi) (fun a => Rf.mem_atomsThinIio xi a) ?_
  intro _ _ _ _ heta _ hhigh
  exact ThinLayer.lt_of_le_of_lt hhigh heta

/-- **Remark 10.5 for an upper thin layer interval `M~_>z`.**

One direction of the thin-layer equivalence, not an independent discharge.
No converse is claimed for this family, for the same reason as
`r105LineConvex_atomsThinIoo`. -/
theorem r105LineConvex_atomsThinIoi (zeta : ThinLayer data.bounds) :
    M.r105LineConvex (Rf.atomsThinIoi zeta) := by
  refine r105LineConvex_of_thinLayer hpath hwf hmono hsurv _
    (fun z => zeta.Lt z) (fun a => Rf.mem_atomsThinIoi zeta a) ?_
  intro _ _ _ hzeta0 _ hlow _
  exact ThinLayer.lt_of_lt_of_le hzeta0 hlow

/-- **Remark 10.5 for `M~_<=x`**, the thin layer interval unbounded below used
by Proposition 12.13 when `zD` is absent.

One direction of
`r105LineConvex_survivors_iff_layerSelectionAtomsThinIic`, not an independent
discharge. -/
theorem r105LineConvex_layerSelectionAtomsThinIic (xi : ThinLayer data.bounds) :
    M.r105LineConvex (layerSelectionAtomsThinIic Rf xi) := by
  refine r105LineConvex_of_thinLayer hpath hwf hmono hsurv _
    (fun z => z.Le xi) (fun a => by simp [layerSelectionAtomsThinIic]) ?_
  intro _ _ _ _ heta _ hhigh
  exact ThinLayer.le_trans hhigh heta

/-- **Remark 10.5 for a half-open thin layer interval `M~_(z:x]`.**

One direction of the thin-layer equivalence, not an independent discharge.
No converse is claimed for this family, for the same reason as
`r105LineConvex_atomsThinIoo`. -/
theorem r105LineConvex_layerSelectionAtomsThinIoc
    (zeta xi : ThinLayer data.bounds) :
    M.r105LineConvex (layerSelectionAtomsThinIoc Rf zeta xi) := by
  refine r105LineConvex_of_thinLayer hpath hwf hmono hsurv _
    (fun z => zeta.Lt z ∧ z.Le xi)
    (fun a => by simp [layerSelectionAtomsThinIoc]) ?_
  intro _ _ _ hzeta0 heta hlow hhigh
  exact ⟨ThinLayer.lt_of_lt_of_le hzeta0.1 hlow,
    ThinLayer.le_trans hhigh heta.2⟩

/-- **Remark 10.5 for Proposition 12.13(1)'s `M~_[zD:zU]`.**

One direction of `r105LineConvex_survivors_iff_layerSelectionClosedBelow`,
not an independent discharge. -/
theorem r105LineConvex_layerSelectionClosedBelow
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds) :
    M.r105LineConvex (layerSelectionClosedBelow Rf zetaD zetaU) := by
  cases zetaD with
  | none =>
      exact r105LineConvex_layerSelectionAtomsThinIic hpath hwf hmono hsurv
        zetaU
  | some z => exact r105LineConvex_atomsThinIcc hpath hwf hmono hsurv z zetaU

/-- **Remark 10.5 for Proposition 12.13(1)'s `M~_(zD:zU]`.**

One direction of `r105LineConvex_survivors_iff_layerSelectionHalfOpenBelow`,
not an independent discharge. -/
theorem r105LineConvex_layerSelectionHalfOpenBelow
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds) :
    M.r105LineConvex (layerSelectionHalfOpenBelow Rf zetaD zetaU) := by
  cases zetaD with
  | none =>
      exact r105LineConvex_layerSelectionAtomsThinIic hpath hwf hmono hsurv
        zetaU
  | some z =>
      exact r105LineConvex_layerSelectionAtomsThinIoc hpath hwf hmono hsurv z
        zetaU

/-- **Remark 10.5 for Proposition 12.13's `M~_(zD:zU)`.**

One direction of `r105LineConvex_survivors_iff_layerSelectionMiddle`, not an
independent discharge. -/
theorem r105LineConvex_layerSelectionMiddle
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds) :
    M.r105LineConvex (layerSelectionMiddle Rf zetaD zetaU) := by
  cases zetaD with
  | none => exact r105LineConvex_atomsThinIio hpath hwf hmono hsurv zetaU
  | some z => exact r105LineConvex_atomsThinIoo hpath hwf hmono hsurv z zetaU

/-- **Remark 10.5 for Proposition 12.13(1)'s `M~_>zD`.**

READ THE `none` BRANCH CAREFULLY.  `layerSelectionAboveZetaD Rf none` is
`Rf.survivors` by `rfl` (`r105layerSelectionAboveZetaD_none_eq`), so for
`zetaD = none` the conclusion of this theorem IS its hypothesis `hsurv`, and
the proof of that branch is `exact hsurv` and nothing else.  Only the
`some z` branch has any content, and that branch is one direction of
`r105LineConvex_survivors_iff_layerSelectionAboveZetaD`.  Nothing here is an
independent discharge. -/
theorem r105LineConvex_layerSelectionAboveZetaD
    (zetaD : Option (ThinLayer data.bounds)) :
    M.r105LineConvex (layerSelectionAboveZetaD Rf zetaD) := by
  cases zetaD with
  | none =>
      -- `layerSelectionAboveZetaD Rf none = Rf.survivors` by `rfl`: this is
      -- the hypothesis restated, not a proof of anything.
      exact hsurv
  | some z => exact r105LineConvex_atomsThinIoi hpath hwf hmono hsurv z

end ThinIntervals

/-! ### The equivalences: what the thin-layer section really establishes

Each of these says that the certificate `M.r105LineConvex Rf.survivors`
assumed throughout the previous section is EQUIVALENT, given only `hpath`,
`hwf` and `hmono`, to the family of conclusions it was used to prove.  An
equivalence is an honest result; a one-directional reading of it would be a
smuggled conclusion. -/

section ThinEquivalence

variable {data : LayerData M} {Rf : data.Refinement}
variable {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
variable (hpath : M.LinePathWellFormed) (hwf : Rf.WellFormed hbond gamma)
variable (hmono : data.ParentLayersMonotone)

include hpath hwf hmono

/-- **THE RESULT OF THE THIN-LAYER SECTION.**  Remark 10.5's first sentence
for the survivor set of a Definition 12.8(1) refinement is EQUIVALENT, given
the path certificate, the refinement's well-formedness and Definition 3.1(5c),
to Remark 10.5's first sentence for every closed thin layer interval:

> `M.r105LineConvex Rf.survivors`
> `  <-> forall zeta xi, M.r105LineConvex (Rf.atomsThinIcc zeta xi)`

Left to right is `r105LineConvex_atomsThinIcc`.  Right to left is
`r105LineConvex_survivors_of_forall_atomsThinIcc`, which uses none of the
three certificates: instantiate the interval at the two endpoints' own thin
layers.  So the hypothesis carried by the whole preceding section is not an
extra input; it is the same statement in a different spelling, and the
thin-layer half of Remark 10.5's crux is NOT proved in this development. -/
theorem r105LineConvex_survivors_iff_atomsThinIcc :
    M.r105LineConvex Rf.survivors ↔
      ∀ zeta xi : ThinLayer data.bounds,
        M.r105LineConvex (Rf.atomsThinIcc zeta xi) :=
  ⟨fun hsurv zeta xi =>
      r105LineConvex_atomsThinIcc hpath hwf hmono hsurv zeta xi,
    r105LineConvex_survivors_of_forall_atomsThinIcc⟩

/-- The same equivalence for the thin intervals unbounded below `M~_<=x`. -/
theorem r105LineConvex_survivors_iff_layerSelectionAtomsThinIic :
    M.r105LineConvex Rf.survivors ↔
      ∀ xi : ThinLayer data.bounds,
        M.r105LineConvex (layerSelectionAtomsThinIic Rf xi) :=
  ⟨fun hsurv xi =>
      r105LineConvex_layerSelectionAtomsThinIic hpath hwf hmono hsurv xi,
    r105LineConvex_survivors_of_forall_layerSelectionAtomsThinIic⟩

/-- The same equivalence for the open thin intervals unbounded below
`M~_<x`. -/
theorem r105LineConvex_survivors_iff_atomsThinIio :
    M.r105LineConvex Rf.survivors ↔
      ∀ xi : ThinLayer data.bounds, M.r105LineConvex (Rf.atomsThinIio xi) :=
  ⟨fun hsurv xi => r105LineConvex_atomsThinIio hpath hwf hmono hsurv xi,
    r105LineConvex_survivors_of_forall_atomsThinIio⟩

/-- The same equivalence for Proposition 12.13(1)'s family `M~_[zD:zU]`.  The
`zetaD = none` branch of that family is what carries the converse. -/
theorem r105LineConvex_survivors_iff_layerSelectionClosedBelow :
    M.r105LineConvex Rf.survivors ↔
      ∀ (zetaD : Option (ThinLayer data.bounds))
        (zetaU : ThinLayer data.bounds),
        M.r105LineConvex (layerSelectionClosedBelow Rf zetaD zetaU) :=
  ⟨fun hsurv zetaD zetaU =>
      r105LineConvex_layerSelectionClosedBelow hpath hwf hmono hsurv zetaD
        zetaU,
    r105LineConvex_survivors_of_forall_layerSelectionClosedBelow⟩

/-- The same equivalence for Proposition 12.13(1)'s family `M~_(zD:zU]`. -/
theorem r105LineConvex_survivors_iff_layerSelectionHalfOpenBelow :
    M.r105LineConvex Rf.survivors ↔
      ∀ (zetaD : Option (ThinLayer data.bounds))
        (zetaU : ThinLayer data.bounds),
        M.r105LineConvex (layerSelectionHalfOpenBelow Rf zetaD zetaU) :=
  ⟨fun hsurv zetaD zetaU =>
      r105LineConvex_layerSelectionHalfOpenBelow hpath hwf hmono hsurv zetaD
        zetaU,
    r105LineConvex_survivors_of_forall_layerSelectionHalfOpenBelow⟩

/-- The same equivalence for Proposition 12.13's family `M~_(zD:zU)`. -/
theorem r105LineConvex_survivors_iff_layerSelectionMiddle :
    M.r105LineConvex Rf.survivors ↔
      ∀ (zetaD : Option (ThinLayer data.bounds))
        (zetaU : ThinLayer data.bounds),
        M.r105LineConvex (layerSelectionMiddle Rf zetaD zetaU) :=
  ⟨fun hsurv zetaD zetaU =>
      r105LineConvex_layerSelectionMiddle hpath hwf hmono hsurv zetaD zetaU,
    r105LineConvex_survivors_of_forall_layerSelectionMiddle⟩

/-- The same equivalence for Proposition 12.13(1)'s family `M~_>zD`, where it
is at its most transparent: `layerSelectionAboveZetaD Rf none` IS
`Rf.survivors` by `rfl`, so the family literally contains the hypothesis. -/
theorem r105LineConvex_survivors_iff_layerSelectionAboveZetaD :
    M.r105LineConvex Rf.survivors ↔
      ∀ zetaD : Option (ThinLayer data.bounds),
        M.r105LineConvex (layerSelectionAboveZetaD Rf zetaD) :=
  ⟨fun hsurv zetaD =>
      r105LineConvex_layerSelectionAboveZetaD hpath hwf hmono hsurv zetaD,
    r105LineConvex_survivors_of_forall_layerSelectionAboveZetaD⟩

end ThinEquivalence

/-! ## Unions of connected components -/

/-- `C` is a union of connected components of `A`: it lies inside `A` and is
closed under the component relation of the bond graph induced by `A`.

Printed page 98: "or any union of connected components of a layer
interval". -/
def R105UnionOfComponents (M : RawIncidence) (A C : Finset M.Atom) : Prop :=
  C ⊆ A ∧ ∀ (x : M.Atom) (hx : x ∈ A) (y : M.Atom) (hy : y ∈ A),
    x ∈ C → M.SameBondComponentWithin A ⟨x, hx⟩ ⟨y, hy⟩ → y ∈ C

/-- **Remark 10.5's third example of `A`**, printed page 98: "or any union of
connected components of a layer interval".  A union of connected components of
a line-convex set is line convex: the printed chain from `n` to `m` stays in
`A`, so it exhibits `m` in the component of `n`. -/
theorem r105LineConvex_of_unionOfComponents (hpath : M.LinePathWellFormed)
    {A C : Finset M.Atom} (hA : M.r105LineConvex A)
    (hC : M.R105UnionOfComponents A C) : M.r105LineConvex C := by
  intro line n m n' hn hn' hbetween
  have hnA : n ∈ A := hC.1 hn
  have hn'A : n' ∈ A := hC.1 hn'
  have hmA : m ∈ A := hA line n m n' hnA hn'A hbetween
  have hQ : ∀ x : M.Atom, M.R105WeaklyBetween line n x m → x ∈ A := by
    rintro x (rfl | rfl | hx)
    · exact hnA
    · exact hmA
    · exact hA line n x n' hnA hn'A (r105Between_trans_left hpath hx hbetween)
  obtain ⟨edgeN, edgeM, edgeN', hlineN, hBEn, hBEm, hBEn', hnm, hmn'⟩ :=
    hbetween
  clear hBEn' hmn'
  exact hC.2 n hnA m hmA hn (Relation.EqvGen.symm _ _
    (r105SameBondComponentWithin_of_chain hQ
      (r105ParentChain_of_edgePrecedes hpath hBEn hBEm hlineN hnm) hmA hnA))

/-! ## What this module offers for the seven assumed instances

`Prop1213Bounds.lean` is not edited.  Of the seven `remark105...` fields of
its `b1213Hypotheses`, exactly ONE is genuinely dischargeable here -- this
module does not remove it from the record, and every consumer still supplies
it:
`remark105AtomsAt`, by `r105Remark105i_atomsAt`, from `M.LinePathWellFormed`
and Definition 3.1(5c) alone.

The six statements in the `ThinConditional` section below are CONDITIONAL on
`hsurv : M.r105LineConvex Rf.survivors`, which by the equivalences above is
the family of conclusions itself in another spelling.  They do not reduce the
assumption budget of `b1213Hypotheses` and they are not discharges. -/

/-- **Discharges `b1213Hypotheses.remark105AtomsAt`** -- the one field of the
seven that is genuinely removed from the assumption budget by this module.
Remark 10.5(i) for the original layer `M_l1`, from the path certificate and
Definition 3.1(5c) alone. -/
theorem r105Remark105i_atomsAt (hpath : M.LinePathWellFormed)
    {data : LayerData M} (hmono : data.ParentLayersMonotone)
    (layer : AtomLayer data.bounds) :
    M.b1213Remark105 (data.atomsAt layer) :=
  r105Remark105i_b1213 hpath (r105LineConvex_atomsAt hpath hmono layer)

/-- Remark 10.5(i) for a layer interval `M_[l1:l2]` (Definition 10.3). -/
theorem r105Remark105i_atomsIcc (hpath : M.LinePathWellFormed)
    {data : LayerData M} (hmono : data.ParentLayersMonotone) (lo hi : ℕ) :
    M.b1213Remark105 (data.atomsIcc lo hi) :=
  r105Remark105i_b1213 hpath (r105LineConvex_atomsIcc hpath hmono lo hi)

section ThinConditional

variable {data : LayerData M} {Rf : data.Refinement}
variable {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
variable (hpath : M.LinePathWellFormed) (hwf : Rf.WellFormed hbond gamma)
variable (hmono : data.ParentLayersMonotone)
variable (hsurv : M.r105LineConvex Rf.survivors)

include hpath hsurv

/-- **NOT a discharge of `b1213Hypotheses.remark105Survivors`.**  Remark
10.5(i) for `Rf.survivors` here is `hsurv` -- the printed convexity of that
very same set -- pushed through `r105Remark105i_b1213`.  The field stays
assumed. -/
theorem r105Remark105i_survivors : M.b1213Remark105 Rf.survivors :=
  r105Remark105i_b1213 hpath hsurv

include hwf hmono

/-- **NOT a discharge of `b1213Hypotheses.remark105AboveU`.**  This is
Remark 10.5(i) for `M~_>zU` given `hsurv`, i.e. one direction of the
thin-layer equivalence; the field stays assumed. -/
theorem r105Remark105i_atomsThinIoi (zeta : ThinLayer data.bounds) :
    M.b1213Remark105 (Rf.atomsThinIoi zeta) :=
  r105Remark105i_b1213 hpath
    (r105LineConvex_atomsThinIoi hpath hwf hmono hsurv zeta)

/-- **NOT a discharge of `b1213Hypotheses.remark105AboveD`.**  This is
Remark 10.5(i) for `M~_>zD` given `hsurv`, one direction of
`r105LineConvex_survivors_iff_layerSelectionAboveZetaD`; in the `zetaD = none`
branch the set IS `Rf.survivors` by `rfl`.  The field stays assumed. -/
theorem r105Remark105i_layerSelectionAboveZetaD
    (zetaD : Option (ThinLayer data.bounds)) :
    M.b1213Remark105 (layerSelectionAboveZetaD Rf zetaD) :=
  r105Remark105i_b1213 hpath
    (r105LineConvex_layerSelectionAboveZetaD hpath hwf hmono hsurv zetaD)

/-- **NOT a discharge of `b1213Hypotheses.remark105Closed`.**  This is
Remark 10.5(i) for every closed thin layer interval `M~_[zD:x]` given `hsurv`,
one direction of `r105LineConvex_survivors_iff_layerSelectionClosedBelow`.
The field stays assumed. -/
theorem r105Remark105i_layerSelectionClosedBelow
    (zetaD : Option (ThinLayer data.bounds)) (xi : ThinLayer data.bounds) :
    M.b1213Remark105 (layerSelectionClosedBelow Rf zetaD xi) :=
  r105Remark105i_b1213 hpath
    (r105LineConvex_layerSelectionClosedBelow hpath hwf hmono hsurv zetaD xi)

/-- **NOT a discharge of `b1213Hypotheses.remark105HalfOpen`.**  This is
Remark 10.5(i) for every half-open thin layer interval `M~_(zD:x]` given
`hsurv`, one direction of
`r105LineConvex_survivors_iff_layerSelectionHalfOpenBelow`.  The field stays
assumed. -/
theorem r105Remark105i_layerSelectionHalfOpenBelow
    (zetaD : Option (ThinLayer data.bounds)) (xi : ThinLayer data.bounds) :
    M.b1213Remark105 (layerSelectionHalfOpenBelow Rf zetaD xi) :=
  r105Remark105i_b1213 hpath
    (r105LineConvex_layerSelectionHalfOpenBelow hpath hwf hmono hsurv zetaD xi)

/-- **NOT a discharge of `b1213Hypotheses.remark105Middle`.**  This is
Remark 10.5(i) for `M~_(zD:zU)` given `hsurv`, one direction of
`r105LineConvex_survivors_iff_layerSelectionMiddle`.  The field stays
assumed. -/
theorem r105Remark105i_layerSelectionMiddle
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds) :
    M.b1213Remark105 (layerSelectionMiddle Rf zetaD zetaU) :=
  r105Remark105i_b1213 hpath
    (r105LineConvex_layerSelectionMiddle hpath hwf hmono hsurv zetaD zetaU)

end ThinConditional

end RawIncidence

end Boltzmann.Molecule
