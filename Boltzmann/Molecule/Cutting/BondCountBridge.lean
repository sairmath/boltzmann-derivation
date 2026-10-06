module

public import Boltzmann.Molecule.Cutting.SigmaCount
public import Boltzmann.Molecule.Recollision

/-!
# The two readings of `#bond` are one count

Locked source: arXiv:2408.07818v3.

The proof of Proposition 12.2(3), printed page 128, defines the counting
functional of identity (12.1) through

> "`#bo/fr = (total deg of all atoms) − #bond`"

and the proof of Proposition 12.5, Choice 3, printed page 134, continues:

> "for each `Q'`, we define the quantity `σ = #bo/fr − 3|Q'|` as in the proof
> of Proposition 12.2 (3).  By the same arguments there, we get
> `#{4} − (#{2} + #{33A}) = σ_init = |Q'| − #bond`  (12.8)
> (note that initially `Q'` has no deg 3 atom), where `#bond` is the number of
> bonds in `Q'`.  To calculate `σ_init`, assume `Q'` is formed by joining `q`
> C-molecules with `q − 1` O-atoms as discussed in Choice 2, then we have
> `σ_init = |Q'| − #bond = Σ_j (1 − ρ(Q_j)) − (q − 1) = 1 − Σ_j ρ(Q_j)`  (12.9)
> where `ρ(Q_j)` is the circuit rank of the C-molecule `Q_j`."

Identity (12.8) ends in `RawIncidence.stateBondCount` of `SigmaCount.lean`, while
the `ρ` of (12.9) is Definition 3.13's `RawIncidence.recollisionNumber`, whose
`#bond` is `RawIncidence.bondNumberWithin` of `Recollision.lean`.  This module
identifies the two readings of `#bond`, which is exactly what chains (12.8) to
(12.9) at the level of one molecule.

## The two counts, and the exact relation between them

Both count BOND IDENTITIES of `M`, that is elements of the subtype
`RawIncidence.BondEdge = {e : M.Edge // M.edgeForm e = .bond}`; they differ
only in which bonds a state `S` selects.

* `M.stateBondCount S` keeps the bond `e` when its whole maximal ov-segment
  survives, `M.segmentAtoms e ⊆ S`.
* `M.bondNumberWithin h S` keeps the bond `e` when its own two endpoints
  survive, `h.parentAtom ⟨e, _⟩ ∈ S` and `h.childAtom ⟨e, _⟩ ∈ S`.

The two endpoints of a bond always lie on its maximal ov-segment, so the first
selection refines the second, and the exact relation proved below is

`M.bondNumberWithin h S = M.stateBondCount S + (M.bcbSplitBonds h S).card`.

The correction term counts the bonds both of whose endpoints survive while
some OTHER atom of their maximal ov-segment has been cut; such an atom is
reached from the bond only through a serial passage at an O-atom, so the
correction term is empty as soon as the molecule has no O-atom, which is
Definition 8.3(1)'s

> "If `M` contains only C-atoms (so each maximal ov-segment is just a bond)".

In the initial state `S = Finset.univ` the correction term is empty and the
two counts agree on the nose, and they agree more generally whenever `S` is a
union of maximal ov-segments.  Nothing here needs an acyclicity, regularity or
particle-line certificate: only the oriented-bond certificate
`BondOrientationWellFormed`, which is what names the two endpoints of a bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The endpoints of a bond lie on its maximal ov-segment -/

/-- The parent endpoint of a bond is an atom of the bond's maximal
ov-segment. -/
theorem bcb_parentAtom_mem_segmentAtoms (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (bond : M.BondEdge) :
    h.parentAtom bond ∈ M.segmentAtoms bond.1 := by
  have hmem := M.portAtom_mem_segmentAtoms (h.portOnSide bond .bottom)
  rw [h.portEdge_portOnSide bond .bottom] at hmem
  exact hmem

/-- The child endpoint of a bond is an atom of the bond's maximal
ov-segment. -/
theorem bcb_childAtom_mem_segmentAtoms (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (bond : M.BondEdge) :
    h.childAtom bond ∈ M.segmentAtoms bond.1 := by
  have hmem := M.portAtom_mem_segmentAtoms (h.portOnSide bond .top)
  rw [h.portEdge_portOnSide bond .top] at hmem
  exact hmem

/-- A port of a bond on a given local side is the distinguished port of the
oriented-bond certificate on that side. -/
theorem bcb_eq_portOnSide (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (bond : M.BondEdge) {p : M.Port}
    {side : Side} (hedge : M.portEdge p = bond.1)
    (hside : M.portSide p = side) : p = h.portOnSide bond side := by
  classical
  have hcard : (M.portsOfEdgeOnSide bond.1 side).card = 1 := by
    cases side with
    | bottom => exact h.bottomPort_card bond.1 bond.2
    | top => exact h.topPort_card bond.1 bond.2
  refine Finset.card_le_one.mp (le_of_eq hcard) p ?_ _
    (h.portOnSide_mem bond side)
  exact (M.mem_portsOfEdgeOnSide bond.1 side p).mpr ⟨hedge, hside⟩

/-! ## Splitting `bondsWithin` by intactness of the maximal ov-segment -/

/-- The bonds of `M` that the state `S` keeps in the sense of identity
(12.1): both endpoints survive AND the whole maximal ov-segment is intact. -/
noncomputable def bcbIntactBonds (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact (M.bondsWithin h S).filter fun bond => M.SegmentIntact S bond.1

/-- **The correction term.**  The bonds of `M` that Definition 3.13 counts in
`S` but identity (12.1) does not: both endpoints survive, yet the maximal
ov-segment carrying the bond has been broken elsewhere. -/
noncomputable def bcbSplitBonds (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact (M.bondsWithin h S).filter fun bond => ¬ M.SegmentIntact S bond.1

/-- Membership in the kept bonds. -/
theorem bcb_mem_intactBonds (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom)
    (bond : M.BondEdge) :
    bond ∈ M.bcbIntactBonds h S ↔
      bond ∈ M.bondsWithin h S ∧ M.SegmentIntact S bond.1 := by
  classical
  simp [bcbIntactBonds]

/-- Membership in the correction term. -/
theorem bcb_mem_splitBonds (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom)
    (bond : M.BondEdge) :
    bond ∈ M.bcbSplitBonds h S ↔
      bond ∈ M.bondsWithin h S ∧ ¬ M.SegmentIntact S bond.1 := by
  classical
  simp [bcbSplitBonds]

/-- **The discrepancy, spelled out.**  A bond is in the correction term
exactly when its two endpoints survive while some atom of its maximal
ov-segment has been cut. -/
theorem bcb_mem_splitBonds_iff (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom)
    (bond : M.BondEdge) :
    bond ∈ M.bcbSplitBonds h S ↔
      (h.parentAtom bond ∈ S ∧ h.childAtom bond ∈ S) ∧
        ∃ a ∈ M.segmentAtoms bond.1, a ∉ S := by
  classical
  rw [M.bcb_mem_splitBonds h S bond, M.mem_bondsWithin]
  constructor
  · rintro ⟨hends, hbroken⟩
    exact ⟨hends, Finset.not_subset.mp hbroken⟩
  · rintro ⟨hends, hex⟩
    exact ⟨hends, Finset.not_subset.mpr hex⟩

/-- The kept bonds and the correction term are disjoint. -/
theorem bcb_disjoint_intactBonds_splitBonds (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom) :
    Disjoint (M.bcbIntactBonds h S) (M.bcbSplitBonds h S) := by
  classical
  refine Finset.disjoint_left.mpr fun bond hint hsplit => ?_
  exact ((M.bcb_mem_splitBonds h S bond).mp hsplit).2
    ((M.bcb_mem_intactBonds h S bond).mp hint).2

/-- The kept bonds and the correction term exhaust `bondsWithin`. -/
theorem bcb_union_intactBonds_splitBonds (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom) :
    M.bcbIntactBonds h S ∪ M.bcbSplitBonds h S = M.bondsWithin h S := by
  classical
  ext bond
  rw [Finset.mem_union, M.bcb_mem_intactBonds h S bond,
    M.bcb_mem_splitBonds h S bond]
  by_cases hint : M.SegmentIntact S bond.1
  · simp [hint]
  · simp [hint]

/-! ## `stateBondCount` counts exactly the kept bonds -/

/-- **Identity (12.1)'s `#bond` is a count of bond identities.**  Forgetting
the bond certificate is injective, so `M.stateBondCount S` is the number of kept
bond identities. -/
theorem bcb_bondCount_eq_card_intactBonds (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom) :
    M.stateBondCount S = (M.bcbIntactBonds h S).card := by
  classical
  have hinj : Function.Injective (Subtype.val : M.BondEdge → M.Edge) :=
    Subtype.val_injective
  rw [← Finset.card_image_of_injective (M.bcbIntactBonds h S) hinj]
  unfold stateBondCount
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, edgeFinset, Finset.mem_univ,
    true_and, M.bcb_mem_intactBonds h S, M.mem_bondsWithin]
  constructor
  · rintro ⟨hbond, hintact⟩
    exact ⟨⟨e, hbond⟩,
      ⟨⟨hintact (M.bcb_parentAtom_mem_segmentAtoms h ⟨e, hbond⟩),
        hintact (M.bcb_childAtom_mem_segmentAtoms h ⟨e, hbond⟩)⟩, hintact⟩,
      rfl⟩
  · rintro ⟨bond, ⟨_, hintact⟩, rfl⟩
    exact ⟨bond.2, hintact⟩

/-! ## The exact relation between the two counts -/

/-- **The relative version, for an arbitrary cut state.**  Definition 3.13's
`#bond` exceeds identity (12.1)'s `#bond` by exactly the number of bonds whose
maximal ov-segment is broken away from their own two endpoints. -/
theorem bcb_bondNumberWithin_eq_bondCount_add_card_splitBonds
    (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (S : Finset M.Atom) :
    M.bondNumberWithin h S =
      M.stateBondCount S + (M.bcbSplitBonds h S).card := by
  classical
  have hcard := Finset.card_union_of_disjoint
    (M.bcb_disjoint_intactBonds_splitBonds h S)
  rw [M.bcb_union_intactBonds_splitBonds h S] at hcard
  rw [M.bcb_bondCount_eq_card_intactBonds h S]
  unfold bondNumberWithin
  omega

/-- Identity (12.1) never overcounts Definition 3.13. -/
theorem bcb_bondCount_le_bondNumberWithin (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom) :
    M.stateBondCount S ≤ M.bondNumberWithin h S := by
  have hrel := M.bcb_bondNumberWithin_eq_bondCount_add_card_splitBonds h S
  omega

/-! ## The initial state -/

/-- In the initial state no maximal ov-segment is broken, so the correction
term is empty. -/
theorem bcb_splitBonds_univ_eq_empty (M : RawIncidence)
    (h : M.BondOrientationWellFormed) :
    M.bcbSplitBonds h (Finset.univ : Finset M.Atom) = ∅ := by
  classical
  refine Finset.eq_empty_iff_forall_notMem.mpr fun bond hbond => ?_
  exact ((M.bcb_mem_splitBonds h Finset.univ bond).mp hbond).2
    (M.segmentIntact_univ bond.1)

/-- **The identification in the initial state.**  Where every maximal
ov-segment is intact, identity (12.1)'s `#bond` and Definition 3.13's `#bond`
are the same number: they agree on the nose, with no correction term. -/
theorem bcb_bondCount_eq_bondNumberWithin_univ (M : RawIncidence)
    (h : M.BondOrientationWellFormed) :
    M.stateBondCount (Finset.univ : Finset M.Atom) =
      M.bondNumberWithin h (Finset.univ : Finset M.Atom) := by
  have hrel := M.bcb_bondNumberWithin_eq_bondCount_add_card_splitBonds h
    (Finset.univ : Finset M.Atom)
  rw [M.bcb_splitBonds_univ_eq_empty h, Finset.card_empty] at hrel
  omega

/-! ## The side condition, and three ways to discharge it -/

/-- **The side condition the identification needs.**  Whenever both endpoints
of a bond survive in `S`, the whole maximal ov-segment carrying that bond
survives.

This is what Definition 8.3(2), printed page 68, supplies for the states that
occur in a cutting sequence:

> "For each maximal ov-segment `σ` that contains an atom in `A` and an atom in
> `M\A` (other maximal ov-segments are not affected) ..."

-- a maximal ov-segment is either untouched or destroyed, never left with a
bond whose endpoints both survive. -/
def bcbSegmentClosed (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (S : Finset M.Atom) : Prop :=
  ∀ bond : M.BondEdge, h.parentAtom bond ∈ S → h.childAtom bond ∈ S →
    M.SegmentIntact S bond.1

/-- Under the side condition the correction term is empty. -/
theorem bcb_splitBonds_eq_empty_of_segmentClosed (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (hclosed : M.bcbSegmentClosed h S) : M.bcbSplitBonds h S = ∅ := by
  classical
  refine Finset.eq_empty_iff_forall_notMem.mpr fun bond hbond => ?_
  obtain ⟨hends, hbroken⟩ := (M.bcb_mem_splitBonds h S bond).mp hbond
  rw [M.mem_bondsWithin] at hends
  exact hbroken (hclosed bond hends.1 hends.2)

/-- **The identification for a cut state.**  Under the side condition the two
`#bond` counts of the paper are literally the same number. -/
theorem bcb_bondCount_eq_bondNumberWithin (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (hclosed : M.bcbSegmentClosed h S) :
    M.stateBondCount S = M.bondNumberWithin h S := by
  have hrel := M.bcb_bondNumberWithin_eq_bondCount_add_card_splitBonds h S
  rw [M.bcb_splitBonds_eq_empty_of_segmentClosed h hclosed,
    Finset.card_empty] at hrel
  omega

/-- `S` is a union of maximal ov-segments: any maximal ov-segment meeting `S`
lies entirely inside `S`.  This is how a component `Q'` of the remaining
molecule in Choice 3 of Proposition 12.5 is presented, since a component is
closed under ov-adjacency. -/
def bcbSegmentSaturated (M : RawIncidence) (S : Finset M.Atom) : Prop :=
  ∀ e : M.Edge, ∀ a ∈ M.segmentAtoms e, a ∈ S → M.segmentAtoms e ⊆ S

/-- A union of maximal ov-segments satisfies the side condition. -/
theorem bcb_segmentClosed_of_segmentSaturated (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (hsat : M.bcbSegmentSaturated S) : M.bcbSegmentClosed h S := by
  intro bond hparent _
  exact hsat bond.1 (h.parentAtom bond)
    (M.bcb_parentAtom_mem_segmentAtoms h bond) hparent

/-- The initial state is a union of maximal ov-segments. -/
theorem bcb_segmentSaturated_univ (M : RawIncidence) :
    M.bcbSegmentSaturated (Finset.univ : Finset M.Atom) :=
  fun e _ _ _ => M.segmentIntact_univ e

/-- The initial state satisfies the side condition. -/
theorem bcb_segmentClosed_univ (M : RawIncidence)
    (h : M.BondOrientationWellFormed) :
    M.bcbSegmentClosed h (Finset.univ : Finset M.Atom) :=
  M.bcb_segmentClosed_of_segmentSaturated h (M.bcb_segmentSaturated_univ)

/-! ## Definition 8.3(1): with only C-atoms the side condition is automatic -/

/-- **Definition 8.3(1), printed page 68:**

> "If `M` contains only C-atoms (so each maximal ov-segment is just a bond)"

Every step of `SameMaximalOvSegment` is a serial passage at an O-atom, so
without O-atoms a maximal ov-segment is a single edge. -/
theorem bcb_eq_of_sameMaximalOvSegment_of_noOAtom (M : RawIncidence)
    (hO : ∀ a : M.Atom, M.atomKind a ≠ .O) {e f : M.Edge}
    (hsame : M.SameMaximalOvSegment e f) : e = f := by
  induction hsame with
  | refl => rfl
  | tail _ hstep _ =>
      rcases hstep with ⟨o, hoK, -⟩ | ⟨o, hoK, -⟩
      · exact absurd hoK (hO o)
      · exact absurd hoK (hO o)

/-- Without O-atoms the maximal ov-segment of a bond carries no atom beyond
the bond's own two endpoints. -/
theorem bcb_segmentAtoms_subset_of_noOAtom (M : RawIncidence)
    (h : M.BondOrientationWellFormed)
    (hO : ∀ a : M.Atom, M.atomKind a ≠ .O) (bond : M.BondEdge) :
    M.segmentAtoms bond.1 ⊆ {h.parentAtom bond, h.childAtom bond} := by
  classical
  intro a ha
  obtain ⟨p, hp, hsame⟩ := (M.mem_segmentAtoms bond.1 a).mp ha
  have hedge : M.portEdge p = bond.1 :=
    (M.bcb_eq_of_sameMaximalOvSegment_of_noOAtom hO hsame).symm
  cases hside : M.portSide p with
  | bottom =>
      have hport : p = h.portOnSide bond .bottom :=
        M.bcb_eq_portOnSide h bond hedge hside
      refine Finset.mem_insert.mpr (Or.inl ?_)
      rw [← hp, hport]
      rfl
  | top =>
      have hport : p = h.portOnSide bond .top :=
        M.bcb_eq_portOnSide h bond hedge hside
      refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [Finset.mem_singleton, ← hp, hport]
      rfl

/-- **The side condition, proved from Definition 8.3(1)'s hypothesis.**  A
molecule with only C-atoms satisfies the side condition in every state. -/
theorem bcb_segmentClosed_of_noOAtom (M : RawIncidence)
    (h : M.BondOrientationWellFormed)
    (hO : ∀ a : M.Atom, M.atomKind a ≠ .O) (S : Finset M.Atom) :
    M.bcbSegmentClosed h S := by
  classical
  intro bond hparent hchild a ha
  rcases Finset.mem_insert.mp
    (M.bcb_segmentAtoms_subset_of_noOAtom h hO bond ha) with hEq | hEq
  · exact hEq ▸ hparent
  · exact (Finset.mem_singleton.mp hEq) ▸ hchild

/-- **The discrepancy is caused by O-atoms alone.**  A molecule with only
C-atoms has no correction term in any state. -/
theorem bcb_splitBonds_eq_empty_of_noOAtom (M : RawIncidence)
    (h : M.BondOrientationWellFormed)
    (hO : ∀ a : M.Atom, M.atomKind a ≠ .O) (S : Finset M.Atom) :
    M.bcbSplitBonds h S = ∅ :=
  M.bcb_splitBonds_eq_empty_of_segmentClosed h
    (M.bcb_segmentClosed_of_noOAtom h hO S)

/-! ## Chaining (12.8) to (12.9) -/

/-- The total degree of a state all of whose atoms have degree 4.  This is the
printed parenthesis "(note that initially `Q'` has no deg 3 atom)" on page
134. -/
theorem bcb_degreeSum_of_degreeIn_eq_four (M : RawIncidence)
    {S : Finset M.Atom} (hdeg : ∀ a ∈ S, M.degreeIn S a = 4) :
    M.degreeSum S = 4 * S.card := by
  unfold degreeSum
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The unconditional bridge.**  With no hypothesis whatsoever, the counting
functional of identity (12.1) and the recollision number of Definition 3.13
differ by the total degree, the atom count, the component count and the
correction term. -/
theorem bcb_sigmaCount_add_recollisionNumber (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (S : Finset M.Atom) :
    M.sigmaCount S + M.recollisionNumber h S =
      (M.degreeSum S : ℤ) - 4 * (S.card : ℤ) +
        (M.bondComponentNumber S : ℤ) + ((M.bcbSplitBonds h S).card : ℤ) := by
  have hrel := M.bcb_bondNumberWithin_eq_bondCount_add_card_splitBonds h S
  unfold sigmaCount boFrCount recollisionNumber
  omega

/-- **Identity (12.8) with `#bond` read as Definition 3.13's `#bond`.**  On a
state with no deg 3 atom and satisfying the side condition,
`σ_init = |Q'| − #bond` holds with `#bond = M.bondNumberWithin h S`. -/
theorem bcb_sigmaCount_eq_card_sub_bondNumberWithin (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (hclosed : M.bcbSegmentClosed h S)
    (hdeg : ∀ a ∈ S, M.degreeIn S a = 4) :
    M.sigmaCount S = (S.card : ℤ) - (M.bondNumberWithin h S : ℤ) := by
  have hbond := M.bcb_bondCount_eq_bondNumberWithin h hclosed
  have hsum := M.bcb_degreeSum_of_degreeIn_eq_four hdeg
  unfold sigmaCount boFrCount
  omega

/-- **The chain from (12.8) to (12.9), in general form.**  On a state with no
deg 3 atom and satisfying the side condition, the counting functional `σ` of
identity (12.1) is `#comp − ρ` with `ρ` Definition 3.13's recollision
number. -/
theorem bcb_sigmaCount_eq_bondComponentNumber_sub_recollisionNumber
    (M : RawIncidence) (h : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (hclosed : M.bcbSegmentClosed h S)
    (hdeg : ∀ a ∈ S, M.degreeIn S a = 4) :
    M.sigmaCount S =
      (M.bondComponentNumber S : ℤ) - M.recollisionNumber h S := by
  have hbond := M.bcb_bondCount_eq_bondNumberWithin h hclosed
  have hsum := M.bcb_degreeSum_of_degreeIn_eq_four hdeg
  unfold sigmaCount boFrCount recollisionNumber
  omega

/-- **The chain from (12.8) to (12.9), printed page 134.**

> "`σ_init = |Q'| − #bond = Σ_j (1 − ρ(Q_j)) − (q − 1) = 1 − Σ_j ρ(Q_j)`"

On a bond-connected state with no deg 3 atom and satisfying the side
condition, the counting functional `σ` of identity (12.1) is `1 − ρ` with `ρ`
Definition 3.13's recollision number.  This is the missing link: the left-hand
side is the `σ_init` that identity (12.8) computes with
`RawIncidence.stateBondCount`, the right-hand side is the `1 − ρ(Q')` that (12.9)
computes with `RawIncidence.bondNumberWithin`. -/
theorem bcb_sigmaCount_eq (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (hclosed : M.bcbSegmentClosed h S)
    (hdeg : ∀ a ∈ S, M.degreeIn S a = 4)
    (hcomp : M.bondComponentNumber S = 1) :
    M.sigmaCount S = 1 - M.recollisionNumber h S := by
  have hmain :=
    M.bcb_sigmaCount_eq_bondComponentNumber_sub_recollisionNumber h hclosed
      hdeg
  rw [hcomp] at hmain
  omega

end RawIncidence

end Boltzmann.Molecule
