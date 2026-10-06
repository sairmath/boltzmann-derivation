module

public import Boltzmann.Molecule.Cutting.ToyUp
public import Boltzmann.Molecule.Cutting.SegmentCount
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# The potential `σ = #bo/fr − 3|M|` of Proposition 12.2(3), with O-atoms

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(3), printed
page 128:

> "Next, define `σ := #bo/fr − 3|M|` and consider its increment under cutting
> operations, where `#bo/fr` is the number of bonds plus the number of free
> ends (not counting fixed ends), and `|M|` is the number of (remaining) atoms
> in `M`.  It is straightforward to check that cutting a `{2}`, `{33}`, `{3}`
> and `{4}` molecule increases the value of `σ` by 1, 1, 0 and −1.  For
> example, cutting a `{4}` molecule turns 4 bonds/free ends into fixed ends
> when there is no O-atom (the case of O-atoms is similar and the result is
> the same) which decreases `#bo/fr` by 4, and also decreases `|M|` by 1,
> leading to `∆σ = −1`.  In view of the initial and final values of `σ`, we
> then get
>     `#{4} − (#{2} + #{33A}) = σ_init = |M| − |M3| − #bond`,   (12.1)
> where `σ_init` is the initial value of `σ` (with final value `σ_fin = 0`),
> `#bond` is the number of bonds (initially) in `M` and `|M3|` is the number
> of deg 3 atoms; here the last equality is because each atom has deg 3 or 4,
> and each bond is exactly counted twice, so
> `#bo/fr = (total deg of all atoms) − #bond = 4|M| − |M3| − #bond`."

This module carries out the "case of O-atoms".  The potential is read off the
port decoration of a cut state: a bond of the remaining molecule is a pair of
ports carrying `.bond`, and a free end is a port carrying a free nonempty end.
To avoid halving, the module tracks `2σ`, called `sigmaTwo`.

The single-atom cut law `sigmaTwo (S.erase n) = sigmaTwo S + 6 − 2 · deg n`
is where O-atoms enter.  Cutting `n` destroys every intact maximal ov-segment
through `n`; by Proposition 10.4(2) every other surviving atom of such a
segment loses exactly one unit of degree (`CutSingle`), while every bond of
the segment disappears.  The two losses balance because a maximal ov-segment
is a path, with one more atom than bonds (`SegmentCount`).  No structure of
the simple pairs of Definition 8.3(2b) beyond that degree law is needed.

The run-level statements reuse the recorded execution carrier `ToyUpRun` and
the count `toyUpCount` of `ToyUp`, which are generic over `RawIncidence`.
Nothing here assumes the absence of O-atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Live and bond ports of a cut state -/

/-- The ports at surviving atoms that do not carry a fixed end: the port
incidences of the bonds and free ends of the remaining molecule. -/
noncomputable def livePortsIn (M : RawIncidence) (S : Finset M.Atom) :
    Finset M.Port := by
  classical
  exact M.portFinset.filter fun p =>
    M.portAtom p ∈ S ∧ M.portForm S p ≠ .nonemptyEnd .fixed

theorem mem_livePortsIn (M : RawIncidence) (S : Finset M.Atom) (p : M.Port) :
    p ∈ M.livePortsIn S ↔
      M.portAtom p ∈ S ∧ M.portForm S p ≠ .nonemptyEnd .fixed := by
  classical
  simp [livePortsIn, portFinset]

/-- The ports at surviving atoms that carry a bond of the remaining molecule.
Each bond of the remaining molecule contributes exactly two of them. -/
noncomputable def bondPortsIn (M : RawIncidence) (S : Finset M.Atom) :
    Finset M.Port := by
  classical
  exact M.portFinset.filter fun p => M.portAtom p ∈ S ∧ M.portForm S p = .bond

theorem mem_bondPortsIn (M : RawIncidence) (S : Finset M.Atom) (p : M.Port) :
    p ∈ M.bondPortsIn S ↔ M.portAtom p ∈ S ∧ M.portForm S p = .bond := by
  classical
  simp [bondPortsIn, portFinset]

/-- **Twice the potential `σ = #bo/fr − 3|M|` of page 128.**  With
`#bo/fr = #bond + #free`, `2 · #bond` bond ports and one port per free end,
`2 · #bo/fr = 2 · #live − #bondports`. -/
noncomputable def sigmaTwo (M : RawIncidence) (S : Finset M.Atom) : ℤ :=
  2 * ((M.livePortsIn S).card : ℤ) - ((M.bondPortsIn S).card : ℤ) -
    6 * (S.card : ℤ)

/-- No port survives once every atom has been cut. -/
theorem sigmaTwo_empty (M : RawIncidence) : M.sigmaTwo ∅ = 0 := by
  classical
  have hlive : M.livePortsIn ∅ = ∅ := by
    ext p
    simp [mem_livePortsIn]
  have hbond : M.bondPortsIn ∅ = ∅ := by
    ext p
    simp [mem_bondPortsIn]
  simp [sigmaTwo, hlive, hbond]

/-! ## Live ports are counted by degrees -/

theorem livePortsIn_eq_biUnion (M : RawIncidence) (S : Finset M.Atom) :
    M.livePortsIn S = S.biUnion fun a => M.nonFixedPortsIn S a := by
  classical
  ext p
  simp only [mem_livePortsIn, Finset.mem_biUnion, mem_nonFixedPortsIn]
  constructor
  · rintro ⟨ha, hp⟩
    exact ⟨_, ha, rfl, hp⟩
  · rintro ⟨a, ha, rfl, hp⟩
    exact ⟨ha, hp⟩

/-- `#live = Σ deg`, the "total deg of all atoms" of page 128. -/
theorem card_livePortsIn (M : RawIncidence) (S : Finset M.Atom) :
    (M.livePortsIn S).card = ∑ a ∈ S, M.degreeIn S a := by
  classical
  rw [livePortsIn_eq_biUnion]
  unfold degreeIn
  refine Finset.card_biUnion ?_
  intro a _ b _ hab
  rw [Function.onFun, Finset.disjoint_left]
  intro p hpa hpb
  rw [mem_nonFixedPortsIn] at hpa hpb
  exact hab (hpa.1.symm.trans hpb.1)

/-- The degree law of Definition 8.3, summed over the surviving atoms of a
single-atom cut. -/
theorem card_livePortsIn_erase (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {S : Finset M.Atom} {n : M.Atom} (hn : n ∈ S) :
    (M.livePortsIn S).card =
      (M.livePortsIn (S.erase n)).card + M.degreeIn S n +
        ∑ m ∈ S.erase n, (M.newlyFixedPortsAt S (S.erase n) m).card := by
  classical
  rw [card_livePortsIn, card_livePortsIn, ← Finset.add_sum_erase S _ hn]
  have hlaw : ∀ m ∈ S.erase n, M.degreeIn S m =
      M.degreeIn (S.erase n) m + (M.newlyFixedPortsAt S (S.erase n) m).card :=
    fun m hm =>
      (M.degreeIn_add_card_newlyFixedPortsAt hpath hreg (Finset.erase_subset n S)
        hm).symm
  rw [Finset.sum_congr rfl hlaw, Finset.sum_add_distrib]
  omega

/-! ## Bond ports and the segments destroyed by a cut -/

/-- A port carries a bond in a state exactly when its segment is intact there
and its original edge is a bond. -/
theorem portForm_eq_bond_iff (M : RawIncidence) (S : Finset M.Atom) (p : M.Port) :
    M.portForm S p = .bond ↔
      M.SegmentIntact S (M.portEdge p) ∧ M.edgeForm (M.portEdge p) = .bond := by
  constructor
  · intro h
    by_cases hint : M.SegmentIntact S (M.portEdge p)
    · exact ⟨hint, (M.portForm_of_intact hint).symm.trans h⟩
    · exfalso
      rcases M.portForm_of_broken hint with hfix | hfree
      · rw [h] at hfix; exact EdgeForm.noConfusion hfix
      · rw [h] at hfree; exact EdgeForm.noConfusion hfree
  · rintro ⟨hint, hbond⟩
    rw [M.portForm_of_intact hint, hbond]

/-- A segment is intact after erasing an atom exactly when it was intact and
misses that atom. -/
theorem segmentIntact_erase_iff (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) (e : M.Edge) :
    M.SegmentIntact (S.erase n) e ↔
      M.SegmentIntact S e ∧ n ∉ M.segmentAtoms e := by
  classical
  unfold SegmentIntact
  constructor
  · intro h
    refine ⟨h.trans (Finset.erase_subset n S), fun hn => ?_⟩
    exact (Finset.mem_erase.mp (h hn)).1 rfl
  · rintro ⟨h, hn⟩ a ha
    exact Finset.mem_erase.mpr ⟨fun hEq => hn (hEq ▸ ha), h ha⟩

/-- The bond ports of a state that a single-atom cut destroys: the ports at
surviving atoms whose original bond lies on an intact segment through the cut
atom, including the bond ports of the cut atom itself. -/
noncomputable def destroyedBondPorts (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : Finset M.Port := by
  classical
  exact M.portFinset.filter fun p =>
    M.portAtom p ∈ S ∧ M.edgeForm (M.portEdge p) = .bond ∧
      M.SegmentIntact S (M.portEdge p) ∧ n ∈ M.segmentAtoms (M.portEdge p)

theorem mem_destroyedBondPorts (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) (p : M.Port) :
    p ∈ M.destroyedBondPorts S n ↔
      M.portAtom p ∈ S ∧ M.edgeForm (M.portEdge p) = .bond ∧
        M.SegmentIntact S (M.portEdge p) ∧ n ∈ M.segmentAtoms (M.portEdge p) := by
  classical
  simp [destroyedBondPorts, portFinset]

theorem bondPortsIn_erase_subset (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : M.bondPortsIn (S.erase n) ⊆ M.bondPortsIn S := by
  intro p hp
  rw [mem_bondPortsIn] at hp ⊢
  obtain ⟨hatom, hform⟩ := hp
  obtain ⟨hint, hbond⟩ := (M.portForm_eq_bond_iff _ p).mp hform
  refine ⟨Finset.mem_of_mem_erase hatom, ?_⟩
  exact (M.portForm_eq_bond_iff S p).mpr
    ⟨((M.segmentIntact_erase_iff S n _).mp hint).1, hbond⟩

theorem bondPortsIn_sdiff_erase (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) :
    M.bondPortsIn S \ M.bondPortsIn (S.erase n) = M.destroyedBondPorts S n := by
  classical
  ext p
  rw [Finset.mem_sdiff, mem_bondPortsIn, mem_bondPortsIn, mem_destroyedBondPorts,
    M.portForm_eq_bond_iff, M.portForm_eq_bond_iff, M.segmentIntact_erase_iff,
    Finset.mem_erase]
  constructor
  · rintro ⟨⟨hatom, hint, hbond⟩, hnot⟩
    refine ⟨hatom, hbond, hint, ?_⟩
    by_contra hn
    by_cases hne : M.portAtom p = n
    · exact hn (hne ▸ M.portAtom_mem_segmentAtoms p)
    · exact hnot ⟨⟨hne, hatom⟩, ⟨hint, hn⟩, hbond⟩
  · rintro ⟨hatom, hbond, hint, hn⟩
    exact ⟨⟨hatom, hint, hbond⟩, fun h => h.2.1.2 hn⟩

theorem card_bondPortsIn_erase (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) :
    (M.bondPortsIn S).card =
      (M.bondPortsIn (S.erase n)).card + (M.destroyedBondPorts S n).card := by
  classical
  have h := Finset.card_sdiff_add_card_eq_card (M.bondPortsIn_erase_subset S n)
  rw [M.bondPortsIn_sdiff_erase] at h
  omega

/-! ## Maximal ov-segment classes through the cut atom -/

/-- The atoms met by an edge class. -/
noncomputable def classAtoms (M : RawIncidence) (σ : Finset M.Edge) :
    Finset M.Atom :=
  σ.biUnion M.segmentAtoms

theorem mem_classAtoms (M : RawIncidence) (σ : Finset M.Edge) (a : M.Atom) :
    a ∈ M.classAtoms σ ↔ ∃ e ∈ σ, a ∈ M.segmentAtoms e := by
  simp [classAtoms]

/-- Two edges of one maximal class lie on one maximal ov-segment. -/
theorem sameMaximalOvSegment_of_mem_class (M : RawIncidence)
    {σ : Finset M.Edge} (hσ : σ ∈ M.maximalOvSegments) {e f : M.Edge}
    (he : e ∈ σ) (hf : f ∈ σ) : M.SameMaximalOvSegment e f := by
  obtain ⟨g, rfl⟩ := (M.mem_maximalOvSegments σ).mp hσ
  rw [M.mem_maximalOvSegmentEdges] at he hf
  exact M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm he) hf

/-- A maximal class is closed under segment equivalence. -/
theorem mem_class_of_sameMaximalOvSegment (M : RawIncidence)
    {σ : Finset M.Edge} (hσ : σ ∈ M.maximalOvSegments) {e f : M.Edge}
    (he : e ∈ σ) (hef : M.SameMaximalOvSegment e f) : f ∈ σ := by
  obtain ⟨g, rfl⟩ := (M.mem_maximalOvSegments σ).mp hσ
  rw [M.mem_maximalOvSegmentEdges] at he ⊢
  exact M.sameMaximalOvSegment_trans he hef

/-- The atoms of a maximal class are the atoms of any of its edges. -/
theorem classAtoms_eq_segmentAtoms (M : RawIncidence) {σ : Finset M.Edge}
    (hσ : σ ∈ M.maximalOvSegments) {e : M.Edge} (he : e ∈ σ) :
    M.classAtoms σ = M.segmentAtoms e := by
  ext a
  rw [mem_classAtoms]
  constructor
  · rintro ⟨f, hf, ha⟩
    rwa [M.segmentAtoms_congr (M.sameMaximalOvSegment_of_mem_class hσ he hf)]
  · intro ha
    exact ⟨e, he, ha⟩

/-- A class is destroyed by cutting `n` when it is intact and meets `n`. -/
def ClassDestroyed (M : RawIncidence) (S : Finset M.Atom) (n : M.Atom)
    (σ : Finset M.Edge) : Prop :=
  ∃ e ∈ σ, M.SegmentIntact S e ∧ n ∈ M.segmentAtoms e

/-- The maximal classes destroyed by cutting `n` out of `S`. -/
noncomputable def destroyedClasses (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : Finset (Finset M.Edge) := by
  classical
  exact M.maximalOvSegments.filter fun σ => M.ClassDestroyed S n σ

theorem mem_destroyedClasses (M : RawIncidence) (S : Finset M.Atom) (n : M.Atom)
    (σ : Finset M.Edge) :
    σ ∈ M.destroyedClasses S n ↔
      σ ∈ M.maximalOvSegments ∧ M.ClassDestroyed S n σ := by
  classical
  simp [destroyedClasses]

/-- In a destroyed maximal class every edge is intact and meets `n`. -/
theorem classDestroyed_forall (M : RawIncidence) {S : Finset M.Atom}
    {n : M.Atom} {σ : Finset M.Edge} (hσ : σ ∈ M.maximalOvSegments)
    (hdest : M.ClassDestroyed S n σ) {f : M.Edge} (hf : f ∈ σ) :
    M.SegmentIntact S f ∧ n ∈ M.segmentAtoms f := by
  obtain ⟨e, he, hint, hn⟩ := hdest
  have hsame := M.sameMaximalOvSegment_of_mem_class hσ he hf
  exact ⟨(M.segmentIntact_congr S hsame).mp hint,
    (M.segmentAtoms_congr hsame) ▸ hn⟩

/-- The bond ports of an edge class. -/
noncomputable def classBondPorts (M : RawIncidence) (σ : Finset M.Edge) :
    Finset M.Port := by
  classical
  exact M.portFinset.filter fun p =>
    M.portEdge p ∈ σ ∧ M.edgeForm (M.portEdge p) = .bond

theorem mem_classBondPorts (M : RawIncidence) (σ : Finset M.Edge) (p : M.Port) :
    p ∈ M.classBondPorts σ ↔
      M.portEdge p ∈ σ ∧ M.edgeForm (M.portEdge p) = .bond := by
  classical
  simp [classBondPorts, portFinset]

/-- Every bond of a class carries exactly two ports. -/
theorem card_classBondPorts (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (σ : Finset M.Edge) :
    (M.classBondPorts σ).card =
      2 * (σ.filter fun e => M.edgeForm e = .bond).card := by
  classical
  have hEq : M.classBondPorts σ =
      (σ.filter fun e => M.edgeForm e = .bond).biUnion M.portsOfEdge := by
    ext p
    simp only [mem_classBondPorts, Finset.mem_biUnion, Finset.mem_filter,
      mem_portsOfEdge]
    constructor
    · rintro ⟨hmem, hbond⟩
      exact ⟨_, ⟨hmem, hbond⟩, rfl⟩
    · rintro ⟨e, ⟨hmem, hbond⟩, rfl⟩
      exact ⟨hmem, hbond⟩
  rw [hEq, Finset.card_biUnion]
  · rw [Finset.sum_const_nat (m := 2), Nat.mul_comm]
    intro e he
    exact hpath.bondOrientation.bondsHaveTwoPorts e (Finset.mem_filter.mp he).2
  · intro e _ f _ hef
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    rw [mem_portsOfEdge] at hp hq
    exact hef (hp.symm.trans hq)

/-- The destroyed bond ports are the bond ports of the destroyed classes. -/
theorem destroyedBondPorts_eq_biUnion (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) :
    M.destroyedBondPorts S n =
      (M.destroyedClasses S n).biUnion M.classBondPorts := by
  classical
  ext p
  rw [mem_destroyedBondPorts, Finset.mem_biUnion]
  constructor
  · rintro ⟨hatom, hbond, hint, hn⟩
    refine ⟨M.maximalOvSegmentEdges (M.portEdge p), ?_, ?_⟩
    · rw [mem_destroyedClasses]
      exact ⟨M.maximalOvSegmentEdges_mem_maximalOvSegments _,
        M.portEdge p, M.self_mem_maximalOvSegmentEdges _, hint, hn⟩
    · rw [mem_classBondPorts]
      exact ⟨M.self_mem_maximalOvSegmentEdges _, hbond⟩
  · rintro ⟨σ, hσ, hp⟩
    rw [mem_destroyedClasses] at hσ
    rw [mem_classBondPorts] at hp
    obtain ⟨hint, hn⟩ := M.classDestroyed_forall hσ.1 hσ.2 hp.1
    exact ⟨hint (M.portAtom_mem_segmentAtoms p), hp.2, hint, hn⟩

/-- Distinct maximal classes have disjoint bond ports. -/
theorem classBondPorts_pairwiseDisjoint (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) :
    ((M.destroyedClasses S n : Set (Finset M.Edge))).PairwiseDisjoint
      M.classBondPorts := by
  intro σ hσ τ hτ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hpσ hpτ
  rw [Finset.mem_coe, mem_destroyedClasses] at hσ hτ
  rw [mem_classBondPorts] at hpσ hpτ
  exact hne (M.eq_of_mem_maximalOvSegments_of_mem hσ.1 hτ.1 hpσ.1 hpτ.1)

theorem card_destroyedBondPorts_eq_sum (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (S : Finset M.Atom) (n : M.Atom) :
    (M.destroyedBondPorts S n).card =
      ∑ σ ∈ M.destroyedClasses S n,
        2 * (σ.filter fun e => M.edgeForm e = .bond).card := by
  classical
  rw [M.destroyedBondPorts_eq_biUnion,
    Finset.card_biUnion (M.classBondPorts_pairwiseDisjoint S n)]
  exact Finset.sum_congr rfl fun σ _ => M.card_classBondPorts hpath σ

/-! ## Surviving atoms on destroyed segments -/

/-- The surviving atoms lying on an intact segment through the cut atom. -/
noncomputable def destroyedAtoms (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : Finset M.Atom := by
  classical
  exact (S.erase n).filter fun m => ∃ p : M.Port, M.portAtom p = m ∧
    M.SegmentIntact S (M.portEdge p) ∧ n ∈ M.segmentAtoms (M.portEdge p)

theorem mem_destroyedAtoms (M : RawIncidence) (S : Finset M.Atom) (n m : M.Atom) :
    m ∈ M.destroyedAtoms S n ↔
      m ∈ S.erase n ∧ ∃ p : M.Port, M.portAtom p = m ∧
        M.SegmentIntact S (M.portEdge p) ∧ n ∈ M.segmentAtoms (M.portEdge p) := by
  classical
  simp [destroyedAtoms]

/-- A surviving atom of a destroyed segment receives a new fixed end: at a
C-atom on its segment port, at an O-atom on the bottom port of its serial pair
along the segment. -/
theorem exists_newlyFixed_of_mem_destroyedAtoms (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S : Finset M.Atom}
    {n m : M.Atom} (hm : m ∈ M.destroyedAtoms S n) :
    ∃ q : M.Port, q ∈ M.newlyFixedPortsAt S (S.erase n) m := by
  classical
  rw [mem_destroyedAtoms] at hm
  obtain ⟨hmT, p, hp, hint, hn⟩ := hm
  have hmn : m ≠ n := (Finset.mem_erase.mp hmT).1
  have hmseg : m ∈ M.segmentAtoms (M.portEdge p) := hp ▸ M.portAtom_mem_segmentAtoms p
  have hbroken : ¬ M.SegmentIntact (S.erase n) (M.portEdge p) := by
    intro h
    exact (Finset.mem_erase.mp (h hn)).1 rfl
  have hSne : M.portForm S p ≠ .nonemptyEnd .fixed :=
    M.portForm_ne_fixed_on_segment hpath hreg hint hmseg hn hmn
      (M.sameMaximalOvSegment_refl _)
  cases hkind : M.atomKind m with
  | C =>
      refine ⟨p, (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hp, hSne, ?_⟩⟩
      exact M.portForm_of_broken_cAtom hbroken (hp ▸ hkind)
  | O =>
      cases hside : M.portSide p with
      | bottom =>
          refine ⟨p, (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hp, hSne, ?_⟩⟩
          exact M.portForm_of_broken_oAtom_bottom hbroken (hp ▸ hkind) hside
      | top =>
          set q := M.serialPartner hpath p with hq
          have hser : M.SerialPortsAt p q := M.serialPortsAt_serialPartner hpath p
          have hqatom : M.portAtom q = m := hser.1.symm.trans hp
          have hqside : M.portSide q = .bottom :=
            Side.eq_of_ne_of_ne hser.2.1
              (by rw [hside]; exact fun h => Side.noConfusion h)
          have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
            M.sameMaximalOvSegment_of_serialPortsAt (hp ▸ hkind) hser
          have hqbroken : ¬ M.SegmentIntact (S.erase n) (M.portEdge q) := by
            rwa [← M.segmentIntact_congr _ hsame]
          refine ⟨q, (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hqatom, ?_, ?_⟩⟩
          · exact M.portForm_ne_fixed_on_segment hpath hreg hint hmseg hn hmn hsame
          · exact M.portForm_of_broken_oAtom_bottom hqbroken (hqatom ▸ hkind) hqside

/-- The newly fixed ends of a single-atom cut are counted by the surviving
atoms on the destroyed segments, one each. -/
theorem sum_card_newlyFixedPortsAt_erase (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) (S : Finset M.Atom)
    (n : M.Atom) :
    ∑ m ∈ S.erase n, (M.newlyFixedPortsAt S (S.erase n) m).card =
      (M.destroyedAtoms S n).card := by
  classical
  have hpoint : ∀ m ∈ S.erase n, (M.newlyFixedPortsAt S (S.erase n) m).card =
      if m ∈ M.destroyedAtoms S n then 1 else 0 := by
    intro m hm
    by_cases hdest : m ∈ M.destroyedAtoms S n
    · rw [ite_eq_left hdest]
      have hle := M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic h104
        (S := S) (b := n) (Finset.mem_erase.mp hm).1
      obtain ⟨q, hq⟩ := M.exists_newlyFixed_of_mem_destroyedAtoms hpath hreg hdest
      have hpos := Finset.card_pos.mpr ⟨q, hq⟩
      omega
    · rw [ite_eq_right hdest, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      apply hdest
      obtain ⟨hint, _, hn⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hq
      rw [mem_newlyFixedPortsAt] at hq
      exact (M.mem_destroyedAtoms S n m).mpr ⟨hm, q, hq.1, hint, hn⟩
  rw [Finset.sum_congr rfl hpoint, Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  ext m
  rw [Finset.mem_filter, mem_destroyedAtoms]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨((M.mem_destroyedAtoms S n m).mp
      ((M.mem_destroyedAtoms S n m).mpr h)).1, h⟩

/-- The surviving atoms on destroyed segments are the atoms of the destroyed
classes other than the cut atom. -/
theorem destroyedAtoms_eq_biUnion (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) :
    M.destroyedAtoms S n =
      (M.destroyedClasses S n).biUnion fun σ => (M.classAtoms σ).erase n := by
  classical
  ext m
  rw [mem_destroyedAtoms, Finset.mem_biUnion]
  constructor
  · rintro ⟨hmT, p, hp, hint, hn⟩
    refine ⟨M.maximalOvSegmentEdges (M.portEdge p), ?_, ?_⟩
    · rw [mem_destroyedClasses]
      exact ⟨M.maximalOvSegmentEdges_mem_maximalOvSegments _,
        M.portEdge p, M.self_mem_maximalOvSegmentEdges _, hint, hn⟩
    · refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmT).1, ?_⟩
      rw [mem_classAtoms]
      exact ⟨M.portEdge p, M.self_mem_maximalOvSegmentEdges _,
        hp ▸ M.portAtom_mem_segmentAtoms p⟩
  · rintro ⟨σ, hσ, hm⟩
    rw [mem_destroyedClasses] at hσ
    obtain ⟨hmn, hmσ⟩ := Finset.mem_erase.mp hm
    obtain ⟨f, hf, hmf⟩ := (M.mem_classAtoms σ m).mp hmσ
    obtain ⟨hint, hn⟩ := M.classDestroyed_forall hσ.1 hσ.2 hf
    obtain ⟨q, hq, hsame⟩ := (M.mem_segmentAtoms f m).mp hmf
    refine ⟨Finset.mem_erase.mpr ⟨hmn, hint hmf⟩, q, hq, ?_, ?_⟩
    · exact (M.segmentIntact_congr S hsame).mp hint
    · exact (M.segmentAtoms_congr hsame) ▸ hn

/-- **Proposition 10.4(2).**  Two destroyed classes share no surviving atom
other than the cut atom. -/
theorem classAtoms_erase_pairwiseDisjoint (M : RawIncidence)
    (h104 : M.NoTwoOvSegments) (S : Finset M.Atom) (n : M.Atom) :
    ((M.destroyedClasses S n : Set (Finset M.Edge))).PairwiseDisjoint
      fun σ => (M.classAtoms σ).erase n := by
  intro σ hσ τ hτ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro m hmσ hmτ
  rw [Finset.mem_coe, mem_destroyedClasses] at hσ hτ
  obtain ⟨hmn, hmσ⟩ := Finset.mem_erase.mp hmσ
  obtain ⟨_, hmτ⟩ := Finset.mem_erase.mp hmτ
  obtain ⟨e, he, hme⟩ := (M.mem_classAtoms σ m).mp hmσ
  obtain ⟨f, hf, hmf⟩ := (M.mem_classAtoms τ m).mp hmτ
  have hne' := M.classDestroyed_forall hσ.1 hσ.2 he
  have hnf' := M.classDestroyed_forall hτ.1 hτ.2 hf
  have hsame : M.SameMaximalOvSegment e f :=
    h104 m n hmn e f hme hne'.2 hmf hnf'.2
  exact hne (M.eq_of_mem_maximalOvSegments_of_mem hσ.1 hτ.1
    (M.mem_class_of_sameMaximalOvSegment hσ.1 he hsame) hf)

/-- **A maximal ov-segment is a path.**  A destroyed class has one more atom
than bonds; erasing the cut atom leaves exactly as many atoms as bonds. -/
theorem card_classAtoms_erase_of_destroyed (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {S : Finset M.Atom} {n : M.Atom} {σ : Finset M.Edge}
    (hσ : σ ∈ M.destroyedClasses S n) :
    ((M.classAtoms σ).erase n).card =
      (σ.filter fun e => M.edgeForm e = .bond).card := by
  classical
  rw [mem_destroyedClasses] at hσ
  obtain ⟨hmax', hdest⟩ := hσ
  obtain ⟨segment, hmax, hedges⟩ := OvSegment.LinePathWellFormed.exists_isMaximal_ovSegment_of_mem hpath hmax'
  have hfirst : segment.firstEdge ∈ σ := by
    rw [← hedges, List.mem_toFinset]
    exact segment.firstEdge_mem
  have hatoms : M.classAtoms σ = M.segmentAtoms segment.firstEdge :=
    M.classAtoms_eq_segmentAtoms hmax' hfirst
  have hn : n ∈ M.classAtoms σ := by
    obtain ⟨e, he, _, hne⟩ := hdest
    exact (M.mem_classAtoms σ n).mpr ⟨e, he, hne⟩
  have hnonempty : (M.segmentAtoms segment.firstEdge).Nonempty := ⟨n, hatoms ▸ hn⟩
  have hcount := OvSegment.card_bondsInSegment_add_one hpath hacyclic segment hmax
    hnonempty
  have hbonds : segment.bondsInSegment.card =
      (σ.filter fun e => M.edgeForm e = .bond).card := by
    refine Finset.card_bij (fun bond _ => bond.1) ?_ ?_ ?_
    · intro bond hbond
      rw [Finset.mem_filter]
      refine ⟨?_, bond.2⟩
      rw [← hedges, List.mem_toFinset]
      exact (segment.mem_bondsInSegment bond).mp hbond
    · intro first _ second _ hEq
      exact Subtype.ext hEq
    · intro e he
      rw [Finset.mem_filter] at he
      refine ⟨⟨e, he.2⟩, ?_, rfl⟩
      rw [segment.mem_bondsInSegment, ← List.mem_toFinset, hedges]
      exact he.1
  have herase := Finset.card_erase_add_one hn
  rw [hatoms] at herase ⊢
  omega

/-- **The balance of a single-atom cut.**  The destroyed bond ports are twice
the newly created fixed ends: every destroyed segment loses all its bonds and
every surviving atom on it loses one unit of degree, and a segment is a path.
-/
theorem card_destroyedBondPorts (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments)
    (S : Finset M.Atom) (n : M.Atom) :
    (M.destroyedBondPorts S n).card =
      2 * ∑ m ∈ S.erase n, (M.newlyFixedPortsAt S (S.erase n) m).card := by
  classical
  rw [M.sum_card_newlyFixedPortsAt_erase hpath hacyclic hreg h104,
    M.card_destroyedBondPorts_eq_sum hpath, M.destroyedAtoms_eq_biUnion,
    Finset.card_biUnion (M.classAtoms_erase_pairwiseDisjoint h104 S n),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [M.card_classAtoms_erase_of_destroyed hpath hacyclic hσ]

/-! ## The single-atom cut law -/

/-- **Page 128, the case of O-atoms included.**  Cutting one atom as free
changes twice the potential by `6 − 2 · deg`, i.e. changes `σ` by `3 − deg`.
-/
theorem sigmaTwo_erase (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments)
    {S : Finset M.Atom} {n : M.Atom} (hn : n ∈ S) :
    M.sigmaTwo (S.erase n) = M.sigmaTwo S + 6 - 2 * M.degreeIn S n := by
  have hlive := M.card_livePortsIn_erase hpath hreg hn
  have hbond := M.card_bondPortsIn_erase S n
  have hdest := M.card_destroyedBondPorts hpath hacyclic hreg h104 S n
  have hatoms := Finset.card_erase_add_one hn
  unfold sigmaTwo
  omega

/-! ## Increment of a legal UP step -/

/-- Legal UP steps retain exactly the complement of their actual cut set. -/
theorem UpStep.remaining_eq_sdiff {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') : st'.remaining = st.remaining \ A := by
  classical
  cases hstep <;> simp [Finset.sdiff_singleton_eq_erase]

/-- All atoms recorded in a legal cut were present in its pre-cut state. -/
theorem UpStep.cut_subset {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st) : A ⊆ st.remaining := by
  cases hstep with
  | degTwo _ hn _ => simpa using hn
  | chooseDegThree _ _ _ => exact Finset.empty_subset _
  | chooseAny _ _ _ _ => exact Finset.empty_subset _
  | cutSingle hhigh _ => simpa using hinv.focus_subset hhigh.1
  | cutPair hhigh _ hk _ _ _ =>
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hinv.focus_subset hhigh.1
      · exact Finset.mem_singleton.mp hx ▸ hk

/-- A `{33A}` cut has potential increment one: the first atom is cut with
degree 3 and the second with degree 2. -/
theorem sigmaTwo_sdiff_thirtyThreeA (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {S A : Finset M.Atom}
    (hAS : A ⊆ S) (hshape : M.PieceIsThirtyThreeA S A) :
    M.sigmaTwo (S \ A) = M.sigmaTwo S + 2 := by
  classical
  obtain ⟨h33, m, n, hmn, hA, hnTwo⟩ := hshape
  have hm : m ∈ S := hAS (by rw [hA]; simp)
  have hn : n ∈ S.erase m := Finset.mem_erase.mpr
    ⟨Ne.symm hmn, hAS (by rw [hA]; simp)⟩
  have hmThree : M.degreeIn S m = 3 := by
    rw [← M.pieceDegree_eq_degreeIn hpath hreg (show m ∈ A by rw [hA]; simp)]
    exact M.pieceDegree_eq_three_of_pieceIsThirtyThree h33 m (by rw [hA]; simp)
  have hnTwo' : M.degreeIn (S.erase m) n = 2 := by
    rw [← M.pieceDegree_singleton hpath hreg]
    exact hnTwo.1
  have hmSigma := M.sigmaTwo_erase hpath hacyclic hreg h104 hm
  have hnSigma := M.sigmaTwo_erase hpath hacyclic hreg h104 hn
  have hset : S \ A = (S.erase m).erase n := by
    rw [hA]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    tauto
  rw [hset]
  omega

/-- **The increments of page 128.**  Every legal cut of UP changes `σ` by
`+1` for a `{2}` or `{33A}` molecule, `0` for a `{3}` molecule and `−1` for
a `{4}` molecule; the phase-selection steps cut nothing. -/
theorem upStep_sigmaTwo (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) :
    M.sigmaTwo st'.remaining - M.sigmaTwo st.remaining =
      2 * ((if M.PieceIsTwo st.remaining A then 1 else 0 : ℤ) +
        (if M.PieceIsThirtyThree st.remaining A then 1 else 0 : ℤ) -
        (if M.PieceIsFour st.remaining A then 1 else 0 : ℤ)) := by
  classical
  have hsub := hstep.cut_subset hinv
  rw [hstep.remaining_eq_sdiff]
  by_cases hA : A.Nonempty
  · rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep
      hinv hmono hA with htwo | hthree | hfour | h33A
    · obtain ⟨n, hAeq, hnTwo⟩ := htwo
      have hn := hsub (show n ∈ A by rw [hAeq]; simp)
      have hnTwo' : M.degreeIn st.remaining n = 2 := by
        rw [← M.pieceDegree_eq_degreeIn hpath hreg
          (show n ∈ A by rw [hAeq]; simp)]
        exact hnTwo.1
      have hnot33 : ¬ M.PieceIsThirtyThree st.remaining A := by
        intro h
        have hc := M.card_eq_two_of_pieceIsThirtyThree h
        simp [hAeq] at hc
      have hnot4 : ¬ M.PieceIsFour st.remaining A := by
        rintro ⟨m, hm, hmFour⟩
        have hmn : m = n := Finset.singleton_injective (hm.symm.trans hAeq)
        subst m
        have := hnTwo.1
        omega
      have hsigma := M.sigmaTwo_erase hpath hacyclic hreg h104 hn
      have htwo' : M.PieceIsTwo st.remaining A := ⟨n, hAeq, hnTwo⟩
      simp only [ite_eq_left htwo', ite_eq_right hnot33, ite_eq_right hnot4]
      rw [hAeq, Finset.sdiff_singleton_eq_erase]
      omega
    · obtain ⟨n, hAeq, hnThree⟩ := hthree
      have hn := hsub (show n ∈ A by rw [hAeq]; simp)
      have hnThree' : M.degreeIn st.remaining n = 3 := by
        rw [← M.pieceDegree_eq_degreeIn hpath hreg
          (show n ∈ A by rw [hAeq]; simp)]
        exact hnThree
      have hnot33 : ¬ M.PieceIsThirtyThree st.remaining A := by
        intro h
        have hc := M.card_eq_two_of_pieceIsThirtyThree h
        simp [hAeq] at hc
      have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
        rintro ⟨m, hm, hmTwo⟩
        have hmn : m = n := Finset.singleton_injective (hm.symm.trans hAeq)
        subst m
        have := hmTwo.1
        omega
      have hnot4 : ¬ M.PieceIsFour st.remaining A := by
        rintro ⟨m, hm, hmFour⟩
        have hmn : m = n := Finset.singleton_injective (hm.symm.trans hAeq)
        subst m
        omega
      have hsigma := M.sigmaTwo_erase hpath hacyclic hreg h104 hn
      simp only [ite_eq_right hnot2, ite_eq_right hnot33, ite_eq_right hnot4]
      rw [hAeq, Finset.sdiff_singleton_eq_erase]
      omega
    · obtain ⟨n, hAeq, hnFour⟩ := hfour
      have hn := hsub (show n ∈ A by rw [hAeq]; simp)
      have hnFour' : M.degreeIn st.remaining n = 4 := by
        rw [← M.pieceDegree_eq_degreeIn hpath hreg
          (show n ∈ A by rw [hAeq]; simp)]
        exact hnFour
      have hnot33 : ¬ M.PieceIsThirtyThree st.remaining A := by
        intro h
        have hc := M.card_eq_two_of_pieceIsThirtyThree h
        simp [hAeq] at hc
      have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
        rintro ⟨m, hm, hmTwo⟩
        have hmn : m = n := Finset.singleton_injective (hm.symm.trans hAeq)
        subst m
        have := hmTwo.1
        omega
      have hsigma := M.sigmaTwo_erase hpath hacyclic hreg h104 hn
      have hfour' : M.PieceIsFour st.remaining A := ⟨n, hAeq, hnFour⟩
      simp only [ite_eq_right hnot2, ite_eq_right hnot33, ite_eq_left hfour']
      rw [hAeq, Finset.sdiff_singleton_eq_erase]
      omega
    · have hcard := M.card_eq_two_of_pieceIsThirtyThree h33A.1
      have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
        intro h
        have := M.card_eq_one_of_pieceIsTwo h
        omega
      have hnot4 : ¬ M.PieceIsFour st.remaining A := by
        intro h
        have := M.card_eq_one_of_pieceIsFour h
        omega
      simp only [ite_eq_right hnot2, ite_eq_left h33A.1, ite_eq_right hnot4]
      have := M.sigmaTwo_sdiff_thirtyThreeA hpath hacyclic hreg h104 hsub h33A
      omega
  · have hAeq : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
      intro h
      have := M.card_eq_one_of_pieceIsTwo h
      simp [hAeq] at this
    have hnot4 : ¬ M.PieceIsFour st.remaining A := by
      intro h
      have := M.card_eq_one_of_pieceIsFour h
      simp [hAeq] at this
    have hnot33 : ¬ M.PieceIsThirtyThree st.remaining A := by
      intro h
      have := M.card_eq_two_of_pieceIsThirtyThree h
      simp [hAeq] at this
    simp only [ite_eq_right hnot2, ite_eq_right hnot4, ite_eq_right hnot33]
    simp [hAeq]

/-! ## Conservation along a recorded execution -/

/-- The potential telescopes along any recorded legal execution of UP. -/
theorem ToyUpRun.sigmaTwo_conservation (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) :
    M.sigmaTwo fin.remaining - M.sigmaTwo st.remaining =
      2 * ((M.toyUpCount M.PieceIsTwo steps : ℤ) +
        (M.toyUpCount M.PieceIsThirtyThree steps : ℤ) -
        (M.toyUpCount M.PieceIsFour steps : ℤ)) := by
  classical
  induction hrun with
  | nil => simp [toyUpCount]
  | @cons st st' fin A steps hstep _ ih =>
      have hsingle := M.upStep_sigmaTwo hpath hacyclic hreg htop hbottom h104
        hstep hinv hmono
      have htail := ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
      simp only [toyUpCount_cons]
      split_ifs at * <;> omega

/-! ## The initial value of the potential -/

/-- The number of bonds of the molecule. -/
noncomputable def bondCount (M : RawIncidence) : ℕ := by
  classical
  exact (M.edgeFinset.filter fun e => M.edgeForm e = .bond).card

/-- Initially the bond ports are the ports of the bonds, two per bond. -/
theorem card_bondPortsIn_univ (M : RawIncidence) (hpath : M.LinePathWellFormed) :
    (M.bondPortsIn Finset.univ).card = 2 * M.bondCount := by
  classical
  have hEq : M.bondPortsIn Finset.univ = M.classBondPorts M.edgeFinset := by
    ext p
    rw [mem_bondPortsIn, mem_classBondPorts, M.portForm_univ]
    simp [edgeFinset]
  rw [hEq, M.card_classBondPorts hpath]
  rfl

/-- **Page 128: `σ_init = #bo/fr − 3|M|` with `#bo/fr = Σ deg − #bond`.** -/
theorem sigmaTwo_univ (M : RawIncidence) (hpath : M.LinePathWellFormed) :
    M.sigmaTwo Finset.univ =
      2 * ((∑ a : M.Atom, M.degreeIn Finset.univ a : ℕ) : ℤ) -
        2 * (M.bondCount : ℤ) - 6 * ((Finset.univ : Finset M.Atom).card : ℤ) := by
  unfold sigmaTwo
  rw [M.card_livePortsIn, M.card_bondPortsIn_univ hpath]
  push_cast
  ring

/-- **Equation (12.1), first equality.**  Along a complete execution of UP,
the numbers of `{4}`, `{2}` and `{33}` pieces satisfy
`#{4} − (#{2} + #{33}) = σ_init`, stated for twice the potential. -/
theorem toyUp_complete_sigmaTwo_identity (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hnoTop : M.NoCTopFixedEnd) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    2 * ((M.toyUpCount M.PieceIsFour steps : ℤ) -
      ((M.toyUpCount M.PieceIsTwo steps : ℤ) +
        (M.toyUpCount M.PieceIsThirtyThree steps : ℤ))) =
      M.sigmaTwo Finset.univ := by
  have h := hrun.sigmaTwo_conservation M hpath hacyclic hreg htop hbottom h104
    (M.toyUp_initial_invariant) (M.monoProperty_initialUpState hnoTop)
  rw [hfin, M.sigmaTwo_empty] at h
  change 0 - M.sigmaTwo Finset.univ = _ at h
  omega

/-- The number of atoms of degree 3. -/
noncomputable def degreeThreeCount (M : RawIncidence) : ℕ := by
  classical
  exact (Finset.univ : Finset M.Atom).filter (fun a => M.degreeIn Finset.univ a = 3)
    |>.card

/-- When every atom has degree 3 or 4, the total degree is `4|M| − |M3|`. -/
theorem sum_degreeIn_univ_of_three_or_four (M : RawIncidence)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4) :
    (∑ a : M.Atom, M.degreeIn Finset.univ a) + M.degreeThreeCount =
      4 * (Finset.univ : Finset M.Atom).card := by
  classical
  unfold degreeThreeCount
  rw [Finset.card_eq_sum_ones
      ((Finset.univ : Finset M.Atom).filter fun a => M.degreeIn Finset.univ a = 3),
    Finset.sum_filter, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones (Finset.univ : Finset M.Atom), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases hdeg a with h | h <;> simp [h]

/-- **Equation (12.1) in full.**  If every atom has degree 3 or 4, then along a
complete execution of UP,
`#{4} − (#{2} + #{33}) = |M| − |M3| − #bond`. -/
theorem toyUp_complete_equation_12_1 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hnoTop : M.NoCTopFixedEnd)
    (hdeg : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨
      M.degreeIn Finset.univ a = 4)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    (M.toyUpCount M.PieceIsFour steps : ℤ) -
      ((M.toyUpCount M.PieceIsTwo steps : ℤ) +
        (M.toyUpCount M.PieceIsThirtyThree steps : ℤ)) =
      ((Finset.univ : Finset M.Atom).card : ℤ) - (M.degreeThreeCount : ℤ) -
        (M.bondCount : ℤ) := by
  have hid := M.toyUp_complete_sigmaTwo_identity hpath hacyclic hreg htop hbottom
    h104 hnoTop hrun hfin
  have hinit := M.sigmaTwo_univ hpath
  have hsum := M.sum_degreeIn_univ_of_three_or_four hdeg
  have hsum' : ((∑ a : M.Atom, M.degreeIn Finset.univ a : ℕ) : ℤ) +
      (M.degreeThreeCount : ℤ) = 4 * ((Finset.univ : Finset M.Atom).card : ℤ) := by
    exact_mod_cast hsum
  omega

end Boltzmann.Molecule.RawIncidence
