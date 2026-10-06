module

public import Boltzmann.Molecule.Layering
public import Boltzmann.Molecule.Recollision
public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.Molecule.Cutting.OvOrder

/-!
# Section 12.2-12.3: layer intervals, layer refining, and thin layers

Locked source: arXiv:2408.07818v3.

This file formalizes the layer-interval notation of Definition 10.3 (printed
page 96), the refined layers of Definition 12.8 (printed page 137), the
combinatorial content of Lemma 12.7 (printed page 136) that is available
without a cycle-extraction theory, the primitivity notion of Definition 12.4
(printed page 132) used by Lemma 12.6 (printed page 135), the two immediate
cases of Lemma 12.6, the lexicographic reduction of Proposition 12.9(5)
(printed page 137) to its assumed single-layer case, and the hypotheses of
Proposition 12.10 (printed page 139) together with the closure properties they
force.

`Refinement.WellFormed` below is a bundle of ASSUMPTIONS about a refinement,
not a theorem about one, and nothing in this repository constructs an instance
of it; the declarations in its namespace are therefore restatements of its
fields, or reductions to them, and never independent proofs.

Definition 10.3, printed page 96, verbatim:

> "Let `M_l'` be the layers of `M`.  Define the layer intervals
> `M_[l1:l2] := union of M_l' over l1 <= l' <= l2`,
> `M_(l1:l2) := union of M_l' over l1 < l' < l2`,
> `M_<l1 = union of M_l' over l' < l1`, etc.
> After defining the refined layers `M~_z` (Definition 12.8) below. we will use
> the same notations `M~_[z1:z2]` etc. for the intervals of refined layers."

WHAT IS NOT FORMALIZED HERE is listed in the docstrings of the individual
declarations: the existence half of Lemma 12.7 (the induction on the circuit
rank, which needs a cycle-extraction theorem that this development does not
have), Proposition 12.9(1)-(2), the component counts of Proposition 12.9(3)-(4),
Proposition 12.9(6)-(8), and the cutting-sequence conclusions of Lemma 12.6 and
Proposition 12.10.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace LayerData

variable {M : RawIncidence}

/-! ## The paper's single layer index `l[n]`, read by two functions -/

/-- The paper writes one layer index `l[n]` (Definition 3.1(5c)), but this
development carries two functions for it: `LayerData.atomLayer`, which is the
layering used by Definition 10.3, Definition 12.4 and Definition 12.8, and
`SplittingData.layer`, which is the copy that Definition 9.4(3b) reads when it
compares `l[n1]` with `l[n2]`.  Nothing in the two records ties them together,
so every statement that mentions both must carry this compatibility
requirement, which says that they are the same printed function `l[n]`.

Without it, the layer clause of Definition 12.4(i) and the layer alternative
of Definition 9.4(3b) speak about unrelated data, and the opening move of the
proof of Lemma 12.6 ("`n` and `n'` must belong to the same original layer
`M_l'`, otherwise `{n, n'}` is good by Definition 9.4") cannot be assembled.
`goodThirtyThreeA_of_atomLayer_ne` below is that move, stated with this
hypothesis supplied. -/
def SplittingLayerCompatible (data : LayerData M) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  ∀ a : M.Atom, D.layer a = (data.atomLayer a).1

/-- Compatible layer functions give equal layer indices from equal layers. -/
theorem SplittingLayerCompatible.layer_eq {data : LayerData M} {d : ℕ}
    {D : M.SplittingData d} (hcompat : data.SplittingLayerCompatible D)
    {a b : M.Atom} (h : data.atomLayer a = data.atomLayer b) :
    D.layer a = D.layer b := by
  rw [hcompat a, hcompat b, h]

/-- Compatible layer functions give distinct layer indices from distinct
layers.  This is the direction used by Definition 9.4(3b). -/
theorem SplittingLayerCompatible.layer_ne {data : LayerData M} {d : ℕ}
    {D : M.SplittingData d} (hcompat : data.SplittingLayerCompatible D)
    {a b : M.Atom} (h : data.atomLayer a ≠ data.atomLayer b) :
    D.layer a ≠ D.layer b := by
  rw [hcompat a, hcompat b]
  intro hval
  exact h (Subtype.ext hval)

/-! ## Definition 10.3: the layer intervals of the original layering -/

/-- Definition 10.3's closed layer interval `M_[l1:l2]`.

The endpoints are plain natural numbers, so an endpoint outside the printed
layer bounds is allowed and simply selects fewer atoms. -/
def atomsIcc (data : LayerData M) (lo hi : ℕ) : Finset M.Atom :=
  M.atomFinset.filter fun atom =>
    lo ≤ (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 ≤ hi

/-- Definition 10.3's open layer interval `M_(l1:l2)`. -/
def atomsIoo (data : LayerData M) (lo hi : ℕ) : Finset M.Atom :=
  M.atomFinset.filter fun atom =>
    lo < (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 < hi

/-- Definition 10.3's lower layer interval `M_<l1`. -/
def atomsIio (data : LayerData M) (hi : ℕ) : Finset M.Atom :=
  M.atomFinset.filter fun atom => (data.atomLayer atom).1 < hi

/-- The upper layer interval `M_>l1` covered by Definition 10.3's "etc.". -/
def atomsIoi (data : LayerData M) (lo : ℕ) : Finset M.Atom :=
  M.atomFinset.filter fun atom => lo < (data.atomLayer atom).1

/-- Membership in the closed layer interval of Definition 10.3. -/
@[simp] theorem mem_atomsIcc (data : LayerData M) (lo hi : ℕ)
    (atom : M.Atom) :
    atom ∈ data.atomsIcc lo hi ↔
      lo ≤ (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 ≤ hi := by
  simp [atomsIcc]

/-- Membership in the open layer interval of Definition 10.3. -/
@[simp] theorem mem_atomsIoo (data : LayerData M) (lo hi : ℕ)
    (atom : M.Atom) :
    atom ∈ data.atomsIoo lo hi ↔
      lo < (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 < hi := by
  simp [atomsIoo]

/-- Membership in the lower layer interval of Definition 10.3. -/
@[simp] theorem mem_atomsIio (data : LayerData M) (hi : ℕ) (atom : M.Atom) :
    atom ∈ data.atomsIio hi ↔ (data.atomLayer atom).1 < hi := by
  simp [atomsIio]

/-- Membership in the upper layer interval of Definition 10.3. -/
@[simp] theorem mem_atomsIoi (data : LayerData M) (lo : ℕ) (atom : M.Atom) :
    atom ∈ data.atomsIoi lo ↔ lo < (data.atomLayer atom).1 := by
  simp [atomsIoi]

/-- A single layer sits inside the closed interval that contains its index. -/
theorem atomsAt_subset_atomsIcc (data : LayerData M)
    (layer : AtomLayer data.bounds) {lo hi : ℕ} (hlo : lo ≤ layer.1)
    (hhi : layer.1 ≤ hi) : data.atomsAt layer ⊆ data.atomsIcc lo hi := by
  intro atom hatom
  rw [data.mem_atomsAt] at hatom
  rw [data.mem_atomsIcc, hatom]
  exact ⟨hlo, hhi⟩

/-- The open interval is contained in the closed interval. -/
theorem atomsIoo_subset_atomsIcc (data : LayerData M) (lo hi : ℕ) :
    data.atomsIoo lo hi ⊆ data.atomsIcc lo hi := by
  intro atom hatom
  rw [data.mem_atomsIoo] at hatom
  rw [data.mem_atomsIcc]
  omega

/-- Closed layer intervals grow with their endpoints. -/
theorem atomsIcc_subset_atomsIcc (data : LayerData M) {lo hi lo' hi' : ℕ}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    data.atomsIcc lo hi ⊆ data.atomsIcc lo' hi' := by
  intro atom hatom
  rw [data.mem_atomsIcc] at hatom ⊢
  omega

/-- Lower layer intervals grow with their endpoint. -/
theorem atomsIio_subset_atomsIio (data : LayerData M) {hi hi' : ℕ}
    (h : hi ≤ hi') : data.atomsIio hi ⊆ data.atomsIio hi' := by
  intro atom hatom
  rw [data.mem_atomsIio] at hatom ⊢
  omega

/-- The closed interval `M_[lo:hi]` and the lower interval `M_<lo` are
disjoint. -/
theorem disjoint_atomsIio_atomsIcc (data : LayerData M) (lo hi : ℕ) :
    Disjoint (data.atomsIio lo) (data.atomsIcc lo hi) := by
  refine Finset.disjoint_left.mpr ?_
  intro atom hlow hhigh
  rw [data.mem_atomsIio] at hlow
  rw [data.mem_atomsIcc] at hhigh
  omega

end LayerData

/-! ## Definition 12.8: thin layers and their lexicographic order -/

/-- Definition 12.8's refined layer number, printed as the pair `(l', k)`.

> "the atoms in `M~_l'` are divided into at most `Gamma + 2` disjoint subsets,
> each of them indicated by a refined layer number.  We will call these thin
> layers."

The first component is the original physical layer `l'` of Definition 3.1 and
the second is the index `k` produced by Definition 12.8(1)-(2). -/
structure ThinLayer (bounds : LayerBounds) where
  /-- The original physical layer `l'`. -/
  layer : AtomLayer bounds
  /-- The refined index `k`, with `k = 0` the special value of Definition
  12.8(1). -/
  index : ℕ
  deriving DecidableEq

namespace ThinLayer

variable {bounds : LayerBounds}

/-- Two thin layers agree exactly when both components agree. -/
theorem ext_iff' (zeta xi : ThinLayer bounds) :
    zeta = xi ↔ zeta.layer.1 = xi.layer.1 ∧ zeta.index = xi.index := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hlayer, hindex⟩
    cases zeta with
    | mk zlayer zindex =>
        cases xi with
        | mk xlayer xindex =>
            simp only [mk.injEq]
            exact ⟨Subtype.ext hlayer, hindex⟩

/-- Definition 12.8's lexicographic strict order on thin layers:

> "The thin layers defined above are linearly ordered by lexicographic ordering
> (where we first compare `l'` and then compare `k`)." -/
def Lt (zeta xi : ThinLayer bounds) : Prop :=
  zeta.layer.1 < xi.layer.1 ∨
    (zeta.layer.1 = xi.layer.1 ∧ zeta.index < xi.index)

/-- The non-strict lexicographic order on thin layers. -/
def Le (zeta xi : ThinLayer bounds) : Prop :=
  zeta.layer.1 < xi.layer.1 ∨
    (zeta.layer.1 = xi.layer.1 ∧ zeta.index ≤ xi.index)

/-- The lexicographic strict order on thin layers is decidable. -/
instance instDecidableLt (zeta xi : ThinLayer bounds) :
    Decidable (zeta.Lt xi) := by
  unfold Lt
  infer_instance

/-- The lexicographic order on thin layers is decidable. -/
instance instDecidableLe (zeta xi : ThinLayer bounds) :
    Decidable (zeta.Le xi) := by
  unfold Le
  infer_instance

/-- No thin layer precedes itself. -/
theorem lt_irrefl (zeta : ThinLayer bounds) : ¬ zeta.Lt zeta := by
  simp only [Lt]
  omega

/-- The lexicographic strict order on thin layers is transitive. -/
theorem lt_trans {zeta xi eta : ThinLayer bounds} (hfirst : zeta.Lt xi)
    (hsecond : xi.Lt eta) : zeta.Lt eta := by
  simp only [Lt] at hfirst hsecond ⊢
  omega

/-- The lexicographic order on thin layers is reflexive. -/
theorem le_refl (zeta : ThinLayer bounds) : zeta.Le zeta :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

/-- The lexicographic order on thin layers is transitive. -/
theorem le_trans {zeta xi eta : ThinLayer bounds} (hfirst : zeta.Le xi)
    (hsecond : xi.Le eta) : zeta.Le eta := by
  simp only [Le] at hfirst hsecond ⊢
  omega

/-- The lexicographic order on thin layers is antisymmetric. -/
theorem le_antisymm {zeta xi : ThinLayer bounds} (hfirst : zeta.Le xi)
    (hsecond : xi.Le zeta) : zeta = xi := by
  rw [ext_iff']
  simp only [Le] at hfirst hsecond
  omega

/-- A strict thin layer inequality is in particular a non-strict one. -/
theorem le_of_lt {zeta xi : ThinLayer bounds} (h : zeta.Lt xi) :
    zeta.Le xi := by
  simp only [Lt] at h
  simp only [Le]
  omega

/-- Strict and non-strict thin layer inequalities compose. -/
theorem lt_of_lt_of_le {zeta xi eta : ThinLayer bounds} (hfirst : zeta.Lt xi)
    (hsecond : xi.Le eta) : zeta.Lt eta := by
  simp only [Lt, Le] at hfirst hsecond ⊢
  omega

/-- Non-strict and strict thin layer inequalities compose. -/
theorem lt_of_le_of_lt {zeta xi eta : ThinLayer bounds} (hfirst : zeta.Le xi)
    (hsecond : xi.Lt eta) : zeta.Lt eta := by
  simp only [Lt, Le] at hfirst hsecond ⊢
  omega

/-- The lexicographic order is total: the thin layers are linearly ordered. -/
theorem lt_trichotomy (zeta xi : ThinLayer bounds) :
    zeta.Lt xi ∨ zeta = xi ∨ xi.Lt zeta := by
  by_cases heq : zeta = xi
  · exact Or.inr (Or.inl heq)
  · rw [ext_iff'] at heq
    simp only [Lt]
    omega

/-- A thin layer fails to precede another exactly when it is at least as
large. -/
theorem not_lt_iff_le (zeta xi : ThinLayer bounds) :
    ¬ zeta.Lt xi ↔ xi.Le zeta := by
  simp only [Lt, Le]
  omega

end ThinLayer

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Forests, components, and cyclic components of an atom subset -/

/-- A selected atom set is a forest when its circuit rank of Definition 3.13
vanishes.  Lemma 12.7 and Proposition 12.9(3)-(4) use exactly this property,
which for a connected set is the paper's "tree". -/
def IsForestIn (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Prop :=
  M.recollisionNumber hbond A = 0

/-- Remark 3.14's nonnegativity turns "forest" into "not cyclic". -/
theorem isForestIn_iff_not_isCyclic (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.IsForestIn hbond A ↔ ¬ M.IsCyclic hbond A := by
  have hnonneg := M.recollisionNumber_nonneg hbond A
  unfold IsForestIn IsCyclic IsRecollisional
  omega

/-- A forest is not cyclic. -/
theorem not_isCyclic_of_isForestIn {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {A : Finset M.Atom}
    (h : M.IsForestIn hbond A) : ¬ M.IsCyclic hbond A :=
  (M.isForestIn_iff_not_isCyclic hbond A).mp h

/-- The atoms of one connected component of the bond graph induced by `A`. -/
noncomputable def componentOfClass (M : RawIncidence) (A : Finset M.Atom)
    (component : M.BondComponent A) : Finset M.Atom := by
  classical
  exact A.filter fun b =>
    ∃ hb : b ∈ A, M.atomBondComponent A ⟨b, hb⟩ = component

/-- Membership in the atom set of one bond component. -/
theorem mem_componentOfClass (M : RawIncidence) (A : Finset M.Atom)
    (component : M.BondComponent A) (b : M.Atom) :
    b ∈ M.componentOfClass A component ↔
      ∃ hb : b ∈ A, M.atomBondComponent A ⟨b, hb⟩ = component := by
  classical
  simp [componentOfClass]

/-- One component is part of the selected atom set. -/
theorem componentOfClass_subset (M : RawIncidence) (A : Finset M.Atom)
    (component : M.BondComponent A) : M.componentOfClass A component ⊆ A := by
  classical
  exact Finset.filter_subset _ _

/-- The connected component of `A` containing a selected atom. -/
noncomputable def componentOfAtomIn (M : RawIncidence) (A : Finset M.Atom)
    (a : M.AtomIn A) : Finset M.Atom :=
  M.componentOfClass A (M.atomBondComponent A a)

/-- Membership in the component of a selected atom. -/
theorem mem_componentOfAtomIn (M : RawIncidence) (A : Finset M.Atom)
    (a : M.AtomIn A) (b : M.Atom) :
    b ∈ M.componentOfAtomIn A a ↔
      ∃ hb : b ∈ A, M.SameBondComponentWithin A ⟨b, hb⟩ a := by
  unfold componentOfAtomIn
  rw [M.mem_componentOfClass]
  constructor
  · rintro ⟨hb, hEq⟩
    exact ⟨hb, (M.bondComponentMk_eq_iff A ⟨b, hb⟩ a).mp hEq⟩
  · rintro ⟨hb, hsame⟩
    exact ⟨hb, (M.bondComponentMk_eq_iff A ⟨b, hb⟩ a).mpr hsame⟩

/-- The component of a selected atom is part of the selected atom set. -/
theorem componentOfAtomIn_subset (M : RawIncidence) (A : Finset M.Atom)
    (a : M.AtomIn A) : M.componentOfAtomIn A a ⊆ A :=
  M.componentOfClass_subset A _

/-- An atom belongs to its own component. -/
theorem mem_componentOfAtomIn_self (M : RawIncidence) (A : Finset M.Atom)
    (a : M.AtomIn A) : a.1 ∈ M.componentOfAtomIn A a := by
  rw [M.mem_componentOfAtomIn]
  exact ⟨a.2, Relation.EqvGen.refl a⟩

/-- Proposition 12.10's `#cyc.comp(A)`: the number of connected components of
`A` that contain a cycle within that component. -/
noncomputable def cyclicComponentNumber (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) : ℕ := by
  classical
  exact (Finset.univ.filter fun component : M.BondComponent A =>
    M.IsCyclic hbond (M.componentOfClass A component)).card

/-- Not more components of `A` are cyclic than `A` has components. -/
theorem cyclicComponentNumber_le_bondComponentNumber (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.cyclicComponentNumber hbond A ≤ M.bondComponentNumber A := by
  classical
  unfold cyclicComponentNumber bondComponentNumber
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_univ]

/-! ## Connectedness of a selected atom set, and trees -/

/-- Connectedness of a selected atom set: any two of its atoms are joined by a
bond path that never leaves the set.  This is the hypothesis "connected
molecule" of Lemma 12.7, printed page 136, and it is the half of the printed
clause (i), "each `M^(k)` is a tree", that circuit rank zero alone does not
supply.  `RawIncidence.lemma127IsConnectedIn` of
`Boltzmann.Molecule.Cutting.Section122` is the same predicate, restated there
next to the geometry of the printed proof; `fcn_isConnectedIn_iff_lemma127`
identifies the two. -/
def fcnIsConnectedIn (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ a b : M.AtomIn A, M.SameBondComponentWithin A a b

/-- The empty atom set is connected: it carries no pair of atoms to join. -/
theorem fcn_isConnectedIn_empty (M : RawIncidence) :
    M.fcnIsConnectedIn (∅ : Finset M.Atom) := by
  intro a
  exact absurd a.2 (Finset.notMem_empty a.1)

/-- A tree in the sense of Lemma 12.7(i), printed page 136: a connected set
whose circuit rank vanishes.  This is the printed clause (i) verbatim, and it
is what the `forest` and `fibers_connected` fields of `TreeSplitting` deliver
together. -/
def fcnIsTreeIn (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Prop :=
  M.IsForestIn hbond A ∧ M.fcnIsConnectedIn A

/-- Below the cut, the recombined index of the printed proof of Lemma 12.7 has
exactly the fibers of the lower splitting.  The lower indices run from `1` to
`p + 1` and the shifted upper indices start at `p + 2`, so a fiber with index
at most `p + 1` meets only the lower set. -/
theorem fcn_glue_fiber_low {M : RawIncidence} {low high : Finset M.Atom}
    {ilow ihigh : M.Atom → ℕ} {p k : ℕ} (hpos : ∀ a ∈ high, 1 ≤ ihigh a)
    (hk : k ≤ p + 1) :
    ((low ∪ high).filter fun a =>
        (if a ∈ low then ilow a else ihigh a + (p + 1)) = k) =
      low.filter fun a => ilow a = k := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hmem, hval⟩
    by_cases hlow : c ∈ low
    · rw [ite_eq_left hlow] at hval
      exact ⟨hlow, hval⟩
    · rw [ite_eq_right hlow] at hval
      have hhigh : c ∈ high := by
        rcases hmem with hcase | hcase
        · exact absurd hcase hlow
        · exact hcase
      have := hpos c hhigh
      omega
  · rintro ⟨hlow, hval⟩
    exact ⟨Or.inl hlow, by rw [ite_eq_left hlow]; exact hval⟩

/-- Above the cut, the recombined index of the printed proof of Lemma 12.7 has
exactly the shifted fibers of the upper splitting. -/
theorem fcn_glue_fiber_high {M : RawIncidence} {low high : Finset M.Atom}
    {ilow ihigh : M.Atom → ℕ} {p k : ℕ} (hdisj : Disjoint low high)
    (hle : ∀ a ∈ low, ilow a ≤ p + 1) (hk : ¬ k ≤ p + 1) :
    ((low ∪ high).filter fun a =>
        (if a ∈ low then ilow a else ihigh a + (p + 1)) = k) =
      high.filter fun a => ihigh a = k - (p + 1) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hmem, hval⟩
    by_cases hlow : c ∈ low
    · rw [ite_eq_left hlow] at hval
      have := hle c hlow
      omega
    · rw [ite_eq_right hlow] at hval
      have hhigh : c ∈ high := by
        rcases hmem with hcase | hcase
        · exact absurd hcase hlow
        · exact hcase
      exact ⟨hhigh, by omega⟩
  · rintro ⟨hhigh, hval⟩
    have hlow : c ∉ low := fun hmem =>
      (Finset.disjoint_left.mp hdisj hmem) hhigh
    refine ⟨Or.inr hhigh, ?_⟩
    rw [ite_eq_right hlow, hval]
    omega

/-! ## Lemma 12.7: splitting a layer into thin layers -/

/-- **Lemma 12.7**, printed page 136, verbatim:

> "Let `M` be a connected molecule with `rho(M) <= Gamma`, see Definition 3.13.
> Then we can divide `M` into at most `Gamma + 1` disjoint subsets `M^(k)` for
> `1 <= k <= gamma <= Gamma + 1`, such that (i) each `M^(k)` is a tree, and
> (ii) if `k < k'` then no atom in `M^(k)` can be parent of any atom in
> `M^(k')`.  See Figure 47.  Note that, unlike the original layer defined by
> time intervals, there is no time inequality between atoms in different thin
> layers within the same original layer, other than those coming from
> parent-child relations."

This structure is the conclusion of Lemma 12.7 as data: the index function
`k`, the bound `gamma + 1` on its values, clause (i) and clause (ii).  Clause
(i) is carried by the two fields `forest` (circuit rank zero, which is what
Proposition 12.9(3)-(4) asserts) and `fibers_connected`; together they are the
printed "each `M^(k)` is a tree", packaged as `fcn_isTreeIn_fiber` below.

The existence of such a splitting for every connected `A` with
`rho(A) <= Gamma` is NOT proved here: the printed induction needs a cycle
extraction theorem (from `rho(M) > 0` produce an actual cycle of atoms, then a
lowest atom of it with two parents on it) that this development does not have.
What is proved below is the induction's base case `ofForest` and its
recombination step `glue`. -/
structure TreeSplitting (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (gamma : ℕ) where
  /-- The thin layer index `k` of Lemma 12.7. -/
  index : M.Atom → ℕ
  /-- Indices of selected atoms start at `1`. -/
  index_pos : ∀ a ∈ A, 1 ≤ index a
  /-- At most `gamma + 1` indices are used. -/
  index_le : ∀ a ∈ A, index a ≤ gamma + 1
  /-- Lemma 12.7(i), first half: each index fiber is a forest. -/
  forest : ∀ k : ℕ, 1 ≤ k → k ≤ gamma + 1 →
    M.IsForestIn hbond (A.filter fun a => index a = k)
  /-- Lemma 12.7(i), second half: each index fiber is connected.  With
  `forest` this is the printed clause (i), "each `M^(k)` is a tree".  Fibers
  outside the range `1 <= k <= gamma + 1` are empty, hence connected, so no
  range restriction is needed. -/
  fibers_connected : ∀ k : ℕ,
    M.fcnIsConnectedIn (A.filter fun a => index a = k)
  /-- Lemma 12.7(ii): no atom of a lower index is the parent of an atom of a
  higher index. -/
  no_parent_upward : ∀ a ∈ A, ∀ b ∈ A, M.Parent a b → ¬ index a < index b

namespace TreeSplitting

/-- The base case of Lemma 12.7, printed page 136: "If `rho(M) = 0` then `M`
is a tree and there is nothing to prove".  A connected forest is already one
thin layer, and it is that single layer's tree.  The connectedness hypothesis
is the lemma's own "let `M` be a connected molecule"; it is filled in by
`assumption` at call sites that keep it in context, so adding it does not
disturb them. -/
def ofForest (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (h : M.IsForestIn hbond A)
    (hconn : M.fcnIsConnectedIn A := by assumption) :
    M.TreeSplitting hbond A 0 where
  index := fun _ => 1
  index_pos := fun _ _ => Nat.le_refl 1
  index_le := fun _ _ => Nat.le_refl 1
  forest := by
    intro k hk hk'
    have hk1 : k = 1 := by omega
    subst hk1
    have hfilter : (A.filter fun _ => (1 : ℕ) = 1) = A :=
      Finset.filter_true_of_mem fun _ _ => rfl
    rw [hfilter]
    exact h
  fibers_connected := by
    intro k
    by_cases hk1 : k = 1
    · subst hk1
      have hfilter : (A.filter fun _ => (1 : ℕ) = 1) = A :=
        Finset.filter_true_of_mem fun _ _ => rfl
      rw [hfilter]
      exact hconn
    · have hempty : (A.filter fun _ => (1 : ℕ) = k) = ∅ :=
        Finset.filter_false_of_mem fun _ _ hval => hk1 hval.symm
      rw [hempty]
      exact M.fcn_isConnectedIn_empty
  no_parent_upward := fun _ _ _ _ _ => by omega

/-- The recombination step of Lemma 12.7: two splittings of disjoint atom sets,
with no atom of the lower set a parent of an atom of the upper set, concatenate
to a splitting of the union.  This is the step the printed proof performs after
constructing `M_high` and `M_low`. -/
noncomputable def glue (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {low high : Finset M.Atom}
    {p q : ℕ} (slow : M.TreeSplitting hbond low p)
    (shigh : M.TreeSplitting hbond high q) (hdisj : Disjoint low high)
    (hcross : ∀ a ∈ low, ∀ b ∈ high, ¬ M.Parent a b) :
    M.TreeSplitting hbond (low ∪ high) (p + q + 1) where
  index := fun a => if a ∈ low then slow.index a else shigh.index a + (p + 1)
  index_pos := by
    intro a ha
    by_cases hlow : a ∈ low
    · rw [ite_eq_left hlow]
      exact slow.index_pos a hlow
    · rw [ite_eq_right hlow]
      omega
  index_le := by
    intro a ha
    by_cases hlow : a ∈ low
    · rw [ite_eq_left hlow]
      have := slow.index_le a hlow
      omega
    · rw [ite_eq_right hlow]
      have hhigh : a ∈ high := by
        rcases Finset.mem_union.mp ha with hcase | hcase
        · exact absurd hcase hlow
        · exact hcase
      have := shigh.index_le a hhigh
      omega
  forest := by
    intro k hk hk'
    by_cases hsplit : k ≤ p + 1
    · rw [fcn_glue_fiber_low shigh.index_pos hsplit]
      exact slow.forest k hk hsplit
    · rw [fcn_glue_fiber_high hdisj slow.index_le hsplit]
      exact shigh.forest (k - (p + 1)) (by omega) (by omega)
  fibers_connected := by
    intro k
    by_cases hsplit : k ≤ p + 1
    · rw [fcn_glue_fiber_low shigh.index_pos hsplit]
      exact slow.fibers_connected k
    · rw [fcn_glue_fiber_high hdisj slow.index_le hsplit]
      exact shigh.fibers_connected (k - (p + 1))
  no_parent_upward := by
    intro a ha b hb hparent hlt
    by_cases hlowa : a ∈ low
    · by_cases hlowb : b ∈ low
      · rw [ite_eq_left hlowa, ite_eq_left hlowb] at hlt
        exact slow.no_parent_upward a hlowa b hlowb hparent hlt
      · have hhighb : b ∈ high := by
          rcases Finset.mem_union.mp hb with hcase | hcase
          · exact absurd hcase hlowb
          · exact hcase
        exact hcross a hlowa b hhighb hparent
    · have hhigha : a ∈ high := by
        rcases Finset.mem_union.mp ha with hcase | hcase
        · exact absurd hcase hlowa
        · exact hcase
      by_cases hlowb : b ∈ low
      · rw [ite_eq_left hlowb, ite_eq_right hlowa] at hlt
        have := slow.index_le b hlowb
        have := shigh.index_pos a hhigha
        omega
      · have hhighb : b ∈ high := by
          rcases Finset.mem_union.mp hb with hcase | hcase
          · exact absurd hcase hlowb
          · exact hcase
        rw [ite_eq_right hlowa, ite_eq_right hlowb] at hlt
        exact shigh.no_parent_upward a hhigha b hhighb hparent (by omega)

/-- Lemma 12.7's subsets are pairwise disjoint. -/
theorem disjoint_fibers {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {A : Finset M.Atom} {gamma : ℕ}
    (s : M.TreeSplitting hbond A gamma) {k k' : ℕ} (hne : k ≠ k') :
    Disjoint (A.filter fun a => s.index a = k)
      (A.filter fun a => s.index a = k') := by
  refine Finset.disjoint_left.mpr ?_
  intro a ha ha'
  rw [Finset.mem_filter] at ha ha'
  exact hne (ha.2.symm.trans ha'.2)

/-- Lemma 12.7's subsets cover the selected atom set. -/
theorem biUnion_fibers {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {A : Finset M.Atom} {gamma : ℕ}
    (s : M.TreeSplitting hbond A gamma) :
    ((Finset.range (gamma + 2)).biUnion fun k =>
      A.filter fun a => s.index a = k) = A := by
  ext a
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨_, _, hmem⟩
    exact (Finset.mem_filter.mp hmem).1
  · intro ha
    refine ⟨s.index a, ?_, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    rw [Finset.mem_range]
    have := s.index_le a ha
    omega

/-- **Lemma 12.7(ii)** in terms of the subsets themselves: "if `k < k'` then no
atom in `M^(k)` can be parent of any atom in `M^(k')`". -/
theorem not_parent_of_index_lt {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {A : Finset M.Atom} {gamma : ℕ}
    (s : M.TreeSplitting hbond A gamma) {k k' : ℕ} (hlt : k < k')
    {a b : M.Atom} (ha : a ∈ A.filter fun x => s.index x = k)
    (hb : b ∈ A.filter fun x => s.index x = k') : ¬ M.Parent a b := by
  rw [Finset.mem_filter] at ha hb
  intro hparent
  refine s.no_parent_upward a ha.1 b hb.1 hparent ?_
  rw [ha.2, hb.2]
  exact hlt

/-- **Lemma 12.7(i)**, printed page 136, verbatim: "each `M^(k)` is a tree".
The `forest` field gives circuit rank zero and `fibers_connected` gives
connectedness, and a connected set of circuit rank zero is a tree. -/
theorem fcn_isTreeIn_fiber {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {A : Finset M.Atom} {gamma : ℕ}
    (s : M.TreeSplitting hbond A gamma) {k : ℕ} (hk : 1 ≤ k)
    (hk' : k ≤ gamma + 1) :
    M.fcnIsTreeIn hbond (A.filter fun a => s.index a = k) :=
  ⟨s.forest k hk hk', s.fibers_connected k⟩

/-- Outside the printed range `1 <= k <= gamma + 1` a fiber is empty, so every
fiber whatsoever is connected; this is the unrestricted reading of the
`fibers_connected` field. -/
theorem fcn_isConnectedIn_fiber {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {A : Finset M.Atom} {gamma : ℕ}
    (s : M.TreeSplitting hbond A gamma) (k : ℕ) :
    M.fcnIsConnectedIn (A.filter fun a => s.index a = k) :=
  s.fibers_connected k

end TreeSplitting


/-! ## Definition 12.4: primitive pairs, and the fragments of Lemma 12.6 -/

/-- One step of Definition 12.4's chain: an ov-child that is a C-atom. -/
def OvCStep (M : RawIncidence) (parent child : M.Atom) : Prop :=
  M.OvParent parent child ∧ M.atomKind child = .C

/-- Definition 12.4's chain condition, printed page 132, verbatim:

> "there do not exist C-atoms `qj` (`1 <= j <= r`) with `r >= 1`, such that
> `qj+1` is ov-child of `qj` for each `j` with `q0 = n` and `qr+1 = n'`."

`HasCOvChain n n'` is the existence statement that is negated there: at least
one C-atom `q1`, a chain of ov-child steps through C-atoms reaching `qr`, and a
final ov-child step from `qr` to `n'`. -/
def HasCOvChain (M : RawIncidence) (n n' : M.Atom) : Prop :=
  ∃ q : M.Atom, Relation.TransGen M.OvCStep n q ∧ M.OvParent q n'

/-- **Definition 12.4**, printed page 132, verbatim:

> "We also define an atom pair `{n, n'}` in `M` to be primitive, if they are in
> the same layer (`l[n] = l[n']`), `n` is ov-parent of `n'`, and there do not
> exist C-atoms `qj` (`1 <= j <= r`) with `r >= 1`, such that `qj+1` is
> ov-child of `qj` for each `j` with `q0 = n` and `qr+1 = n'`."

Only the primitivity half of Definition 12.4 is formalized here; the strong
degeneracy half needs the geometric restrictions (iii) and the `{33A}` cut of
clause (ii), which are not used by Lemma 12.7 or Definition 12.8. -/
def IsPrimitivePair (M : RawIncidence) (data : LayerData M) (n n' : M.Atom) :
    Prop :=
  data.atomLayer n = data.atomLayer n' ∧ M.OvParent n n' ∧ ¬ M.HasCOvChain n n'

/-- A primitive pair has no chain of C-atoms, by definition. -/
theorem not_hasCOvChain_of_isPrimitivePair {M : RawIncidence}
    {data : LayerData M} {n n' : M.Atom} (h : M.IsPrimitivePair data n n') :
    ¬ M.HasCOvChain n n' :=
  h.2.2

/-- Definition 12.4's clause "they are in the same layer (`l[n] = l[n']`)",
transported to the layer index that Definition 9.4(3b) reads.

`IsPrimitivePair` states the clause with `LayerData.atomLayer`, while
Definition 9.4(3b) states its layer alternative with `SplittingData.layer`;
`LayerData.SplittingLayerCompatible` is what says these are the same printed
`l[n]`, and without it the two clauses are about unrelated functions. -/
theorem splittingLayer_eq_of_isPrimitivePair {M : RawIncidence}
    {data : LayerData M} {d : ℕ} {D : M.SplittingData d}
    (hcompat : data.SplittingLayerCompatible D) {n n' : M.Atom}
    (h : M.IsPrimitivePair data n n') : D.layer n = D.layer n' :=
  hcompat.layer_eq h.1

/-- The first step of the proof of Lemma 12.6: a non-primitive pair supplies a
C-atom `q1` that is an ov-child of `n`. -/
theorem exists_cOvChild_of_hasCOvChain {M : RawIncidence} {n n' : M.Atom}
    (h : M.HasCOvChain n n') :
    ∃ q : M.Atom, M.OvParent n q ∧ M.atomKind q = .C := by
  obtain ⟨q, hchain, _⟩ := h
  obtain ⟨q₁, hstep, _⟩ := Relation.TransGen.head'_iff.mp hchain
  exact ⟨q₁, hstep.1, hstep.2⟩

/-- The first step of the proof of Lemma 12.6: a non-primitive pair supplies a
C-atom `qr` that is an ov-parent of `n'`. -/
theorem exists_cOvParent_of_hasCOvChain {M : RawIncidence} {n n' : M.Atom}
    (h : M.HasCOvChain n n') :
    ∃ q : M.Atom, M.OvParent q n' ∧ M.atomKind q = .C := by
  obtain ⟨q, hchain, hlast⟩ := h
  obtain ⟨_, _, hstep⟩ := Relation.TransGen.tail'_iff.mp hchain
  exact ⟨q, hlast, hstep.2⟩

/-- Every chain of ov-child steps descends in the strict atom order. -/
theorem precedes_of_transGen_ovCStep (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {n q : M.Atom}
    (h : Relation.TransGen M.OvCStep n q) : M.Precedes q n := by
  induction h with
  | single hstep => exact M.precedes_of_ovParent hpath hstep.1
  | tail _ hstep ih =>
      exact Relation.TransGen.trans ih (M.precedes_of_ovParent hpath hstep.1)

/-- The chain of Definition 12.4 forces `n'` to be a strict descendant of `n`.
This is the inequality `t_n >= t_r >= t_q1 >= ... >= t_qr+1 = t_n'` of the proof
of Lemma 12.6, at the level of the order of Definition 3.5(2). -/
theorem precedes_of_hasCOvChain (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {n n' : M.Atom} (h : M.HasCOvChain n n') :
    M.Precedes n' n := by
  obtain ⟨q, hchain, hlast⟩ := h
  exact Relation.TransGen.trans (M.precedes_of_transGen_ovCStep hpath hchain)
    (M.precedes_of_ovParent hpath hlast)

/-! ## The fixed end of a degree 3 atom of a cut piece -/

/-- A degree 3 atom of a cut piece carries exactly one fixed end, so the ends
`(e1, e7)` named by Definition 9.4(3b) exist for every `{33}` molecule. -/
theorem exists_pieceFixedEndAt_of_degree_three_refined (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (S A : Finset M.Atom) (n : M.Atom) (h : M.pieceDegree S A n = 3) :
    ∃ p : M.Port, M.PieceFixedEndAt S A n p := by
  have hsum :=
    M.pieceDegree_add_card_fixedPiecePortsAt htop hbottom S A n
  rw [h] at hsum
  have hcard : (M.fixedPiecePortsAt S A n).card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  refine ⟨p, ?_⟩
  have hmem : p ∈ M.fixedPiecePortsAt S A n := by
    rw [hp]
    exact Finset.mem_singleton_self p
  rw [M.mem_fixedPiecePortsAt] at hmem
  exact hmem

/-! ## The two immediate cases of Lemma 12.6 -/

/-- **Lemma 12.6**, case (i), printed page 135.  The printed proof splits on
`|t_n - t_n'| >= e^v` and says:

> "In case (i) the `{n, n'}` is already good by Definition 9.4".

This is Definition 9.4(3b)'s third alternative, so it holds for every `{33A}`
molecule, whether or not the pair is primitive. -/
theorem goodThirtyThreeA_of_time_gap (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} (D : M.SplittingData d)
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hdeg : M.pieceDegree S A n = 3) (hdeg' : M.pieceDegree S A n' = 3)
    (htime : D.epsUpsilon ≤ |D.t n - D.t n'|) :
    M.GoodThirtyThreeA S A D := by
  obtain ⟨p₁, hp₁⟩ :=
    M.exists_pieceFixedEndAt_of_degree_three_refined htop hbottom S A n hdeg
  obtain ⟨p₇, hp₇⟩ :=
    M.exists_pieceFixedEndAt_of_degree_three_refined htop hbottom S A n' hdeg'
  exact ⟨h33A, n, n', hne, hA, p₁, p₇, hp₁, hp₇,
    Or.inr (Or.inr (Or.inl htime))⟩

/-- **Lemma 12.6**, the opening remark, printed page 135, verbatim:

> "Note that `n` and `n'` must belong to the same (original) layer `M_l'`
> (otherwise `{n, n'}` is good by Definition 9.4)".

This is Definition 9.4(3b)'s fourth alternative `l[n1] != l[n2]`, read with
the layer index `SplittingData.layer` that Definition 9.4 carries.  The version
stated with the layering `LayerData.atomLayer` of Definition 12.4 and
Definition 12.8 is `goodThirtyThreeA_of_atomLayer_ne` below, which needs the
compatibility of the two layer functions. -/
theorem goodThirtyThreeA_of_layer_ne (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} (D : M.SplittingData d)
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hdeg : M.pieceDegree S A n = 3) (hdeg' : M.pieceDegree S A n' = 3)
    (hlayer : D.layer n ≠ D.layer n') :
    M.GoodThirtyThreeA S A D := by
  obtain ⟨p₁, hp₁⟩ :=
    M.exists_pieceFixedEndAt_of_degree_three_refined htop hbottom S A n hdeg
  obtain ⟨p₇, hp₇⟩ :=
    M.exists_pieceFixedEndAt_of_degree_three_refined htop hbottom S A n' hdeg'
  exact ⟨h33A, n, n', hne, hA, p₁, p₇, hp₁, hp₇,
    Or.inr (Or.inr (Or.inr hlayer))⟩

/-- **Lemma 12.6**, the opening move, printed page 135, verbatim:

> "Note that `n` and `n'` must belong to the same (original) layer `M_l'`
> (otherwise `{n, n'}` is good by Definition 9.4)".

Here "the same (original) layer" is the layering `LayerData.atomLayer` that
Definition 12.4 and Definition 12.8 use, while Definition 9.4(3b) states its
layer alternative with `SplittingData.layer`.  The two are the paper's single
`l[n]`, but in this development they are separate functions, so the printed
step needs the compatibility hypothesis `data.SplittingLayerCompatible D`.
That hypothesis is not derivable here and is not discharged anywhere in this
repository; it is exactly the statement that both records read one `l[n]`.

Only this opening move is proved.  The rest of Lemma 12.6 -- the splitting
into two sub-cases and the cut of `{n, n'}` into a good `{3}` and a normal
`{2}` molecule -- quantifies over cutting sequences and is not formalized. -/
theorem goodThirtyThreeA_of_atomLayer_ne (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} {data : LayerData M}
    (D : M.SplittingData d) (hcompat : data.SplittingLayerCompatible D)
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hdeg : M.pieceDegree S A n = 3) (hdeg' : M.pieceDegree S A n' = 3)
    (hlayer : data.atomLayer n ≠ data.atomLayer n') :
    M.GoodThirtyThreeA S A D :=
  M.goodThirtyThreeA_of_layer_ne htop hbottom D h33A hne hA hdeg hdeg'
    (hcompat.layer_ne hlayer)

/-! ## Proposition 12.10: the splitting hypotheses and their closure -/

/-- The hypotheses of **Proposition 12.10**, printed page 139, verbatim:

> "Suppose `M` is a full molecule divided into two subsets `MU` and `MD`, such
> that (i) `MU` is a forest, and (ii) no atom in `MD` is parent of atom in `MU`.
> Define `#comp(M)` to be the number of components of `M`, and define
> `#cyc.comp(MD)` to be the number of components of `MD` that contains a cycle
> within this component.  Then, see Figure 48, after applying the algorithm UP,
> we have that `#{33B} = #{44} = 0`, and
>   `#{4} <= #comp(M)`,    and    `#{33A} >= #cyc.comp(MD) / 4`."

The conclusion is NOT formalized.  It quantifies over the elementary molecules
produced by an execution of UP and rests on Proposition 12.2 and on a cycle
extraction argument ("choose a cycle `theta` within `A` ... let `n` be the one
among these endpoints that is cut after all the other endpoints"), neither of
which is available here.  What this structure records are the two printed
hypotheses, plus the fullness of `M`; `#comp(M)` is Definition 3.13's
`bondComponentNumber` of the whole atom set and `#cyc.comp(MD)` is
`cyclicComponentNumber` above. -/
structure UpDownSplit (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (up down : Finset M.Atom) : Prop where
  /-- "`M` is a full molecule". -/
  full : M.IsFull
  /-- "`M` divided into two subsets `MU` and `MD`": the two subsets cover. -/
  cover : up ∪ down = M.atomFinset
  /-- "`M` divided into two subsets `MU` and `MD`": the two subsets are
  disjoint. -/
  disjoint : Disjoint up down
  /-- Hypothesis (i): "`MU` is a forest". -/
  upIsForest : M.IsForestIn hbond up
  /-- Hypothesis (ii): "no atom in `MD` is parent of atom in `MU`". -/
  no_down_parent : ∀ a ∈ down, ∀ b ∈ up, ¬ M.Parent a b

namespace UpDownSplit

variable {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}

/-- Every atom lies in one of the two subsets. -/
theorem mem_up_or_mem_down (h : M.UpDownSplit hbond up down) (a : M.Atom) :
    a ∈ up ∨ a ∈ down := by
  have hmem : a ∈ up ∪ down := by
    rw [h.cover]
    exact M.mem_atomFinset a
  exact Finset.mem_union.mp hmem

/-- An atom of `MD` is not an atom of `MU`. -/
theorem not_mem_up_of_mem_down (h : M.UpDownSplit hbond up down) {a : M.Atom}
    (ha : a ∈ down) : a ∉ up := fun hup =>
  (Finset.disjoint_left.mp h.disjoint hup) ha

/-- Hypothesis (ii) says exactly that `MU` is closed under taking parents. -/
theorem parent_mem_up (h : M.UpDownSplit hbond up down) {a b : M.Atom}
    (hb : b ∈ up) (hparent : M.Parent a b) : a ∈ up := by
  rcases h.mem_up_or_mem_down a with hup | hdown
  · exact hup
  · exact absurd hparent (h.no_down_parent a hdown b hb)

/-- `MU` is closed under the strict ancestor order of Definition 3.5(2). -/
theorem mem_up_of_precedes (h : M.UpDownSplit hbond up down) {a b : M.Atom}
    (hprec : M.Precedes a b) : a ∈ up → b ∈ up := by
  induction hprec with
  | single hstep => exact fun ha => h.parent_mem_up ha hstep
  | tail _ hstep ih => exact fun ha => ih (h.parent_mem_up ha hstep)

/-- Dually, `MD` is closed under the strict descendant order: this is the form
of hypothesis (ii) that the proof of Proposition 12.10 uses when it argues that
the ov-neighbour `p` of an atom `n` of a component of `MD` is either in that
component or in `MU`. -/
theorem mem_down_of_precedes (h : M.UpDownSplit hbond up down) {a b : M.Atom}
    (hb : b ∈ down) (hprec : M.Precedes a b) : a ∈ down := by
  rcases h.mem_up_or_mem_down a with hup | hdown
  · exact absurd (h.mem_up_of_precedes hprec hup) (h.not_mem_up_of_mem_down hb)
  · exact hdown

/-- `MU` carries no cycle, by hypothesis (i). -/
theorem not_isCyclic_up (h : M.UpDownSplit hbond up down) :
    ¬ M.IsCyclic hbond up :=
  M.not_isCyclic_of_isForestIn h.upIsForest

end UpDownSplit


end RawIncidence


namespace LayerData

variable {M : RawIncidence}

/-! ## Definition 12.8: layer refining -/

/-- **Definition 12.8 (Layer refining)**, printed page 137, verbatim:

> "Let `M` be a molecule formed by layers `M_l'`, as in Proposition 10.4.  We
> define the following operation of layer refining to turn `M_l'` into a new
> layered molecule `M~_l'`.  Here the atoms and edges of `M~_l'` are the same as
> `M_l'` except some O-atoms being deleted as in Definition 8.1 (for
> convenience, we will not distinguish between `M_l'` and `M~_l'` below), but
> the layering of the atoms are different: the atoms in `M~_l'` are divided into
> at most `Gamma + 2` disjoint subsets, each of them indicated by a refined
> layer number.  We will call these thin layers.  The layer refining process is
> defined as follows:
>   (1) Recall all the clusters (i.e. C-molecules) in `M_l'`.  We repeatedly
>       delete O-atoms in `M_l'`, as long as each deletion disconnects two
>       cyclic clusters `Qj` (i.e. these two clusters belong to different
>       components after deletion), until no more O-atoms can be deleted.  For
>       each connected component of `M_l'` that does not contain a cyclic
>       cluster, we assign thin layer `(l', 0)` to all its atoms; note that with
>       this definition, the thin layer `(l', 0)` plays a special role different
>       from those thin layers `(l', k)` for `k >= 1`.
>   (2) Apply Lemma 12.7 to each component `Q` of `M_l'` that contains a cyclic
>       cluster (we are guaranteed to have `rho(Q) <= Gamma`, which will be
>       proved in Proposition 12.9 below), to divide it into `Qk`, where
>       `1 <= k <= Gamma + 1`.  Then, for each atom in `M_l'`, assign it thin
>       layer `(l', k)` if it belongs to `Qk` for some component `Q`.
> The thin layers defined above are linearly ordered by lexicographic ordering
> (where we first compare `l'` and then compare `k`); if layer `l'` is not
> refined, we identify it with `(l', 0)`.  Note that the original layer `l'`
> precisely contains all the thin layers `(l', k)`.  For any `z` and `x`, we
> define `M~_z` to be the set of atoms with thin layer `z`; the associated
> notions `M~_(z:x)`, `M~_[z:x]` etc. are defined similarly."

This structure is the OUTPUT of the refining process: the set of O-atoms
deleted in clause (1), and the refined layer number of clause (2).  The
requirements the process guarantees are in `Refinement.WellFormed` below.

The refining process itself is not run here.  Two inputs it needs are missing
from this development: the cluster decomposition of a layer (Definition 3.11),
so that "component containing a cyclic cluster" is stated below as "cyclic
component", which agrees with the printed notion under Proposition 10.4(3);
and the existence half of Lemma 12.7, which supplies the index of clause (2). -/
structure Refinement (data : LayerData M) where
  /-- The O-atoms deleted in Definition 12.8(1). -/
  deleted : Finset M.Atom
  /-- The refined layer number `k` of Definition 12.8(2), with the special
  value `0` of Definition 12.8(1). -/
  index : M.Atom → ℕ

namespace Refinement

variable {data : LayerData M}

/-- The atoms surviving the deletions of Definition 12.8(1). -/
def survivors (R : data.Refinement) : Finset M.Atom :=
  M.atomFinset \ R.deleted

/-- An atom survives Definition 12.8(1) when it was not deleted. -/
@[simp] theorem mem_survivors (R : data.Refinement) (a : M.Atom) :
    a ∈ R.survivors ↔ a ∉ R.deleted := by
  simp [survivors]

/-- The thin layer `(l'[a], k[a])` of an atom. -/
def thinLayer (R : data.Refinement) (a : M.Atom) : ThinLayer data.bounds :=
  ⟨data.atomLayer a, R.index a⟩

/-- The first component of a thin layer is the original layer. -/
@[simp] theorem thinLayer_layer (R : data.Refinement) (a : M.Atom) :
    (R.thinLayer a).layer = data.atomLayer a := rfl

/-- The second component of a thin layer is the refined index. -/
@[simp] theorem thinLayer_index (R : data.Refinement) (a : M.Atom) :
    (R.thinLayer a).index = R.index a := rfl

/-- The surviving atoms of one original layer `M_l'`. -/
def survivingLayer (R : data.Refinement) (layer : AtomLayer data.bounds) :
    Finset M.Atom :=
  R.survivors.filter fun a => data.atomLayer a = layer

/-- Membership in the surviving part of one original layer. -/
@[simp] theorem mem_survivingLayer (R : data.Refinement)
    (layer : AtomLayer data.bounds) (a : M.Atom) :
    a ∈ R.survivingLayer layer ↔
      a ∉ R.deleted ∧ data.atomLayer a = layer := by
  simp [survivingLayer]

/-- Definition 12.8's set `M~_z` of atoms with thin layer `z`. -/
def atomsAtThin (R : data.Refinement) (zeta : ThinLayer data.bounds) :
    Finset M.Atom :=
  R.survivors.filter fun a => R.thinLayer a = zeta

/-- Definition 10.3 and Definition 12.8: the closed thin layer interval
`M~_[z:x]`. -/
def atomsThinIcc (R : data.Refinement) (zeta xi : ThinLayer data.bounds) :
    Finset M.Atom :=
  R.survivors.filter fun a => zeta.Le (R.thinLayer a) ∧ (R.thinLayer a).Le xi

/-- Definition 10.3 and Definition 12.8: the open thin layer interval
`M~_(z:x)`. -/
def atomsThinIoo (R : data.Refinement) (zeta xi : ThinLayer data.bounds) :
    Finset M.Atom :=
  R.survivors.filter fun a => zeta.Lt (R.thinLayer a) ∧ (R.thinLayer a).Lt xi

/-- Definition 10.3 and Definition 12.8: the lower thin layer interval
`M~_<z`. -/
def atomsThinIio (R : data.Refinement) (xi : ThinLayer data.bounds) :
    Finset M.Atom :=
  R.survivors.filter fun a => (R.thinLayer a).Lt xi

/-- Definition 10.3 and Definition 12.8: the upper thin layer interval
`M~_>z`. -/
def atomsThinIoi (R : data.Refinement) (zeta : ThinLayer data.bounds) :
    Finset M.Atom :=
  R.survivors.filter fun a => zeta.Lt (R.thinLayer a)

/-- Membership in the thin layer set `M~_z`. -/
@[simp] theorem mem_atomsAtThin (R : data.Refinement)
    (zeta : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ R.atomsAtThin zeta ↔ a ∉ R.deleted ∧ R.thinLayer a = zeta := by
  simp [atomsAtThin]

/-- Membership in the closed thin layer interval `M~_[z:x]`. -/
@[simp] theorem mem_atomsThinIcc (R : data.Refinement)
    (zeta xi : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ R.atomsThinIcc zeta xi ↔
      a ∉ R.deleted ∧ zeta.Le (R.thinLayer a) ∧ (R.thinLayer a).Le xi := by
  simp [atomsThinIcc]

/-- Membership in the open thin layer interval `M~_(z:x)`. -/
@[simp] theorem mem_atomsThinIoo (R : data.Refinement)
    (zeta xi : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ R.atomsThinIoo zeta xi ↔
      a ∉ R.deleted ∧ zeta.Lt (R.thinLayer a) ∧ (R.thinLayer a).Lt xi := by
  simp [atomsThinIoo]

/-- Membership in the lower thin layer interval `M~_<z`. -/
@[simp] theorem mem_atomsThinIio (R : data.Refinement)
    (xi : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ R.atomsThinIio xi ↔ a ∉ R.deleted ∧ (R.thinLayer a).Lt xi := by
  simp [atomsThinIio]

/-- Membership in the upper thin layer interval `M~_>z`. -/
@[simp] theorem mem_atomsThinIoi (R : data.Refinement)
    (zeta : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ R.atomsThinIoi zeta ↔ a ∉ R.deleted ∧ zeta.Lt (R.thinLayer a) := by
  simp [atomsThinIoi]

/-- A thin layer sits inside every closed thin layer interval containing it. -/
theorem atomsAtThin_subset_atomsThinIcc (R : data.Refinement)
    {zeta xi eta : ThinLayer data.bounds} (hlo : zeta.Le eta)
    (hhi : eta.Le xi) : R.atomsAtThin eta ⊆ R.atomsThinIcc zeta xi := by
  intro a ha
  rw [R.mem_atomsAtThin] at ha
  rw [R.mem_atomsThinIcc, ha.2]
  exact ⟨ha.1, hlo, hhi⟩

/-- The open thin layer interval is contained in the closed one. -/
theorem atomsThinIoo_subset_atomsThinIcc (R : data.Refinement)
    (zeta xi : ThinLayer data.bounds) :
    R.atomsThinIoo zeta xi ⊆ R.atomsThinIcc zeta xi := by
  intro a ha
  rw [R.mem_atomsThinIoo] at ha
  rw [R.mem_atomsThinIcc]
  exact ⟨ha.1, ThinLayer.le_of_lt ha.2.1, ThinLayer.le_of_lt ha.2.2⟩

/-- Closed thin layer intervals grow with their endpoints. -/
theorem atomsThinIcc_subset_atomsThinIcc (R : data.Refinement)
    {zeta xi zeta' xi' : ThinLayer data.bounds} (hlo : zeta'.Le zeta)
    (hhi : xi.Le xi') :
    R.atomsThinIcc zeta xi ⊆ R.atomsThinIcc zeta' xi' := by
  intro a ha
  rw [R.mem_atomsThinIcc] at ha ⊢
  exact ⟨ha.1, ThinLayer.le_trans hlo ha.2.1, ThinLayer.le_trans ha.2.2 hhi⟩

/-- Lower thin layer intervals grow with their endpoint. -/
theorem atomsThinIio_subset_atomsThinIio (R : data.Refinement)
    {xi xi' : ThinLayer data.bounds} (h : xi.Le xi') :
    R.atomsThinIio xi ⊆ R.atomsThinIio xi' := by
  intro a ha
  rw [R.mem_atomsThinIio] at ha ⊢
  exact ⟨ha.1, ThinLayer.lt_of_lt_of_le ha.2 h⟩

/-- The thin layer interval `M~_<z` is disjoint from `M~_[z:x]`. -/
theorem disjoint_atomsThinIio_atomsThinIcc (R : data.Refinement)
    (zeta xi : ThinLayer data.bounds) :
    Disjoint (R.atomsThinIio zeta) (R.atomsThinIcc zeta xi) := by
  refine Finset.disjoint_left.mpr ?_
  intro a hlow hhigh
  rw [R.mem_atomsThinIio] at hlow
  rw [R.mem_atomsThinIcc] at hhigh
  exact ThinLayer.lt_irrefl (R.thinLayer a)
    (ThinLayer.lt_of_lt_of_le hlow.2 hhigh.2.1)

/-- A thin layer is contained in the surviving part of its original layer. -/
theorem atomsAtThin_subset_survivingLayer (R : data.Refinement)
    (zeta : ThinLayer data.bounds) :
    R.atomsAtThin zeta ⊆ R.survivingLayer zeta.layer := by
  intro a ha
  rw [R.mem_atomsAtThin] at ha
  rw [R.mem_survivingLayer]
  refine ⟨ha.1, ?_⟩
  rw [← ha.2]
  rfl

/-- Definition 12.8: "the original layer `l'` precisely contains all the thin
layers `(l', k)`". -/
theorem mem_survivingLayer_iff_exists_index (R : data.Refinement)
    (layer : AtomLayer data.bounds) (a : M.Atom) :
    a ∈ R.survivingLayer layer ↔ ∃ k : ℕ, a ∈ R.atomsAtThin ⟨layer, k⟩ := by
  rw [R.mem_survivingLayer]
  constructor
  · rintro ⟨hdel, hlayer⟩
    refine ⟨R.index a, ?_⟩
    rw [R.mem_atomsAtThin]
    refine ⟨hdel, ?_⟩
    rw [ThinLayer.ext_iff']
    exact ⟨congrArg Subtype.val hlayer, rfl⟩
  · rintro ⟨k, hk⟩
    rw [R.mem_atomsAtThin, ThinLayer.ext_iff'] at hk
    exact ⟨hk.1, Subtype.ext hk.2.1⟩

/-- Definition 12.8's convention, used in the proof of Proposition 12.9(8):
"`M_[1:l']` is just `M~_<(l'+1,0)` after the refinement".  A thin layer with
index `0` cuts the surviving atoms exactly at the original layer boundary. -/
theorem atomsThinIio_of_index_eq_zero (R : data.Refinement)
    {xi : ThinLayer data.bounds} (hxi : xi.index = 0) :
    R.atomsThinIio xi = R.survivors ∩ data.atomsIio xi.layer.1 := by
  ext a
  rw [R.mem_atomsThinIio, Finset.mem_inter, R.mem_survivors,
    data.mem_atomsIio]
  constructor
  · rintro ⟨hdel, hlt⟩
    refine ⟨hdel, ?_⟩
    rcases hlt with hcase | ⟨_, hcase⟩
    · exact hcase
    · rw [hxi] at hcase
      exact absurd hcase (Nat.not_lt_zero _)
  · rintro ⟨hdel, hlt⟩
    exact ⟨hdel, Or.inl hlt⟩

/-! ## Proposition 12.9

**Proposition 12.9**, printed pages 137-138, verbatim:

> "If we perform the layer refining for `l'` as in Definition 12.8, then
>   (1) The number of O-atoms deleted in the process is at most
>       `R_l' := rho(M_l')`.
>   (2) After deleting the O-atoms, each component `Q` of `M_l'` that contains a
>       cyclic cluster satisfies `rho(Q) <= Gamma`, in particular Lemma 12.7 is
>       applicable in Definition 12.8.
>   (3) Each `M~_(l',k)` (where `1 <= k <= Gamma + 1`) is a forest, and has most
>       `R_l'` connected components.
>   (4) `M~_(l',0)` is a forest, and the number of components of `M~_(l',0)` is
>       not more than the number of components of `M_l'` before refining.
> Now consider the result of refining any set of layers in `M`, which we still
> denote by `M` for convenience.  Then we have the followings
>   (5) For `z < x`, no atom in `M~_z` can be parent of any atom in `M~_x`.
>   (6) Each connected component of `M~_(l',0)` (where `l' <= l`) must intersect
>       some particle line `p` in `r(M_l')`.
>   (7) With at most `2 R_l'` exceptions, for each particle line `p` in
>       `p(M_l')`, either `p` intersects a component of `M~_(l',0)`, or it
>       intersects a component of `M~_(l',k)` for some `1 <= k <= Gamma + 1`, or
>       `p` is in `r(M_l')`.
>   (8) Recall `R = sum over l' of R_l'`.  For each `l' < l`, with at most `2R`
>       exceptions, each particle line `p` in `r(M_l')` either forms an initial
>       link within `M~_<(l'+1,0)`, or is connected to a cycle or another
>       particle line `p'` in `r(M_l')` via the subset `M~_<(l'+1,0)`."

Clauses (1), (2), the component counts of (3) and (4), and clauses (6)-(8) are
NOT formalized: (1) and (2) are statements about the deletion process of
Definition 12.8(1), which this development cannot run without the cluster
decomposition of Definition 3.11 and the cycle theory behind Proposition
10.4(3); the component counts of (3) and (4) need the same input; (6)-(8) are
statements about particle lines `p(M_l')` and `r(M_l')` and about initial
links, and rest on Proposition 10.4(5)-(7) and (9), which are not available
here.  The forest halves of (3) and (4) are requirements of the refining
process, recorded in `WellFormed.forest` below; clause (5) is proved. -/

/-- The requirements that the refining process of Definition 12.8 is claimed
to guarantee, ASSUMED here rather than proved.

This module takes `Refinement.WellFormed` as a hypothesis; it does not construct the printed refining execution. The finite ambient-model witnesses in `LegalRefinement` and `RefinementLimitation` do not identify the actual printed refined molecule.

`deleted_isOverlap` is "some O-atoms being deleted"; `index_le` is "divided
into at most `Gamma + 2` disjoint subsets"; `index_eq_zero_iff` is clause (1)'s
assignment of the special thin layer `(l', 0)` to exactly the components
without a cyclic cluster, read through "cyclic component" as explained in
`Refinement`; `forest` is the forest half of Proposition 12.9(3)-(4), which
clause (2) obtains from Lemma 12.7; and `parent_index_le` is Lemma 12.7(ii)
for the index inside one original layer. -/
structure WellFormed (R : data.Refinement)
    (hbond : M.BondOrientationWellFormed) (gamma : ℕ) : Prop where
  /-- Definition 12.8 deletes only O-atoms. -/
  deleted_isOverlap : ∀ a ∈ R.deleted, M.atomKind a = .O
  /-- At most `gamma + 2` thin layers are used inside one original layer. -/
  index_le : ∀ a : M.Atom, R.index a ≤ gamma + 1
  /-- Definition 12.8(1)-(2): the index vanishes exactly on the components
  that carry no cycle. -/
  index_eq_zero_iff : ∀ (layer : AtomLayer data.bounds) (a : M.Atom)
    (ha : a ∈ R.survivingLayer layer), R.index a = 0 ↔
      ¬ M.IsCyclic hbond
        (M.componentOfAtomIn (R.survivingLayer layer) ⟨a, ha⟩)
  /-- The forest half of Proposition 12.9(3)-(4), assumed outright. -/
  forest : ∀ zeta : ThinLayer data.bounds,
    M.IsForestIn hbond (R.atomsAtThin zeta)
  /-- Lemma 12.7(ii) inside one original layer, assumed outright. -/
  parent_index_le : ∀ a ∈ R.survivors, ∀ b ∈ R.survivors, M.Parent a b →
    data.atomLayer a = data.atomLayer b → R.index b ≤ R.index a

namespace WellFormed

variable {R : data.Refinement} {hbond : M.BondOrientationWellFormed}
variable {gamma : ℕ}

/-- The **assumed** forest requirement, restated: a refinement that satisfies
`WellFormed` has every thin layer a forest.

This is NOT a proof of the forest half of Proposition 12.9(3)-(4).  It is the
projection of the hypothesis field `WellFormed.forest`, which literally asserts
that conclusion; the printed proof derives it from the deletion process of
Definition 12.8(1) and from Lemma 12.7(i), neither of which is available here.
This module only consumes the hypothesis. Later ambient-model witnesses do not identify the printed refining execution. -/
theorem isForestIn_atomsAtThin (hwf : R.WellFormed hbond gamma)
    (zeta : ThinLayer data.bounds) :
    M.IsForestIn hbond (R.atomsAtThin zeta) :=
  hwf.forest zeta

/-- Definition 12.8(1): an atom of a component with no cycle gets the special
thin layer index `0`. -/
theorem index_eq_zero_of_not_isCyclic (hwf : R.WellFormed hbond gamma)
    {layer : AtomLayer data.bounds} {a : M.Atom}
    (ha : a ∈ R.survivingLayer layer)
    (hacyclic : ¬ M.IsCyclic hbond
      (M.componentOfAtomIn (R.survivingLayer layer) ⟨a, ha⟩)) :
    R.index a = 0 :=
  (hwf.index_eq_zero_iff layer a ha).mpr hacyclic

/-- Definition 12.8(2): an atom of a cyclic component gets a thin layer index
between `1` and `gamma + 1`. -/
theorem one_le_index_of_isCyclic (hwf : R.WellFormed hbond gamma)
    {layer : AtomLayer data.bounds} {a : M.Atom}
    (ha : a ∈ R.survivingLayer layer)
    (hcyclic : M.IsCyclic hbond
      (M.componentOfAtomIn (R.survivingLayer layer) ⟨a, ha⟩)) :
    1 ≤ R.index a := by
  by_contra hzero
  have hindex : R.index a = 0 := by omega
  exact ((hwf.index_eq_zero_iff layer a ha).mp hindex) hcyclic

/-- Definition 12.8: "the original layer `l'` precisely contains all the thin
layers `(l', k)`", with the printed bound `k <= Gamma + 1` on the index. -/
theorem survivingLayer_eq_biUnion (hwf : R.WellFormed hbond gamma)
    (layer : AtomLayer data.bounds) :
    R.survivingLayer layer =
      (Finset.range (gamma + 2)).biUnion fun k => R.atomsAtThin ⟨layer, k⟩ := by
  ext a
  rw [Finset.mem_biUnion]
  constructor
  · intro ha
    refine ⟨R.index a, ?_, ?_⟩
    · rw [Finset.mem_range]
      have := hwf.index_le a
      omega
    · rw [R.mem_survivingLayer] at ha
      rw [R.mem_atomsAtThin, ThinLayer.ext_iff']
      exact ⟨ha.1, congrArg Subtype.val ha.2, rfl⟩
  · rintro ⟨k, _, hk⟩
    exact (R.mem_survivingLayer_iff_exists_index layer a).mpr ⟨k, hk⟩

/-- The thin layer of a child is at most the thin layer of its parent.  This is
the form in which Definition 12.8 combines Definition 3.1(5c) for the original
layers with Lemma 12.7(ii) for the refined index. -/
theorem thinLayer_le_of_parent (hwf : R.WellFormed hbond gamma)
    (hmono : data.ParentLayersMonotone) {a b : M.Atom}
    (ha : a ∈ R.survivors) (hb : b ∈ R.survivors) (hparent : M.Parent a b) :
    (R.thinLayer b).Le (R.thinLayer a) := by
  have hlayer := hmono hparent
  by_cases heq : (data.atomLayer b).1 = (data.atomLayer a).1
  · have hsame : data.atomLayer a = data.atomLayer b := (Subtype.ext heq).symm
    exact Or.inr ⟨heq, hwf.parent_index_le a ha b hb hparent hsame⟩
  · refine Or.inl ?_
    show (data.atomLayer b).1 < (data.atomLayer a).1
    omega

/-- The lexicographic reduction of **Proposition 12.9(5)** to its assumed
single-layer case.  Printed page 137, verbatim:

> "For `z < x`, no atom in `M~_z` can be parent of any atom in `M~_x`."

Only the reduction is proved here.  The printed proof is: "due to the
lexicographic ordering of thin layers, we only need to prove it for a single
layer `l'` ... But by definition, this follows from Lemma 12.7".  The single
original layer case is NOT proved: it is the hypothesis field
`WellFormed.parent_index_le`, which is Lemma 12.7(ii) assumed outright, and
Lemma 12.7 itself (the induction on the circuit rank) is not formalized in
this development.  What this theorem adds to that hypothesis is the passage
from one original layer to the lexicographic order on thin layers, using
Definition 3.1(5c) through `data.ParentLayersMonotone`.

Nothing in this repository constructs a `Refinement.WellFormed`, so this
statement is never available for a concrete refinement. -/
theorem not_parent_of_thinLayer_lt (hwf : R.WellFormed hbond gamma)
    (hmono : data.ParentLayersMonotone)
    {zeta xi : ThinLayer data.bounds} (hlt : zeta.Lt xi) {a b : M.Atom}
    (ha : a ∈ R.atomsAtThin zeta) (hb : b ∈ R.atomsAtThin xi) :
    ¬ M.Parent a b := by
  intro hparent
  rw [R.mem_atomsAtThin] at ha hb
  have hle := hwf.thinLayer_le_of_parent hmono
    ((R.mem_survivors a).mpr ha.1) ((R.mem_survivors b).mpr hb.1) hparent
  rw [ha.2, hb.2] at hle
  exact ((ThinLayer.not_lt_iff_le zeta xi).mpr hle) hlt

end WellFormed

end Refinement

end LayerData

end Boltzmann.Molecule
