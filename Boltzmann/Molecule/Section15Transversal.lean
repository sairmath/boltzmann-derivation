module

public import Boltzmann.Molecule.Recollision

/-!
# Section 15: actual transversal subsets and two-bond closure

Locked source: arXiv:2408.07818v3, printed pages 180–181, Definition 15.3
and the saturation assertion of Proposition 15.4 (3).

All sets below use the original `RawIncidence.Atom` carrier. The activation
test retains two distinct original bond identities, including parallel bonds.
No dynamics, collision estimate, or cutting conclusion is assumed here.
The closure lemmas hold without transversality; this does not assert the
remaining transversal, oriented-closure, or circuit-rank parts of Proposition
15.4.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Definition 15.3's actual decomposition of the complement of `A`.
The first forbidden parent relation includes both `A` and the upper part. -/
structure Section15TransversalWitness (M : RawIncidence) (A : Finset M.Atom) where
  plus : Finset M.Atom
  minus : Finset M.Atom
  disjoint : Disjoint plus minus
  cover : plus ∪ minus = Finset.univ \ A
  minus_not_parent : ∀ a ∈ minus, ∀ b ∈ A ∪ plus, ¬ M.Parent a b
  base_not_parent : ∀ a ∈ A, ∀ b ∈ plus, ¬ M.Parent a b

/-- Definition 15.3: an atom set is transversal precisely when it has a
decomposition with the two stated parent exclusions. -/
def Section15IsTransversal (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  Nonempty (M.Section15TransversalWitness A)

/-- An actual bond joins `n` to the selected atoms. Its identity is retained;
the other endpoint is allowed to agree with that of another parallel bond. -/
def Section15BondTo (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (n : M.Atom) (e : M.BondEdge) : Prop :=
  (h.parentAtom e = n ∧ h.childAtom e ∈ A) ∨
    (h.childAtom e = n ∧ h.parentAtom e ∈ A)

/-- The literal two-distinct-bond test in Definition 15.3. -/
def Section15TwoBondsTo (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (n : M.Atom) : Prop :=
  ∃ e f : M.BondEdge, e ≠ f ∧ M.Section15BondTo h A n e ∧
    M.Section15BondTo h A n f

/-- Definition 15.3's initial newly degree-two set `X₀(A)`. -/
def section15XZero (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun n => n ∉ A ∧ M.Section15TwoBondsTo h A n

/-- Definition 15.3's increasing stages `X_q(A)`, with stage zero as printed. -/
def section15XStage (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : ℕ → Finset M.Atom
  | 0 => M.section15XZero h A
  | q + 1 => Finset.univ.filter fun n => n ∉ A ∧
      (n ∈ M.section15XStage h A q ∨
        M.Section15TwoBondsTo h (M.section15XStage h A q ∪ A) n)

/-- The actual union `X(A) = ⋃ q, X_q(A)`, as a finite set of original atoms. -/
def section15X (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun n => ∃ q, n ∈ M.section15XStage h A q

/-- Two original bonds from `n` to its children in the given atom set.
The distinctness requirement concerns bonds, so multiplicity is preserved. -/
def Section15TwoChildrenIn (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (n : M.Atom) : Prop :=
  ∃ e f : M.BondEdge, e ≠ f ∧
    (h.parentAtom e = n ∧ h.childAtom e ∈ A) ∧
    (h.parentAtom f = n ∧ h.childAtom f ∈ A)

/-- Two original bonds into `n` from its parents in the given atom set. -/
def Section15TwoParentsIn (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (n : M.Atom) : Prop :=
  ∃ e f : M.BondEdge, e ≠ f ∧
    (h.childAtom e = n ∧ h.parentAtom e ∈ A) ∧
    (h.childAtom f = n ∧ h.parentAtom f ∈ A)

/-- Proposition 15.4 (2)'s actual initial upper closure `X₀⁺(A)`. -/
def section15XPlusZero (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun n => n ∉ A ∧ M.Section15TwoChildrenIn h A n

/-- Proposition 15.4 (2)'s actual initial lower closure `X₀⁻(A)`. -/
def section15XMinusZero (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun n => n ∉ A ∧ M.Section15TwoParentsIn h A n

/-- The upper stages use two children at every step, as in Proposition 15.4 (2). -/
def section15XPlusStage (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : ℕ → Finset M.Atom
  | 0 => M.section15XPlusZero h A
  | q + 1 => Finset.univ.filter fun n => n ∉ A ∧
      (n ∈ M.section15XPlusStage h A q ∨
        M.Section15TwoChildrenIn h (M.section15XPlusStage h A q ∪ A) n)

/-- The lower stages use two parents at every step, as in Proposition 15.4 (2). -/
def section15XMinusStage (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : ℕ → Finset M.Atom
  | 0 => M.section15XMinusZero h A
  | q + 1 => Finset.univ.filter fun n => n ∉ A ∧
      (n ∈ M.section15XMinusStage h A q ∨
        M.Section15TwoParentsIn h (M.section15XMinusStage h A q ∪ A) n)

/-- The actual upper union `X⁺(A)` from Proposition 15.4 (2). -/
def section15XPlus (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun n => ∃ q, n ∈ M.section15XPlusStage h A q

/-- The actual lower union `X⁻(A)` from Proposition 15.4 (2). -/
def section15XMinus (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Atom :=
  Finset.univ.filter fun n => ∃ q, n ∈ M.section15XMinusStage h A q

@[simp] theorem mem_section15XZero (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (n : M.Atom) :
    n ∈ M.section15XZero h A ↔ n ∉ A ∧ M.Section15TwoBondsTo h A n := by
  simp [section15XZero]

@[simp] theorem mem_section15XStage_succ (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (q : ℕ) (n : M.Atom) :
    n ∈ M.section15XStage h A (q + 1) ↔ n ∉ A ∧
      (n ∈ M.section15XStage h A q ∨
        M.Section15TwoBondsTo h (M.section15XStage h A q ∪ A) n) := by
  simp [section15XStage]

@[simp] theorem mem_section15X (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (n : M.Atom) :
    n ∈ M.section15X h A ↔ ∃ q, n ∈ M.section15XStage h A q := by
  simp [section15X]

/-- A closure-stage atom never lies in the original base. -/
theorem section15XStage_not_mem (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (q : ℕ) {n : M.Atom}
    (hn : n ∈ M.section15XStage h A q) : n ∉ A := by
  cases q with
  | zero => exact (M.mem_section15XZero h A n).mp hn |>.1
  | succ q => exact (M.mem_section15XStage_succ h A q n).mp hn |>.1

/-- A closure atom never lies in the original base. -/
theorem section15X_not_mem (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) {n : M.Atom} (hn : n ∈ M.section15X h A) : n ∉ A := by
  obtain ⟨q, hq⟩ := (M.mem_section15X h A n).mp hn
  exact M.section15XStage_not_mem h A q hq

/-- Distinct-bond incidence is monotone in its target set. -/
theorem section15BondTo_mono (h : M.BondOrientationWellFormed)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {n : M.Atom} {e : M.BondEdge}
    (he : M.Section15BondTo h A n e) : M.Section15BondTo h B n e := by
  rcases he with ⟨he, ha⟩ | ⟨he, ha⟩
  · exact Or.inl ⟨he, hAB ha⟩
  · exact Or.inr ⟨he, hAB ha⟩

/-- Enlarging a target set preserves its two actual bond witnesses. -/
theorem section15TwoBondsTo_mono (h : M.BondOrientationWellFormed)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {n : M.Atom}
    (hn : M.Section15TwoBondsTo h A n) : M.Section15TwoBondsTo h B n := by
  obtain ⟨e, f, hef, he, hf⟩ := hn
  exact ⟨e, f, hef, M.section15BondTo_mono h hAB he,
    M.section15BondTo_mono h hAB hf⟩

/-- The stages in Definition 15.3 increase with their index. -/
theorem section15XStage_mono (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Monotone (M.section15XStage h A) := by
  apply monotone_nat_of_le_succ
  intro q n hn
  exact (M.mem_section15XStage_succ h A q n).mpr
    ⟨M.section15XStage_not_mem h A q hn, Or.inl hn⟩

/-- Every finite stage is contained in the printed union. -/
theorem section15XStage_subset (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (q : ℕ) : M.section15XStage h A q ⊆ M.section15X h A := by
  intro n hn
  exact (M.mem_section15X h A n).mpr ⟨q, hn⟩

/-- Any finite family of closure atoms occurs together at some finite stage. -/
theorem section15XStage_contains_finite (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (S : Finset M.Atom) (hS : S ⊆ M.section15X h A) :
    ∃ q, S ⊆ M.section15XStage h A q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert n S hn ih =>
    obtain ⟨q, hq⟩ := ih (fun a ha => hS (Finset.mem_insert_of_mem ha))
    obtain ⟨r, hr⟩ := (M.mem_section15X h A n).mp (hS (Finset.mem_insert_self _ _))
    refine ⟨max q r, ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact M.section15XStage_mono h A (Nat.le_max_right _ _) hr
    · exact M.section15XStage_mono h A (Nat.le_max_left _ _) (hq ha)

/-- The union is attained at an actual finite stage, not only as an
abstract fixed point. -/
theorem section15X_finite_stabilization (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : ∃ q, M.section15XStage h A q = M.section15X h A := by
  obtain ⟨q, hq⟩ := M.section15XStage_contains_finite h A (M.section15X h A)
    (Finset.Subset.refl _)
  exact ⟨q, Finset.Subset.antisymm (M.section15XStage_subset h A q) hq⟩

/-- Any atom outside `A` with two bonds to the union has already entered
the closure. This is the saturation step of Proposition 15.4 (3). -/
theorem section15X_saturated (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) {n : M.Atom} (hn : n ∉ A)
    (htwo : M.Section15TwoBondsTo h (M.section15X h A ∪ A) n) :
    n ∈ M.section15X h A := by
  obtain ⟨q, hq⟩ := M.section15X_finite_stabilization h A
  apply M.section15XStage_subset h A (q + 1)
  apply (M.mem_section15XStage_succ h A q n).mpr
  exact ⟨hn, Or.inr (by simpa only [hq] using htwo)⟩

/-- Proposition 15.4 (3), the exact zero-boundary statement
`X₀(X(A) ∪ A) = ∅`. No transversal preservation or rank statement is
included in this theorem. -/
theorem section15XZero_closure_eq_empty (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) :
    M.section15XZero h (M.section15X h A ∪ A) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hout, htwo⟩ := (M.mem_section15XZero h _ n).mp hn
  have hnA : n ∉ A := fun ha => hout (Finset.mem_union_right _ ha)
  exact hout (Finset.mem_union_left _ (M.section15X_saturated h A hnA htwo))

/-- Outside the saturated region, every two incident bonds to the region
must be the same original bond identity. -/
theorem section15X_outside_at_most_one_bond (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) {n : M.Atom} (hn : n ∉ M.section15X h A ∪ A)
    {e f : M.BondEdge} (he : M.Section15BondTo h (M.section15X h A ∪ A) n e)
    (hf : M.Section15BondTo h (M.section15X h A ∪ A) n f) : e = f := by
  by_contra hne
  have hmem := M.section15X_saturated h A
    (fun ha => hn (Finset.mem_union_right _ ha)) ⟨e, f, hne, he, hf⟩
  exact hn (Finset.mem_union_left _ hmem)

/-- Forgetting a single bond identity gives actual underlying adjacency. -/
theorem section15BondTo_adjacent (h : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {n : M.Atom} {e : M.BondEdge}
    (he : M.Section15BondTo h A n e) :
    ∃ a ∈ A, M.BondAdjacent n a := by
  rcases he with ⟨hn, ha⟩ | ⟨hn, ha⟩
  · refine ⟨h.childAtom e, ha, Or.inl ?_⟩
    rw [← hn]
    exact ⟨e.1, h.parentVia_endpoints e⟩
  · refine ⟨h.parentAtom e, ha, Or.inr ?_⟩
    rw [← hn]
    exact ⟨e.1, h.parentVia_endpoints e⟩

/-- Enlarging the actual allowed atom set preserves every original
component path, without introducing any new edge. -/
theorem section15SameBondComponent_mono {A B : Finset M.Atom} (hAB : A ⊆ B)
    {a b : M.AtomIn A} (hab : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction hab with
  | rel a b hab => exact Relation.EqvGen.rel _ _ hab
  | refl a => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- Proposition 15.4 (3), its connectedness assertion: adding the actual
two-bond closure preserves connectedness of a nonempty original region.
Every path in the proof is restricted to `X(A) ∪ A`. -/
theorem section15X_union_preconnected (h : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (hA : A.Nonempty)
    (hconn : (M.bondSimpleGraph A).Preconnected) :
    (M.bondSimpleGraph (M.section15X h A ∪ A)).Preconnected := by
  let B := M.section15X h A ∪ A
  obtain ⟨root, hroot⟩ := hA
  have hAB : A ⊆ B := Finset.subset_union_right
  have hrootB : root ∈ B := hAB hroot
  have hreachA (a : M.Atom) (ha : a ∈ A) :
      M.SameBondComponentWithin B ⟨root, hrootB⟩ ⟨a, hAB ha⟩ :=
    section15SameBondComponent_mono hAB
      ((M.bondSimpleGraph_reachable_iff A _ _).mp (hconn ⟨root, hroot⟩ ⟨a, ha⟩))
  have hstageB (q : ℕ) : M.section15XStage h A q ⊆ B :=
    fun _ hn => Finset.mem_union_left _ (M.section15XStage_subset h A q hn)
  have hreachStage : ∀ q, ∀ n : M.Atom, ∀ hn : n ∈ M.section15XStage h A q,
      M.SameBondComponentWithin B ⟨root, hrootB⟩ ⟨n, hstageB q hn⟩ := by
    intro q
    induction q with
    | zero =>
      intro n hn
      obtain ⟨e, _, _, he, _⟩ := ((M.mem_section15XZero h A n).mp hn).2
      obtain ⟨a, ha, hna⟩ := M.section15BondTo_adjacent h he
      exact Relation.EqvGen.trans _ _ _ (hreachA a ha)
        (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hna))
    | succ q ih =>
      intro n hn
      rcases ((M.mem_section15XStage_succ h A q n).mp hn).2 with hold | htwo
      · exact ih n hold
      · obtain ⟨e, _, _, he, _⟩ := htwo
        obtain ⟨a, ha, hna⟩ := M.section15BondTo_adjacent h he
        have haB : a ∈ B := by
          rcases Finset.mem_union.mp ha with ha | ha
          · exact hstageB q ha
          · exact hAB ha
        have hreach : M.SameBondComponentWithin B
            ⟨root, hrootB⟩ ⟨a, haB⟩ := by
          rcases Finset.mem_union.mp ha with ha | ha
          · exact ih a ha
          · exact hreachA a ha
        exact Relation.EqvGen.trans _ _ _ hreach
          (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hna))
  have hreach (n : M.AtomIn B) :
      M.SameBondComponentWithin B ⟨root, hrootB⟩ n := by
    rcases Finset.mem_union.mp n.2 with hn | hn
    · obtain ⟨q, hq⟩ := (M.mem_section15X h A n.1).mp hn
      exact hreachStage q n.1 hq
    · exact hreachA n.1 hn
  intro n m
  exact (M.bondSimpleGraph_reachable_iff B n m).mpr
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hreach n)) (hreach m))

/-- Every atom outside the base belongs to one of the two actual witness parts. -/
theorem Section15TransversalWitness.mem_plus_or_minus {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {n : M.Atom} (hn : n ∉ A) :
    n ∈ w.plus ∨ n ∈ w.minus := by
  apply Finset.mem_union.mp
  rw [w.cover]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩

/-- Upper atoms are outside the transversal base. -/
theorem Section15TransversalWitness.plus_not_mem {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {n : M.Atom} (hn : n ∈ w.plus) :
    n ∉ A := by
  have hm : n ∈ w.plus ∪ w.minus := Finset.mem_union_left _ hn
  rw [w.cover] at hm
  exact (Finset.mem_sdiff.mp hm).2

/-- Lower atoms are outside the transversal base. -/
theorem Section15TransversalWitness.minus_not_mem {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {n : M.Atom} (hn : n ∈ w.minus) :
    n ∉ A := by
  have hm : n ∈ w.plus ∪ w.minus := Finset.mem_union_right _ hn
  rw [w.cover] at hm
  exact (Finset.mem_sdiff.mp hm).2

/-- A bond between an upper atom and the base points down into the base. -/
theorem Section15TransversalWitness.bondTo_plus {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (h : M.BondOrientationWellFormed)
    {n : M.Atom} (hn : n ∈ w.plus) {e : M.BondEdge}
    (he : M.Section15BondTo h A n e) :
    h.parentAtom e = n ∧ h.childAtom e ∈ A := by
  rcases he with he | ⟨he, ha⟩
  · exact he
  · exfalso
    apply w.base_not_parent _ ha n hn
    rw [← he]
    exact ⟨e.1, h.parentVia_endpoints e⟩

/-- A bond between a lower atom and the base points down from the base. -/
theorem Section15TransversalWitness.bondTo_minus {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (h : M.BondOrientationWellFormed)
    {n : M.Atom} (hn : n ∈ w.minus) {e : M.BondEdge}
    (he : M.Section15BondTo h A n e) :
    h.childAtom e = n ∧ h.parentAtom e ∈ A := by
  rcases he with ⟨he, ha⟩ | he
  · exfalso
    apply w.minus_not_parent n hn _ (Finset.mem_union_left _ ha)
    rw [← he]
    exact ⟨e.1, h.parentVia_endpoints e⟩
  · exact he

/-- Proposition 15.4 (2), the exact upper equality at stage zero.
The atom partition is derived from transversality, not postulated. -/
theorem section15XPlusZero_eq (h : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    M.section15XPlusZero h A = M.section15XZero h A ∩ w.plus := by
  ext n
  constructor
  · intro hn
    obtain ⟨_, hnA, e, f, hef, he, hf⟩ := Finset.mem_filter.mp hn
    have hnplus : n ∈ w.plus := by
      rcases w.mem_plus_or_minus hnA with hp | hm
      · exact hp
      · exfalso
        apply w.minus_not_parent n hm _ (Finset.mem_union_left _ he.2)
        rw [← he.1]
        exact ⟨e.1, h.parentVia_endpoints e⟩
    exact Finset.mem_inter.mpr ⟨(M.mem_section15XZero h A n).mpr
      ⟨hnA, e, f, hef, Or.inl he, Or.inl hf⟩, hnplus⟩
  · intro hn
    obtain ⟨hx, hp⟩ := Finset.mem_inter.mp hn
    obtain ⟨hnA, e, f, hef, he, hf⟩ := (M.mem_section15XZero h A n).mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnA,
      e, f, hef, w.bondTo_plus h hp he, w.bondTo_plus h hp hf⟩

/-- Proposition 15.4 (2), the exact lower equality at stage zero. -/
theorem section15XMinusZero_eq (h : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    M.section15XMinusZero h A = M.section15XZero h A ∩ w.minus := by
  ext n
  constructor
  · intro hn
    obtain ⟨_, hnA, e, f, hef, he, hf⟩ := Finset.mem_filter.mp hn
    have hnminus : n ∈ w.minus := by
      rcases w.mem_plus_or_minus hnA with hp | hm
      · exfalso
        apply w.base_not_parent _ he.2 n hp
        rw [← he.1]
        exact ⟨e.1, h.parentVia_endpoints e⟩
      · exact hm
    exact Finset.mem_inter.mpr ⟨(M.mem_section15XZero h A n).mpr
      ⟨hnA, e, f, hef, Or.inr he, Or.inr hf⟩, hnminus⟩
  · intro hn
    obtain ⟨hx, hm⟩ := Finset.mem_inter.mp hn
    obtain ⟨hnA, e, f, hef, he, hf⟩ := (M.mem_section15XZero h A n).mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnA,
      e, f, hef, w.bondTo_minus h hm he, w.bondTo_minus h hm hf⟩

end

end Boltzmann.Molecule.RawIncidence
