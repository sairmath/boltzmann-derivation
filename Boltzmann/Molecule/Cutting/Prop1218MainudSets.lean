module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneSeeds

/-!
# The fixed source sets of Definition 13.12

The original X0 layers use the current state's intact ov-segments, and the
two-child rule retains the two different particle-line identities. Their
union is a finite, source-determined set, reached by a finite layer. X1 is
then defined from this same X0, as on printed page 162. No terminal degree
classification or component count is a premise of these constructions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Two downward intact ov-segments on distinct particle lines meet the
specified target. These are the literal port witnesses in Definition 13.12. -/
def proposition1218MainudTwoChildren (M : RawIncidence)
    (S T : Finset M.Atom) (a : M.Atom) : Prop :=
  ∃ p ∈ M.bottomPortsAt a, ∃ q ∈ M.bottomPortsAt a,
    M.lineOfEdge (M.portEdge p) ≠ M.lineOfEdge (M.portEdge q) ∧
    (M.SegmentIntact S (M.portEdge p) ∧ ∃ b ∈ T, M.SeesAtom p b) ∧
    (M.SegmentIntact S (M.portEdge q) ∧ ∃ c ∈ T, M.SeesAtom q c)

/-- One expansion of the X0 set, always using the original UD state. -/
noncomputable def proposition1218MainudExpand (M : RawIncidence)
    (U : M.proposition1217UD) (X : Finset M.Atom) : Finset M.Atom := by
  classical
  exact X ∪ U.upper.filter fun a => M.atomKind a = .C ∧
    ((M.degreeIn U.state a = 3 ∧ ∃ b ∈ X ∪ U.lower, M.OvParentIn U.state a b) ∨
      M.proposition1218MainudTwoChildren U.state (X ∪ U.lower) a)

/-- The exact sequence X0^q: its zeroth layer is the degree-three C-atoms
with an ov-child in lower, and subsequent layers apply both printed rules. -/
noncomputable def proposition1218MainudX0Layer (M : RawIncidence)
    (U : M.proposition1217UD) : ℕ → Finset M.Atom
  | 0 => by
      classical
      exact U.upper.filter fun a => M.atomKind a = .C ∧
        M.degreeIn U.state a = 3 ∧ ∃ b ∈ U.lower, M.OvParentIn U.state a b
  | q + 1 => M.proposition1218MainudExpand U (M.proposition1218MainudX0Layer U q)

/-- The finite union of all original X0 layers, as in Definition 13.12. -/
noncomputable def proposition1218MainudX0 (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom := by
  classical
  exact U.upper.filter fun a => ∃ q, a ∈ M.proposition1218MainudX0Layer U q

/-- The fixed X1 set, computed from the same source X0 and original degrees. -/
noncomputable def proposition1218MainudX1 (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom := by
  classical
  exact U.upper.filter fun a => M.atomKind a = .C ∧
    a ∉ M.proposition1218MainudX0 U ∧
    (M.degreeIn U.state a = 3 ∨
      ∃ b ∈ M.proposition1218MainudX0 U ∪ U.lower, M.OvParentIn U.state a b)

private theorem layer_subset_upper (U : M.proposition1217UD) (q : ℕ) :
    M.proposition1218MainudX0Layer U q ⊆ U.upper := by
  classical
  induction q with
  | zero => exact Finset.filter_subset _ _
  | succ q ih =>
      exact Finset.union_subset ih (Finset.filter_subset _ _)

private theorem layer_mono (U : M.proposition1217UD) :
    Monotone (M.proposition1218MainudX0Layer U) := by
  apply monotone_nat_of_le_succ
  intro q
  exact Finset.subset_union_left

private theorem layer_subset_x0 (U : M.proposition1217UD) (q : ℕ) :
    M.proposition1218MainudX0Layer U q ⊆ M.proposition1218MainudX0 U := by
  classical
  intro a member
  exact Finset.mem_filter.mpr ⟨layer_subset_upper U q member, q, member⟩

/-- The countable-looking union in the paper is attained by one finite
source layer. No terminal set or stabilization witness is an input. -/
theorem p1218_mainud_x0_finite (U : M.proposition1217UD) :
    ∃ q, M.proposition1218MainudX0 U = M.proposition1218MainudX0Layer U q := by
  classical
  have bounded (A : Finset M.Atom) :
      (∀ a ∈ A, ∃ q, a ∈ M.proposition1218MainudX0Layer U q) →
      ∃ q, A ⊆ M.proposition1218MainudX0Layer U q := by
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨0, Finset.empty_subset _⟩
    | @insert a A _ ih =>
        intro each
        obtain ⟨p, hp⟩ := each a (Finset.mem_insert_self _ _)
        obtain ⟨q, hq⟩ := ih (fun b hb => each b (Finset.mem_insert_of_mem hb))
        refine ⟨max p q, Finset.insert_subset ?_ ?_⟩
        · exact layer_mono U (Nat.le_max_left _ _) hp
        · exact hq.trans (layer_mono U (Nat.le_max_right _ _))
  obtain ⟨q, cover⟩ := bounded (M.proposition1218MainudX0 U)
    (fun _ member => (Finset.mem_filter.mp member).2)
  exact ⟨q, Finset.Subset.antisymm cover (layer_subset_x0 U q)⟩

/-- The source union is closed under both printed expansion rules. -/
theorem p1218_mainud_x0_fixed (U : M.proposition1217UD) :
    M.proposition1218MainudExpand U (M.proposition1218MainudX0 U) =
      M.proposition1218MainudX0 U := by
  classical
  apply Finset.Subset.antisymm
  · obtain ⟨q, finite⟩ := p1218_mainud_x0_finite U
    conv_lhs => rw [finite]
    exact layer_subset_x0 U (q + 1)
  · exact Finset.subset_union_left

/-- The finite source construction is the least set containing X0^0 and
closed under the original expansion, so later geometric arguments can use
induction on the actual generation rules. -/
theorem p1218_mainud_x0_least (U : M.proposition1217UD) (X : Finset M.Atom)
    (seed : M.proposition1218MainudX0Layer U 0 ⊆ X)
    (closed : M.proposition1218MainudExpand U X ⊆ X) :
    M.proposition1218MainudX0 U ⊆ X := by
  classical
  have expandMono {A B : Finset M.Atom} (inside : A ⊆ B) :
      M.proposition1218MainudExpand U A ⊆ M.proposition1218MainudExpand U B := by
    intro a member
    rcases Finset.mem_union.mp member with old | added
    · exact Finset.mem_union_left _ (inside old)
    · obtain ⟨upper, kind, rule⟩ := Finset.mem_filter.mp added
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨upper, kind, ?_⟩
      have target : A ∪ U.lower ⊆ B ∪ U.lower := Finset.union_subset_union_left inside
      rcases rule with ⟨degree, b, hb, child⟩ | two
      · exact Or.inl ⟨degree, b, target hb, child⟩
      · obtain ⟨p, hp, q, hq, lines, ⟨ip, b, hb, pb⟩, iq, c, hc, qc⟩ := two
        exact Or.inr ⟨p, hp, q, hq, lines, ⟨ip, b, target hb, pb⟩,
          iq, c, target hc, qc⟩
  have layers : ∀ q, M.proposition1218MainudX0Layer U q ⊆ X := by
    intro q
    induction q with
    | zero => exact seed
    | succ q ih => exact (expandMono ih).trans closed
  intro a member
  obtain ⟨q, hq⟩ := (Finset.mem_filter.mp member).2
  exact layers q hq

/-- Both sets consist of original upper C-atoms, and X1 excludes X0. -/
theorem p1218_mainud_sets_properties (U : M.proposition1217UD) :
    (∀ a ∈ M.proposition1218MainudX0 U, a ∈ U.upper ∧ M.atomKind a = .C) ∧
    (∀ a ∈ M.proposition1218MainudX1 U, a ∈ U.upper ∧ M.atomKind a = .C) ∧
    Disjoint (M.proposition1218MainudX0 U) (M.proposition1218MainudX1 U) := by
  classical
  have kinds : ∀ q, ∀ a ∈ M.proposition1218MainudX0Layer U q, M.atomKind a = .C := by
    intro q
    induction q with
    | zero => exact fun _ h => (Finset.mem_filter.mp h).2.1
    | succ q ih =>
        intro a member
        rcases Finset.mem_union.mp member with old | added
        · exact ih a old
        · exact (Finset.mem_filter.mp added).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro a member
    obtain ⟨upper, q, hq⟩ := Finset.mem_filter.mp member
    exact ⟨upper, kinds q a hq⟩
  · intro a member
    exact ⟨(Finset.mem_filter.mp member).1, (Finset.mem_filter.mp member).2.1⟩
  · apply Finset.disjoint_left.mpr
    intro a first second
    exact (Finset.mem_filter.mp second).2.2.1 first

end Boltzmann.Molecule.RawIncidence
