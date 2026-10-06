module

public import Boltzmann.HardSphere.AlexanderCollisionQuotientClosedMap
public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm
public import Boltzmann.HardSphere.AlexanderCollisionQuotientTopology

/-!
# A genuine bounded reflection chain and a closed ordinary projection

Finite label induction normalizes the actual incoming signs with at most
one genuine boundary reflection per label. Already normalized edges are
preserved by matching and actual disjoint-reflection laws. Self steps in
the literal finite-step closure pad shorter chains without adding events.

Two equivalent representatives have the same incoming normal form.
Normalizing each in at most `N` steps and reversing the second chain
therefore gives an actual chain of at most `2 * N` genuine steps between
them. This is a constructed length bound, not equality inferred from a
cardinality and not a replacement equivalence relation.

The exact quotient saturation is consequently a finite iterate of the
actual one-step closure. The independent closed-contact reflection kernel
then proves the actual quotient projection is closed. No separation,
closed-map, bounded-chain or normal-form certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

private theorem finiteClosure_mono
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {C D : Set (AlexanderOrdinaryConfiguration d N ε)} (subset : C ⊆ D) :
    alexanderOrdinaryFiniteStepClosure hε n C ⊆
      alexanderOrdinaryFiniteStepClosure hε n D := by
  induction n with
  | zero => exact subset
  | succ n ih =>
    intro w member
    rcases member with old | ⟨z, prior, step⟩
    · exact Or.inl (ih old)
    · exact Or.inr ⟨z, ih prior, step⟩

private theorem finiteClosure_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (n m : ℕ)
    (C : Set (AlexanderOrdinaryConfiguration d N ε)) :
    alexanderOrdinaryFiniteStepClosure hε (n + m) C =
      alexanderOrdinaryFiniteStepClosure hε m
        (alexanderOrdinaryFiniteStepClosure hε n C) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change alexanderOrdinaryStepClosure hε (alexanderOrdinaryFiniteStepClosure hε (n + m) C) =
      alexanderOrdinaryStepClosure hε
        (alexanderOrdinaryFiniteStepClosure hε m (alexanderOrdinaryFiniteStepClosure hε n C))
    rw [ih]

private theorem finiteClosure_comp
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {n m : ℕ}
    {C : Set (AlexanderOrdinaryConfiguration d N ε)}
    {z w : AlexanderOrdinaryConfiguration d N ε}
    (first : z ∈ alexanderOrdinaryFiniteStepClosure hε n C)
    (second : w ∈ alexanderOrdinaryFiniteStepClosure hε m {z}) :
    w ∈ alexanderOrdinaryFiniteStepClosure hε (n + m) C := by
  rw [finiteClosure_add]
  exact finiteClosure_mono hε m (singleton_subset_iff.mpr first) second

private theorem finiteClosure_symm
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {z w : AlexanderOrdinaryConfiguration d N ε}
    (member : w ∈ alexanderOrdinaryFiniteStepClosure hε n {z}) :
    z ∈ alexanderOrdinaryFiniteStepClosure hε n {w} := by
  induction n generalizing z w with
  | zero =>
    have equal : w = z := member
    exact equal.symm
  | succ n ih =>
    rcases member with old | ⟨u, prior, step⟩
    · exact Or.inl (ih old)
    · have first : u ∈ alexanderOrdinaryFiniteStepClosure hε 1 {w} :=
        Or.inr ⟨w, rfl, alexanderCollisionBoundaryGluingStep_symm step⟩
      have combined := finiteClosure_comp hε first (ih prior)
      simpa only [Nat.add_comm 1 n] using combined

private theorem finiteClosure_source
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {C : Set (AlexanderOrdinaryConfiguration d N ε)}
    {w : AlexanderOrdinaryConfiguration d N ε}
    (member : w ∈ alexanderOrdinaryFiniteStepClosure hε n C) :
    ∃ z ∈ C, Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z w := by
  induction n generalizing w with
  | zero => exact ⟨w, member, Relation.EqvGen.refl w⟩
  | succ n ih =>
    rcases member with old | ⟨u, prior, step⟩
    · exact ih old
    · obtain ⟨z, inC, related⟩ := ih prior
      exact ⟨z, inC, Relation.EqvGen.trans _ _ _ related (Relation.EqvGen.rel _ _ step)⟩

private theorem finiteClosure_eqvGen
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {z w : AlexanderOrdinaryConfiguration d N ε}
    (member : w ∈ alexanderOrdinaryFiniteStepClosure hε n {z}) :
    Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z w := by
  obtain ⟨u, inSingleton, related⟩ := finiteClosure_source hε n member
  have equal : u = z := inSingleton
  exact equal ▸ related

private theorem exists_strictIncoming_finiteClosure_on_finset
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s : Finset (Fin N))
    (z : AlexanderOrdinaryConfiguration d N ε) :
    ∃ z' : AlexanderOrdinaryConfiguration d N ε,
      z' ∈ alexanderOrdinaryFiniteStepClosure hε s.card {z} ∧
      ∀ i ∈ s, ∀ j, ActiveContact ε z'.1.1 i j →
        contactNormalVelocityScalar z'.1.1 i j < 0 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨z, rfl, by simp⟩
  | @insert i s notMember ih =>
    obtain ⟨w, chain, ready⟩ := ih z
    have count : (insert i s).card = s.card + 1 := Finset.card_insert_of_notMem notMember
    by_cases incoming : ∀ j, ActiveContact ε w.1.1 i j →
        contactNormalVelocityScalar w.1.1 i j < 0
    · refine ⟨w, ?_, ?_⟩
      · rw [count]
        exact Or.inl chain
      · intro k hk l active
        rcases Finset.mem_insert.mp hk with equal | prior
        · subst k
          exact incoming l active
        · exact ready k prior l active
    · push Not at incoming
      obtain ⟨j, selected, nonnegative⟩ := incoming
      obtain ⟨matching, noGrazing⟩ := alexanderOrdinaryCollisionState_iff.mp w.2
      have positive : 0 < contactNormalVelocityScalar w.1.1 i j :=
        lt_of_le_of_ne nonnegative (noGrazing selected).symm
      obtain ⟨_, ω, contact⟩ :=
        (activeContact_iff_exists_contactAtNormal hε w.1.1 i j).mp selected
      let w' := alexanderOrdinaryCollisionUpdate hε w i j ω selected.1 contact
      have step : AlexanderCollisionBoundaryGluingStep ε hε w w' :=
        ⟨i, j, ω, selected.1, contact, rfl⟩
      refine ⟨w', ?_, ?_⟩
      · rw [count]
        exact Or.inr ⟨w, chain, step⟩
      · intro k hk l active'
        have active : ActiveContact ε w.1.1 k l :=
          (activeContact_configurationCollisionUpdate_iff w.1.1 i j k l ω selected.1).mp active'
        change contactNormalVelocityScalar (configurationCollisionUpdate w.1.1 i j ω) k l < 0
        rcases Finset.mem_insert.mp hk with equal | prior
        · subst k
          have partner : l = j := matching active selected
          subst l
          rw [contactNormalVelocityScalar_configurationCollisionUpdate_same
            w.1.1 i j ω selected.1 contact]
          exact neg_neg_of_pos positive
        · have negative := ready k prior l active
          rcases matching.eq_or_swap_or_disjoint selected active with same | swapped | disjoint
          · rcases same with ⟨rfl, rfl⟩
            exact False.elim ((not_lt_of_ge positive.le) negative)
          · rcases swapped with ⟨rfl, rfl⟩
            rw [contactNormalVelocityScalar_swap] at negative
            exact False.elim ((not_lt_of_ge positive.le) negative)
          · rcases disjoint with ⟨hki, hkj, hli, hlj⟩
            rw [contactNormalVelocityScalar_configurationCollisionUpdate_other
              w.1.1 i j k l ω hki hkj hli hlj]
            exact negative

/-- Every actual ordinary representative can be normalized to strict
incoming signs using at most `N` actual boundary reflections. Shorter
chains are padded only by the self-inclusion in the step closure. -/
theorem exists_strictIncoming_mem_finiteStepClosure
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    ∃ z' : AlexanderOrdinaryConfiguration d N ε,
      z' ∈ alexanderOrdinaryFiniteStepClosure hε N {z} ∧
      AllActiveContactsStrictIncoming ε z'.1.1 := by
  obtain ⟨z', chain, incoming⟩ :=
    exists_strictIncoming_finiteClosure_on_finset hε Finset.univ z
  refine ⟨z', ?_, fun i j active => incoming i (Finset.mem_univ i) j active⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using chain

/-- The genuine equivalence closure is exactly reachability in at most
`2 * N` steps. The bound follows from two constructed incoming normal
forms and their actual uniqueness, preserving the existing relation. -/
theorem alexanderOrdinary_eqvGen_iff_mem_finiteStepClosure
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z w : AlexanderOrdinaryConfiguration d N ε) :
    Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z w ↔
      w ∈ alexanderOrdinaryFiniteStepClosure hε (2 * N) {z} := by
  constructor
  · intro related
    obtain ⟨u, first, incoming⟩ := exists_strictIncoming_mem_finiteStepClosure hε z
    obtain ⟨v, second, incoming'⟩ := exists_strictIncoming_mem_finiteStepClosure hε w
    have same : u = v := alexanderOrdinary_eq_of_eqvGen_of_strictIncoming
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (finiteClosure_eqvGen hε N first))
        (Relation.EqvGen.trans _ _ _ related (finiteClosure_eqvGen hε N second)))
      incoming incoming'
    subst v
    have combined := finiteClosure_comp hε first (finiteClosure_symm hε N second)
    simpa only [two_mul] using combined
  · exact finiteClosure_eqvGen hε (2 * N)

/-- The full preimage of the genuine quotient image is exactly the
finite actual reflection closure, for every set of ordinary states. -/
theorem alexanderCollisionQuotientMk_preimage_image_eq_finiteStepClosure
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (C : Set (AlexanderOrdinaryConfiguration d N ε)) :
    alexanderCollisionQuotientMk hε ⁻¹' (alexanderCollisionQuotientMk hε '' C) =
      alexanderOrdinaryFiniteStepClosure hε (2 * N) C := by
  ext w
  constructor
  · rintro ⟨z, member, same⟩
    have chain := (alexanderOrdinary_eqvGen_iff_mem_finiteStepClosure hε z w).mp
      ((alexanderCollisionQuotientMk_eq_iff z w).mp same)
    exact finiteClosure_mono hε (2 * N) (singleton_subset_iff.mpr member) chain
  · intro member
    obtain ⟨z, inC, related⟩ := finiteClosure_source hε (2 * N) member
    exact ⟨z, inC, (alexanderCollisionQuotientMk_eq_iff z w).mpr related⟩

/-- The actual canonical ordinary collision projection is a closed map.
Finite closed contact-reflection images and the derived `2 * N` chain
bound prove closed saturation in its existing coinduced topology. -/
theorem isClosedMap_alexanderCollisionQuotientMk
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsClosedMap (alexanderCollisionQuotientMk (d := d) (N := N) hε) := by
  intro C closed
  apply isOpen_compl_iff.mp
  apply (isOpen_alexanderCollisionQuotient_iff hε _).mpr
  rw [preimage_compl, alexanderCollisionQuotientMk_preimage_image_eq_finiteStepClosure]
  exact (isClosed_alexanderOrdinaryFiniteStepClosure hε (2 * N) closed).isOpen_compl

end Boltzmann.HardSphere
