module

public import Boltzmann.Estimates.Section92ActualCellSymmetrizationOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore
public import Boltzmann.Estimates.Section92ActualPerLeafRateB
public import Boltzmann.Estimates.Section92ActualLinkEmptyMatchingB

/-!
# The symmetrized per-leaf core in the `{33B}` chain

Locked arXiv:2408.07818v3: Definition 9.4 (pp. 83–84), Proposition 9.3(2) and
the lower gaps (9.23) (pp. 78–82), (9.54) (p. 85), (9.81) (p. 90) and
Proposition 9.7 (p. 79).

The leafwise scalars read by the Section 9.2 assembly on the symmetrized
per-leaf core `PerLeafCore.symmetrize hε output`
(`Section92ActualCellSymmetrizationOutput`), along its leaf equivalence
`e := output.symmetrizeLeafEquiv hε : Leaf (output.symmetrize hε).word ≃ Leaf output.word`.

## What is proved

* `separatedAt_of_portAgree`: the (9.23) gaps `SeparatedAt` read only atom
  clocks and edges at atoms; `thirtyThreeBSeparatedOnRestrictionCore_symmetrize`:
  `ThirtyThreeBSeparatedOnRestrictionCore output →
  ThirtyThreeBSeparatedOnRestrictionCore (output.symmetrize hε)`.
* `notNormalThree_add_goodComponent_le`: `#¬N{3}` of the symmetrized leaf plus
  the good components of the leaf is at most `#¬N{3}` of the leaf plus the good
  components of the symmetrized leaf (a normal `{3}` that stops being normal
  becomes good, and a normal `{3}` was not good).
* `eq954LeafCountBoundCore_symmetrize` (for `1 ≤ C954`):
  `Eq954LeafCountBoundCore C954 output (e leaf) →
  Eq954LeafCountBoundCore C954 (output.symmetrize hε) leaf`, and
  `eq954LeafCountBoundCore_symmetrize_symm` along `e.symm`.
* `canonicalUnpaidB_symmetrize`: the canonical unpaid ends are the same
  (definitionally: they read only the leaf target), as are `rootB`, `LinkedB`
  and `linkedEmptyB` (`*_symmetrize`).
* `leafDeletedCountCore_symmetrize`, `notNormalThreeCountCore_eq_card`,
  `goodComponentCount_eq_card`.

## Nonclaims

No integral is compared; `1 ≤ C954` is needed for the `#¬N{3}` count (a new good
`{3}` raises `#¬N{3}` and `#good` by one each).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCellSymmetrization

open Classical MeasureTheory
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Molecule.MixedFixedRootComposition.Blocks
open Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB (SeparatedAt)
open Boltzmann.Estimates.Section92ActualWordComponentFactorB
open Boltzmann.Estimates.Section92ActualPerLeafRateB
open Boltzmann.Estimates.Section92ActualLinkEmptyMatchingB

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## 1. The (9.23) gaps on the restriction -/

section Separated

variable {d : ℕ} {M : RawIncidence}

/-- **The (9.23) gaps read only atom clocks and edges at atoms.** -/
theorem separatedAt_of_portAgree {epsilon : ℝ} {F G : M.Atom}
    {z z' : Definition73AllEdgeRealAssociatedVariables d M} (agree : PortAgree M z z')
    (separated : SeparatedAt M d epsilon F G z) : SeparatedAt M d epsilon F G z' := by
  obtain ⟨gap, velocity⟩ := separated
  refine ⟨by rw [← agree.1]; exact gap,
    fun atom which edge edge' different incident incident' => ?_⟩
  have bound := velocity atom which edge edge' different incident incident'
  obtain ⟨_, p, _, rfl⟩ := incident
  obtain ⟨_, p', _, rfl⟩ := incident'
  rw [← agree.2 p, ← agree.2 p']
  exact bound

variable {source : InitialGainMolecule} {family : Family} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The (9.23) premise of the Section 9.2 heads transfers to the symmetrized
core.** -/
theorem thirtyThreeBSeparatedOnRestrictionCore_symmetrize (hε : 0 < epsilon)
    (output : PerLeafCore constants input)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output) :
    ThirtyThreeBSeparatedOnRestrictionCore (output.symmetrize hε) := by
  intro leaf state hstate X hX hB x y atoms
  obtain ⟨z, hz, agree⟩ := (output.symmetrize_dominates hε leaf).restriction state hstate
  have hX' : X ∈ outputMolecule output.word (output.symmetrizeLeafEquiv hε leaf) := by
    rw [← output.symmetrize_outputMolecule hε leaf]
    exact hX
  exact separatedAt_of_portAgree agree (separated _ z hz X hX' hB x y atoms)

end Separated

/-! ## 2. Shape exclusions -/

section Shapes

-- copy of the private singleton_degree_eq in Section92ActualWordComponentFactor
private theorem singleton_degree_eq {M : RawIncidence} {X : M.CutComponent}
    {n m : M.Atom} {a b : ℕ} (hn : X.atoms = {n}) (ha : X.degree n = a)
    (hm : X.atoms = {m}) (hb : X.degree m = b) : a = b := by
  have same : n = m := by
    have member : n ∈ X.atoms := by rw [hn]; exact Finset.mem_singleton_self n
    rw [hm] at member
    exact Finset.mem_singleton.mp member
  subst same
  exact ha.symm.trans hb

-- copy of the private not_singleton_of_pair in Section92ActualWordComponentFactor
private theorem not_singleton_of_pair {M : RawIncidence} {X : M.CutComponent}
    {n m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : X.atoms ≠ {n} := by
  intro single
  have card : X.atoms.card = 2 := by rw [pair, Finset.card_pair different]
  rw [single, Finset.card_singleton] at card
  norm_num at card

-- copy of the private not_isThree_of_isTwo in Section92ActualWordComponentFactor
private theorem not_isThree_of_isTwo {M : RawIncidence} {X : M.CutComponent}
    (two : X.IsTwo) : ¬ X.IsThree := by
  obtain ⟨n, hn, twoAt⟩ := two
  rintro ⟨m, hm, deg3⟩
  exact (by decide : 2 ≠ 3) (singleton_degree_eq hn twoAt.1 hm deg3)

-- copy of the private not_isFour_of_isThree in Section92ActualWordComponentFactor
private theorem not_isFour_of_isThree {M : RawIncidence} {X : M.CutComponent}
    (three : X.IsThree) : ¬ X.IsFour := by
  obtain ⟨n, hn, deg3⟩ := three
  rintro ⟨m, hm, deg4⟩
  exact (by decide : 3 ≠ 4) (singleton_degree_eq hn deg3 hm deg4)

-- copy of the private not_isThirtyThree_of_singleton in Section92ActualWordComponentFactor
private theorem not_isThirtyThree_of_singleton {M : RawIncidence} {X : M.CutComponent}
    {n : M.Atom} (single : X.atoms = {n}) : ¬ X.IsThirtyThree := by
  rintro ⟨m, k, different, pair, _⟩
  exact not_singleton_of_pair different pair single

-- copy of the private not_isFortyFour_of_singleton in Section92ActualWordComponentFactor
private theorem not_isFortyFour_of_singleton {M : RawIncidence} {X : M.CutComponent}
    {n : M.Atom} (single : X.atoms = {n}) : ¬ X.IsFortyFour := by
  rintro ⟨m, k, different, pair, _⟩
  exact not_singleton_of_pair different pair single

/-- A good `{3}` is a good `{3}` of Definition 9.4(3a) or of the gain branch
(the forward direction of the private `component_isGood_iff_isGoodThree` in
`Section92ActualWordComponentFactor`). -/
theorem isGoodThree_of_isGood_three {data : MoleculeData} {d : ℕ}
    {gain : InitialGainSet data} {ctx : GoodnessContext d data.incidence}
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (three : X.IsThree) (good : InitialGainGoodness.Component.IsGood gain ctx earlier X) :
    InitialGainGoodness.Component.IsGoodThree gain ctx earlier X := by
  have single := three
  obtain ⟨n, hn, _⟩ := single
  rcases good with old | ⟨shapes, marked⟩
  · rcases old with good3 | pairA | pairB | pair44 | good4
    · exact Or.inl good3
    · exact (not_isThirtyThree_of_singleton hn pairA.1.1).elim
    · exact (not_isThirtyThree_of_singleton hn pairB.1.1).elim
    · exact (not_isFortyFour_of_singleton hn pair44.1).elim
    · exact (not_isFour_of_isThree three good4.1).elim
  · rcases shapes with three' | four'
    · exact Or.inr ⟨three', marked⟩
    · exact (not_isFour_of_isThree three four').elim

/-- **A normal `{3}` is not good.** -/
theorem not_isGood_of_normal_three {data : MoleculeData} {d : ℕ}
    {gain : InitialGainSet data} {ctx : GoodnessContext d data.incidence}
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (three : X.IsThree) (normal : InitialGainGoodness.Component.IsNormal gain ctx earlier X) :
    ¬ InitialGainGoodness.Component.IsGood gain ctx earlier X := by
  intro good
  have good3 := isGoodThree_of_isGood_three three good
  rcases normal with two | ⟨_, notGood⟩ | ⟨pairA, _⟩
  · exact not_isThree_of_isTwo two three
  · exact notGood good3
  · obtain ⟨n, hn, _⟩ := three
    exact not_isThirtyThree_of_singleton hn pairA.1

end Shapes

/-! ## 3. The (9.54) counts -/

section Counts

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

theorem card_filter_range_eq_length (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = ((List.range n).filter fun i => decide (p i)).length := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]

/-- `#¬N{3}` as the cardinality of a filter. -/
theorem notNormalThreeCountCore_eq_card (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    notNormalThreeCountCore output leaf =
      ((Finset.range (outputMolecule output.word leaf).length).filter fun i =>
        ¬ ∃ X, (outputMolecule output.word leaf)[i]? = some X ∧ X.IsThree ∧
          InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X).card := by
  unfold notNormalThreeCountCore
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [Bool.eq_false_iff, ne_eq, normalThreeSelectCore_iff]

/-- The good components as the cardinality of a filter. -/
theorem goodComponentCount_eq_card (word : Word source d) (leaf : Leaf word) :
    goodComponentCount input word leaf =
      ((Finset.range (outputMolecule word leaf).length).filter fun i =>
        ∃ X, (outputMolecule word leaf)[i]? = some X ∧
          InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
            (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X).card := by
  rw [card_filter_range_eq_length]
  rfl

/-- The counting step: if `G ⊆ G'` and every index of `P'` outside `P` lies in
`G' \ G`, then `#P' + #G ≤ #P + #G'`. -/
theorem card_filter_add_le_aux (n : ℕ) (P' P G G' : ℕ → Prop) {i1 : DecidablePred P'}
    {i2 : DecidablePred P} {i3 : DecidablePred G} {i4 : DecidablePred G'}
    (sub : ∀ i, G i → G' i) (cover : ∀ i, P' i → ¬ P i → G' i ∧ ¬ G i) :
    ((Finset.range n).filter P').card + ((Finset.range n).filter G).card ≤
      ((Finset.range n).filter P).card + ((Finset.range n).filter G').card := by
  have subset : (Finset.range n).filter G ⊆ (Finset.range n).filter G' := by
    intro i member
    rw [Finset.mem_filter] at member ⊢
    exact ⟨member.1, sub i member.2⟩
  have covered : (Finset.range n).filter P' ⊆
      (Finset.range n).filter P ∪ ((Finset.range n).filter G' \ (Finset.range n).filter G) := by
    intro i member
    rw [Finset.mem_filter] at member
    by_cases inP : P i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member.1, inP⟩)
    · obtain ⟨inG', notG⟩ := cover i member.2 inP
      refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨member.1, inG'⟩, fun inG => notG (Finset.mem_filter.mp inG).2⟩)
  have cardCover := (Finset.card_le_card covered).trans (Finset.card_union_le _ _)
  have cardSdiff := Finset.card_sdiff_add_card_eq_card subset
  omega

/-- **`#¬N{3}` grows at most by the new good components.** -/
theorem notNormalThree_add_goodComponent_le (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf (output.symmetrize hε).word) :
    notNormalThreeCountCore (output.symmetrize hε) leaf +
        goodComponentCount input output.word (output.symmetrizeLeafEquiv hε leaf) ≤
      notNormalThreeCountCore output (output.symmetrizeLeafEquiv hε leaf) +
        goodComponentCount input (output.symmetrize hε).word leaf := by
  have dominates := output.symmetrize_dominates hε leaf
  rw [notNormalThreeCountCore_eq_card, notNormalThreeCountCore_eq_card, goodComponentCount_eq_card,
    goodComponentCount_eq_card, output.symmetrize_outputMolecule hε leaf]
  refine card_filter_add_le_aux _ _ _ _ _ (fun i good => ?_) (fun i notNormal' normal => ?_)
  · obtain ⟨X, hX, goodX⟩ := good
    exact ⟨X, hX, dominates.componentIsGood goodX⟩
  · rw [not_not] at normal
    obtain ⟨X, hX, three, normalX⟩ := normal
    refine ⟨⟨X, hX, ?_⟩, ?_⟩
    · by_contra notGood
      refine notNormal' ⟨X, hX, three, Or.inr (Or.inl ⟨three, fun good3 => notGood ?_⟩)⟩
      exact componentIsGood_of_isGoodThree good3
    · rintro ⟨Y, hY, good⟩
      rw [hX, Option.some.injEq] at hY
      subst hY
      exact not_isGood_of_normal_three three normalX good

/-- The deleted atoms are the same. -/
theorem leafDeletedCountCore_symmetrize (hε : 0 < epsilon) (output : PerLeafCore constants input)
    (leaf : Leaf (output.symmetrize hε).word) :
    leafDeletedCountCore (output.symmetrize hε) leaf =
      leafDeletedCountCore output (output.symmetrizeLeafEquiv hε leaf) := rfl

/-- **The (9.54) counts transfer to the symmetrized core** (for `1 ≤ C954`). -/
theorem eq954LeafCountBoundCore_symmetrize (hε : 0 < epsilon)
    (output : PerLeafCore constants input) {C954 : ℕ} (one : 1 ≤ C954)
    (leaf : Leaf (output.symmetrize hε).word)
    (counts : Eq954LeafCountBoundCore C954 output (output.symmetrizeLeafEquiv hε leaf)) :
    Eq954LeafCountBoundCore C954 (output.symmetrize hε) leaf := by
  have good := output.symmetrize_goodCount hε leaf
  have more : C954 * (goodCount input output.word (output.symmetrizeLeafEquiv hε leaf) +
      source.definition71Rho) ≤
      C954 * (goodCount input (output.symmetrize hε).word leaf + source.definition71Rho) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right good _)
  refine ⟨?_, counts.deleted_le.trans more, counts.emptyEnd_le.trans more⟩
  have key := notNormalThree_add_goodComponent_le hε output leaf
  have empty := output.symmetrize_goodEmptyCount hε leaf
  have head := counts.notNormalThree_le
  have gain : goodCount input (output.symmetrize hε).word leaf -
      goodCount input output.word (output.symmetrizeLeafEquiv hε leaf) ≤
      C954 * (goodCount input (output.symmetrize hε).word leaf -
        goodCount input output.word (output.symmetrizeLeafEquiv hε leaf)) :=
    Nat.le_mul_of_pos_left _ one
  have split : C954 * (goodCount input (output.symmetrize hε).word leaf + source.definition71Rho) =
      C954 * (goodCount input output.word (output.symmetrizeLeafEquiv hε leaf) +
        source.definition71Rho) +
      C954 * (goodCount input (output.symmetrize hε).word leaf -
        goodCount input output.word (output.symmetrizeLeafEquiv hε leaf)) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  unfold goodCount at good gain split head ⊢
  omega

/-- **The (9.54) counts transfer along the inverse leaf equivalence.** -/
theorem eq954LeafCountBoundCore_symmetrize_symm (hε : 0 < epsilon)
    (output : PerLeafCore constants input) {C954 : ℕ} (one : 1 ≤ C954) (leaf : Leaf output.word)
    (counts : Eq954LeafCountBoundCore C954 output leaf) :
    Eq954LeafCountBoundCore C954 (output.symmetrize hε) ((output.symmetrizeLeafEquiv hε).symm leaf) := by
  refine eq954LeafCountBoundCore_symmetrize hε output one _ ?_
  rw [Equiv.apply_symm_apply]
  exact counts

end Counts

/-! ## 4. The canonical unpaid ends -/

section Unpaid

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The canonical unpaid ends are the same**: they read only the leaf target. -/
theorem canonicalUnpaidB_symmetrize (hε : 0 < epsilon) (output : PerLeafCore constants input)
    (leaf : Leaf (output.symmetrize hε).word) :
    canonicalUnpaidB (output.symmetrize hε) leaf =
      canonicalUnpaidB output (output.symmetrizeLeafEquiv hε leaf) := rfl

theorem linkedEmptyB_symmetrize (hε : 0 < epsilon) (output : PerLeafCore constants input)
    (leaf : Leaf (output.symmetrize hε).word) :
    linkedEmptyB (output.symmetrize hε) leaf =
      linkedEmptyB output (output.symmetrizeLeafEquiv hε leaf) := rfl

theorem rootB_symmetrize (hε : 0 < epsilon) (output : PerLeafCore constants input)
    (leaf : Leaf (output.symmetrize hε).word) :
    rootB (output.symmetrize hε) leaf = rootB output (output.symmetrizeLeafEquiv hε leaf) := rfl

theorem linkedB_symmetrize (hε : 0 < epsilon) (output : PerLeafCore constants input)
    (leaf : Leaf (output.symmetrize hε).word) :
    LinkedB (output.symmetrize hε) leaf = LinkedB output (output.symmetrizeLeafEquiv hε leaf) := rfl

/-- The canonical unpaid ends along the inverse leaf equivalence: same
cardinality. -/
theorem card_canonicalUnpaidB_symmetrize_symm (hε : 0 < epsilon)
    (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    (canonicalUnpaidB (output.symmetrize hε) ((output.symmetrizeLeafEquiv hε).symm leaf)).card =
      (canonicalUnpaidB output leaf).card := by
  have same : ∀ other : Leaf (output.symmetrize hε).word,
      (canonicalUnpaidB (output.symmetrize hε) other).card =
        (canonicalUnpaidB output (output.symmetrizeLeafEquiv hε other)).card := fun _ => rfl
  have transport : ∀ first second : Leaf output.word, first = second →
      (canonicalUnpaidB output first).card = (canonicalUnpaidB output second).card := by
    rintro first _ rfl
    rfl
  rw [same]
  exact transport _ _ (Equiv.apply_symm_apply _ _)

end Unpaid

end

end Boltzmann.Estimates.Section92ActualCellSymmetrization
