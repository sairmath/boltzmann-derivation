module

public import Boltzmann.Molecule.ActualForestRootedBlocks
public import Boltzmann.Molecule.ActualForestBlockBoundary
public import Boltzmann.Molecule.Cutting.ToyThreeCompOne

/-!
# Finite alternating partition of the actual forest atom carrier

Locked arXiv:2408.07818v3, printed92--93, Figure17, Proposition9.8 part2.
Starting at any atom of a connected surviving carrier, peel its actual
descendants or ancestors. Each residual component is rooted at its derived
literal attachment endpoint and peeled in the opposite direction. The
recursion terminates because every peel contains its root and each residual
component has strictly smaller cardinality than its parent carrier.

`Peeling` records this concrete recursion, including the original attachment
bond and the disappearance of the old attachment after the next peel. Its
existence is proved below, not supplied as a cover assumption. The resulting
finite family has disjoint, nonempty connected atom blocks and covers the
entire original atom carrier. Descendant blocks have unique internal parents;
ancestor blocks have unique internal children. No binary-valence assumption
is needed for this structural assertion.

All atom and bond identities are original. Neither ports nor edge forms are
changed. In particular isolated empty-edge components are not atom blocks
and are NOT asserted to be covered by this atom partition. No analytic
product, volume bound, global end-boundary identity or counting encoding is
introduced here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAlternatingForestPartition

open Classical

noncomputable section

attribute [local instance] Classical.propDecidable

/-- `false` selects actual descendants and `true` actual ancestors, always
inside the displayed surviving carrier and with original atom identities. -/
def rootedBlock (M : RawIncidence) (carrier : Finset M.Atom)
    (upwards : Bool) (root : M.Atom) : Finset M.Atom :=
  if upwards then M.ancestorsIn carrier root else M.descendantsIn carrier root

/-- The local geometric property proved for each emitted oriented block. -/
def BlockProperties (M : RawIncidence) (entry : Bool × Finset M.Atom) : Prop :=
  entry.2.Nonempty ∧ (M.bondSimpleGraph entry.2).Preconnected ∧
    if entry.1 then
      ∀ {parent first second : M.AtomIn entry.2},
        M.Parent parent.1 first.1 → M.Parent parent.1 second.1 → first = second
    else
      ∀ {child first second : M.AtomIn entry.2},
        M.Parent first.1 child.1 → M.Parent second.1 child.1 → first = second

/-- The literal finite peeling recursion. Children are indexed by the
EXISTING residual component quotient, not an artificial tree encoding.
Their roots are original attachment endpoints; the opposite next peel
absorbs every bond back to the immediately previous block. -/
inductive Peeling (M : RawIncidence) :
    Finset M.Atom → Bool → M.Atom → Finset (Bool × Finset M.Atom) → Prop
  | step {carrier : Finset M.Atom} {upwards : Bool} {root : M.Atom}
      (rootMember : root ∈ carrier)
      (roots : M.BondComponent (carrier \ rootedBlock M carrier upwards root) → M.Atom)
      (pieces : M.BondComponent (carrier \ rootedBlock M carrier upwards root) →
        Finset (Bool × Finset M.Atom))
      (rootMembers : ∀ component,
        roots component ∈ M.toyBondComponentAtoms
          (carrier \ rootedBlock M carrier upwards root) component)
      (attachments : ∀ component,
        ∃ inside : M.AtomIn (rootedBlock M carrier upwards root), ∃ edge : M.Edge,
          if upwards then M.ParentVia edge inside.1 (roots component)
          else M.ParentVia edge (roots component) inside.1)
      (absorbed : ∀ component,
        ∀ outside ∈ M.toyBondComponentAtoms
            (carrier \ rootedBlock M carrier upwards root) component \
          rootedBlock M (M.toyBondComponentAtoms
            (carrier \ rootedBlock M carrier upwards root) component) (!upwards)
            (roots component),
        ∀ inside : M.AtomIn (rootedBlock M carrier upwards root), ∀ edge : M.Edge,
          ¬ M.BondBetween edge inside.1 outside)
      (children : ∀ component,
        Peeling M (M.toyBondComponentAtoms
          (carrier \ rootedBlock M carrier upwards root) component) (!upwards)
          (roots component) (pieces component)) :
      Peeling M carrier upwards root
        (insert (upwards, rootedBlock M carrier upwards root)
          ((Finset.univ : Finset (M.BondComponent
            (carrier \ rootedBlock M carrier upwards root))).biUnion pieces))

private theorem root_mem_block (M : RawIncidence) {carrier : Finset M.Atom}
    (upwards : Bool) {root : M.Atom} (rootMember : root ∈ carrier) :
    root ∈ rootedBlock M carrier upwards root := by
  cases upwards with
  | false => simpa [rootedBlock] using M.mem_descendantsIn_self rootMember
  | true => simpa [rootedBlock] using M.mem_ancestorsIn_self rootMember

private theorem block_subset (M : RawIncidence) (carrier : Finset M.Atom)
    (upwards : Bool) (root : M.Atom) : rootedBlock M carrier upwards root ⊆ carrier := by
  cases upwards with
  | false => exact M.descendantsIn_subset carrier root
  | true => exact M.ancestorsIn_subset carrier root

private theorem block_properties (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom) (connected : (M.bondSimpleGraph carrier).Preconnected)
    (upwards : Bool) (root : M.Atom) (rootMember : root ∈ carrier) :
    BlockProperties M (upwards, rootedBlock M carrier upwards root) := by
  cases upwards with
  | false =>
      simpa [BlockProperties, rootedBlock] using
        ActualForestRootedBlocks.descendantsIn_nonempty_preconnected_oneParent
          M acyclic forest carrier connected root rootMember
  | true =>
      simpa [BlockProperties, rootedBlock] using
        ActualForestRootedBlocks.ancestorsIn_nonempty_preconnected_oneChild
          M acyclic forest carrier connected root rootMember

private theorem component_cover (M : RawIncidence) (carrier : Finset M.Atom) :
    (Finset.univ : Finset (M.BondComponent carrier)).biUnion
      (M.toyBondComponentAtoms carrier) = carrier := by
  ext atom
  constructor
  · intro member
    obtain ⟨component, _, belongs⟩ := Finset.mem_biUnion.mp member
    exact M.toyBondComponentAtoms_subset carrier component belongs
  · intro member
    let atomIn : M.AtomIn carrier := ⟨atom, member⟩
    exact Finset.mem_biUnion.mpr ⟨M.atomBondComponent carrier atomIn,
      Finset.mem_univ _, (M.toy_mem_bondComponentAtoms carrier
        (M.atomBondComponent carrier atomIn) atomIn).mpr rfl⟩

private theorem components_disjoint (M : RawIncidence) (carrier : Finset M.Atom)
    {first second : M.BondComponent carrier} (different : first ≠ second) :
    Disjoint (M.toyBondComponentAtoms carrier first)
      (M.toyBondComponentAtoms carrier second) := by
  apply Finset.disjoint_left.mpr
  intro atom firstMember secondMember
  have member := M.toyBondComponentAtoms_subset carrier first firstMember
  have firstEqual := (M.toy_mem_bondComponentAtoms carrier first ⟨atom, member⟩).mp firstMember
  have secondEqual := (M.toy_mem_bondComponentAtoms carrier second ⟨atom, member⟩).mp secondMember
  exact different (firstEqual.symm.trans secondEqual)

private theorem merge_component_partitions (M : RawIncidence) (carrier : Finset M.Atom)
    (pieces : M.BondComponent carrier → Finset (Bool × Finset M.Atom))
    (covers : ∀ component, (pieces component).biUnion Prod.snd =
      M.toyBondComponentAtoms carrier component)
    (disjoint : ∀ component, Set.PairwiseDisjoint
      (↑(pieces component) : Set (Bool × Finset M.Atom)) Prod.snd) :
    ((Finset.univ : Finset (M.BondComponent carrier)).biUnion pieces).biUnion Prod.snd =
        carrier ∧
      Set.PairwiseDisjoint
        (↑((Finset.univ : Finset (M.BondComponent carrier)).biUnion pieces) :
          Set (Bool × Finset M.Atom)) Prod.snd := by
  constructor
  · rw [Finset.biUnion_biUnion]
    simp_rw [covers]
    exact component_cover M carrier
  · intro first firstMember second secondMember different
    obtain ⟨firstComponent, _, firstPiece⟩ := Finset.mem_biUnion.mp firstMember
    obtain ⟨secondComponent, _, secondPiece⟩ := Finset.mem_biUnion.mp secondMember
    by_cases equal : firstComponent = secondComponent
    · subst secondComponent
      exact disjoint firstComponent firstPiece secondPiece different
    · apply Finset.disjoint_left.mpr
      intro atom inFirst inSecond
      have firstBelongs : atom ∈ M.toyBondComponentAtoms carrier firstComponent := by
        rw [← covers firstComponent]
        exact Finset.mem_biUnion.mpr ⟨first, firstPiece, inFirst⟩
      have secondBelongs : atom ∈ M.toyBondComponentAtoms carrier secondComponent := by
        rw [← covers secondComponent]
        exact Finset.mem_biUnion.mpr ⟨second, secondPiece, inSecond⟩
      exact Finset.disjoint_left.mp (components_disjoint M carrier equal)
        firstBelongs secondBelongs

/-- Starting with either orientation at any chosen atom of a connected
carrier, the actual alternating peeling exists and yields a disjoint cover.
Every recursive call is made on a strictly smaller residual component. -/
theorem exists_connected_alternating_partition
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom) (connected : (M.bondSimpleGraph carrier).Preconnected)
    (upwards : Bool) (root : M.Atom) (rootMember : root ∈ carrier) :
    ∃ pieces : Finset (Bool × Finset M.Atom),
      Peeling M carrier upwards root pieces ∧ pieces.biUnion Prod.snd = carrier ∧
        Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd ∧
          ∀ entry ∈ pieces, BlockProperties M entry := by
  suffices construction : ∀ size : ℕ, ∀ surviving : Finset M.Atom,
      surviving.card = size → (M.bondSimpleGraph surviving).Preconnected →
      ∀ direction : Bool, ∀ chosen ∈ surviving,
      ∃ pieces : Finset (Bool × Finset M.Atom),
        Peeling M surviving direction chosen pieces ∧
          pieces.biUnion Prod.snd = surviving ∧
          Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd ∧
          ∀ entry ∈ pieces, BlockProperties M entry by
    exact construction carrier.card carrier rfl connected upwards root rootMember
  intro size
  induction size using Nat.strong_induction_on with
  | h size inductionHypothesis =>
      intro surviving cardinal connected direction chosen chosenMember
      let peeled := rootedBlock M surviving direction chosen
      let residual := surviving \ peeled
      have chosenPeeled : chosen ∈ peeled := root_mem_block M direction chosenMember
      have peeledSubset : peeled ⊆ surviving := block_subset M surviving direction chosen
      have peeledProperties : BlockProperties M (direction, peeled) :=
        block_properties M acyclic forest surviving connected direction chosen chosenMember
      have peeledNonempty : peeled.Nonempty := peeledProperties.1
      have peeledConnected : (M.bondSimpleGraph peeled).Preconnected := peeledProperties.2.1
      have residualSmaller : residual.card < size := by
        rw [← cardinal]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro equal
        have chosenResidual : chosen ∈ residual := equal.symm ▸ chosenMember
        exact (Finset.mem_sdiff.mp chosenResidual).2 chosenPeeled
      have rootsExist (component : M.BondComponent residual) :=
        ActualForestBlockBoundary.exists_root_absorbing_inherited_attachment
          M forest peeledSubset peeledNonempty connected peeledConnected component
      choose roots rootMembers rootAttachments rootAbsorbs using rootsExist
      have childrenExist (component : M.BondComponent residual) :
          ∃ pieces : Finset (Bool × Finset M.Atom),
            Peeling M (M.toyBondComponentAtoms residual component) (!direction)
              (roots component) pieces ∧
            pieces.biUnion Prod.snd = M.toyBondComponentAtoms residual component ∧
            Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd ∧
            ∀ entry ∈ pieces, BlockProperties M entry := by
        have smaller : (M.toyBondComponentAtoms residual component).card < size :=
          (Finset.card_le_card (M.toyBondComponentAtoms_subset residual component)).trans_lt
            residualSmaller
        exact inductionHypothesis _ smaller _ rfl
          (M.toyBondComponentAtoms_preconnected residual component) (!direction)
          (roots component) (rootMembers component)
      choose branches branchTrace branchCover branchDisjoint branchProperties using childrenExist
      let rest := (Finset.univ : Finset (M.BondComponent residual)).biUnion branches
      obtain ⟨restCover, restDisjoint⟩ :=
        merge_component_partitions M residual branches branchCover branchDisjoint
      have restSubset {entry : Bool × Finset M.Atom} (member : entry ∈ rest) :
          entry.2 ⊆ residual := by
        intro atom belongs
        rw [← restCover]
        exact Finset.mem_biUnion.mpr ⟨entry, member, belongs⟩
      have attached (component : M.BondComponent residual) :
          ∃ inside : M.AtomIn peeled, ∃ edge : M.Edge,
            if direction then M.ParentVia edge inside.1 (roots component)
            else M.ParentVia edge (roots component) inside.1 := by
        obtain ⟨inside, edge, bond⟩ := rootAttachments component
        have outsideMember : roots component ∈ residual :=
          M.toyBondComponentAtoms_subset residual component (rootMembers component)
        refine ⟨inside, edge, ?_⟩
        cases direction with
        | false =>
            exact ActualForestBlockBoundary.descendant_crossing_parentVia
              M surviving chosen inside.2 outsideMember bond
        | true =>
            exact ActualForestBlockBoundary.ancestor_crossing_parentVia
              M surviving chosen inside.2 outsideMember bond
      have absorbed (component : M.BondComponent residual) :
          ∀ outside ∈ M.toyBondComponentAtoms residual component \
            rootedBlock M (M.toyBondComponentAtoms residual component) (!direction)
              (roots component),
          ∀ inside : M.AtomIn peeled, ∀ edge : M.Edge,
            ¬ M.BondBetween edge inside.1 outside :=
        rootAbsorbs component _ (root_mem_block M (!direction) (rootMembers component))
      refine ⟨insert (direction, peeled) rest,
        Peeling.step chosenMember roots branches rootMembers attached absorbed branchTrace,
        ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert, restCover]
        exact Finset.union_sdiff_of_subset peeledSubset
      · intro first firstMember second secondMember different
        rcases Finset.mem_insert.mp firstMember with rfl | firstRest
        · rcases Finset.mem_insert.mp secondMember with rfl | secondRest
          · exact False.elim (different rfl)
          · apply Finset.disjoint_left.mpr
            intro atom inPeeled inSecond
            exact (Finset.mem_sdiff.mp (restSubset secondRest inSecond)).2 inPeeled
        · rcases Finset.mem_insert.mp secondMember with rfl | secondRest
          · apply Finset.disjoint_left.mpr
            intro atom inFirst inPeeled
            exact (Finset.mem_sdiff.mp (restSubset firstRest inFirst)).2 inPeeled
          · exact restDisjoint firstRest secondRest different
      · intro entry member
        rcases Finset.mem_insert.mp member with rfl | inRest
        · exact peeledProperties
        · obtain ⟨component, _, inBranch⟩ := Finset.mem_biUnion.mp inRest
          exact branchProperties component entry inBranch

/-- The entire original atom carrier, possibly disconnected or empty,
has a finite disjoint alternating cover. Each initial component starts
with descendants at one of its actual atoms; every later root and change
of orientation is recorded by the proved `Peeling` trace. -/
theorem exists_forest_alternating_partition
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom) :
    ∃ pieces : Finset (Bool × Finset M.Atom),
      pieces.biUnion Prod.snd = carrier ∧
      Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd ∧
      (∀ entry ∈ pieces, BlockProperties M entry) ∧
      ∃ families : M.BondComponent carrier → Finset (Bool × Finset M.Atom),
        pieces = (Finset.univ : Finset (M.BondComponent carrier)).biUnion families ∧
        ∀ component, ∃ root ∈ M.toyBondComponentAtoms carrier component,
          Peeling M (M.toyBondComponentAtoms carrier component) false root
            (families component) := by
  have initial (component : M.BondComponent carrier) :
      ∃ pieces : Finset (Bool × Finset M.Atom),
        (∃ root ∈ M.toyBondComponentAtoms carrier component,
          Peeling M (M.toyBondComponentAtoms carrier component) false root pieces) ∧
        pieces.biUnion Prod.snd = M.toyBondComponentAtoms carrier component ∧
        Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd ∧
        ∀ entry ∈ pieces, BlockProperties M entry := by
    let representative : M.AtomIn carrier := Quotient.out component
    have rootMember : representative.1 ∈ M.toyBondComponentAtoms carrier component :=
      (M.toy_mem_bondComponentAtoms carrier component representative).mpr
        (Quotient.out_eq component)
    obtain ⟨pieces, trace, cover, disjoint, properties⟩ :=
      exists_connected_alternating_partition M acyclic forest
        (M.toyBondComponentAtoms carrier component)
        (M.toyBondComponentAtoms_preconnected carrier component) false
        representative.1 rootMember
    exact ⟨pieces, ⟨representative.1, rootMember, trace⟩, cover, disjoint, properties⟩
  choose families traces covers disjoint properties using initial
  obtain ⟨cover, separation⟩ := merge_component_partitions M carrier families covers disjoint
  refine ⟨(Finset.univ : Finset (M.BondComponent carrier)).biUnion families,
    cover, separation, ?_, families, rfl, traces⟩
  intro entry member
  obtain ⟨component, _, belongs⟩ := Finset.mem_biUnion.mp member
  exact properties component entry belongs

end

end Boltzmann.Molecule.ActualAlternatingForestPartition
