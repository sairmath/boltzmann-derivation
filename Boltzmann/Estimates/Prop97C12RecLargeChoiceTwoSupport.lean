module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoChain
public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Molecule.Definition73ODeletionRetainedRegularity
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport

/-!
# Choice 2 on the physical support of a deletion target (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.11 (printed pp. 140-141),
Case A: "Then, to cut `X` into elementary molecules, we argue as Choice 2 in
the proof of Proposition 12.5 [...] The same proof of Proposition 12.5 implies
that each cyclic cluster provides one good molecule"; Definition 9.4 and
Remark 8.17 for the support on which the near/far splitting of
Proposition 12.2(4) is read.

* `physicalSupport`: on the target of an actual deletion prefix of the source,
  the full-chart image of the stage reader applied to the actual qualified
  support.  Every leaf restriction of every word with this prefix lies in it
  (`restriction_subset_physicalSupport`), and every one of its states is a
  regular contact state for the target's own branch presentations
  (`physicalSupport_contacts`: the regular-contact clause of the qualified
  support, transported through the deletions).
* `Setup.fresh_sdiff`, `exists_multi_chain_from`: several layer components
  cut one after the other from any state in which each of them is untouched;
  a component stays untouched when same-layer atoms outside it are removed.
* `exists_physical_multi_chain`: the same on a deletion target, with the
  physical support, the target's presentations and the derived contacts.

Nonclaims: no word, leaf, inherited gain, numeric count or payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open RawIncidence.Definition73AtomBranchPresentation Boltzmann.Molecule.ActualProfileCutTree.P818

noncomputable section

namespace C12ChoiceTwo

-- Copied from the private `prefix_regular_contact` of `Prop97ActualFreeOldGoodReflection`.
/-- The regular-contact clause is carried by the state transport of an actual
deletion prefix, for any presentations of its source and target. -/
theorem prefix_regular_contact {d : ℕ} :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (∀ atom, state ∈
        (sourcePresentations atom).definition73RegularContactStateSet epsilon) →
      ∀ atom, trace.stateTransport state ∈
        (targetPresentations atom).definition73RegularContactStateSet epsilon
  | _, _, .done data pathWf, sourcePresentations, targetPresentations, epsilon, state, contact => by
      intro atom
      rw [← definition73RegularContactStateSet_eq_of_presentation pathWf.linePathWellFormed
        (sourcePresentations atom) (targetPresentations atom) epsilon]
      exact contact atom
  | _, _, .step first rest, sourcePresentations, targetPresentations, epsilon, state, contact => by
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have next := first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
        sourcePresentations middlePresentations epsilon state contact
      exact prefix_regular_contact rest middlePresentations targetPresentations epsilon
        (first.definition73RealAssociatedStateTransport state) next

section Physical

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **The physical support on a deletion target**: the full-chart image of the
stage reader of the actual qualified support. -/
def physicalSupport (input : QualifiedSourceInput source family d epsilon)
    {N : MoleculeData} (trace : ODeletionPrefix source.molecule.data N) :
    Set (Definition94Variables d N.incidence) :=
  definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (trace.target_isFull input.full) ''
    (stageMap trace input.full '' input.support)

/-- Every state of the physical support is a regular contact state for the
target's own branch presentations. -/
theorem physicalSupport_contacts (input : QualifiedSourceInput source family d epsilon)
    {N : MoleculeData} (trace : ODeletionPrefix source.molecule.data N) :
    ∀ state ∈ physicalSupport input trace, ∀ atom,
      state ∈ (trace.target_wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
        epsilon := by
  rintro state ⟨current, ⟨original, member, rfl⟩, rfl⟩ atom
  have contact := prefix_regular_contact trace input.presentations
    trace.target_wellFormed.definition73AtomBranchPresentationFamily epsilon
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original) member.2 atom
  simpa only [stageMap, MeasurableEquiv.apply_symm_apply] using contact

/-- Every leaf restriction of a word lies in the physical support of the
leaf's own deletion prefix. -/
theorem restriction_subset_physicalSupport (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    (goodnessContext input word leaf).restriction ⊆ physicalSupport input (word.trace leaf.1) := by
  rintro state ⟨current, ⟨original, member, rfl⟩, rfl⟩
  exact ⟨_, ⟨original, member.1, rfl⟩, rfl⟩

end Physical

namespace Setup

variable {data : MoleculeData} (X : Setup data)

/-- **Freshness after removing other atoms of the layer.** -/
theorem fresh_sdiff {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    (E : Finset data.incidence.Atom)
    (separated : ∀ x ∈ E, data.layers.atomLayer x = X.layer ∧ x ∉ X.atoms) :
    X.Fresh (S \ E) := by
  intro a aIn p pa x onSegment
  refine Finset.mem_sdiff.mpr ⟨fresh a aIn p pa onSegment, fun xE => ?_⟩
  obtain ⟨xLayer, notIn⟩ := separated x xE
  obtain ⟨h, _⟩ := X.mem_atoms.mp aIn
  obtain ⟨q, qx, same⟩ := (data.incidence.mem_segmentAtoms _ x).mp onSegment
  have on : data.incidence.AtomOnLine x (X.portLine h p pa).1 :=
    ⟨q, qx, (data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩
  exact notIn (X.line_atoms _ (X.portLine_mem aIn h pa) xLayer on).1

end Setup

/-- **Several components from any state** in which each is untouched, cut one
after the other. -/
theorem exists_multi_chain_from {data : MoleculeData} (full : data.IsFull)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ (Xs : List (Setup data)) (S : Finset data.incidence.Atom),
      (∀ X ∈ Xs, X.Fresh S ∧ X.atoms ⊆ S) →
      Xs.Pairwise (fun X Y => ∀ x ∈ X.atoms, data.layers.atomLayer x = Y.layer ∧ x ∉ Y.atoms) →
      ∃ C : Chain data epsilon support S (S \ unionAtoms Xs),
        C.fourTotal ≤ Xs.length ∧ Fintype.card C.Q = (Xs.map fun X => Fintype.card X.Cyclic).sum := by
  intro Xs
  induction Xs with
  | nil =>
      intro S _ _
      have target : S = S \ unionAtoms ([] : List (Setup data)) := by simp [unionAtoms]
      exact ⟨(Chain.empty S).castTarget target, by
        simp [Chain.fourTotal, Chain.castTarget, Chain.empty], by
        simp [Chain.castTarget, Chain.empty]⟩
  | cons X rest ih =>
      intro S untouched pairwise
      obtain ⟨headSeparated, restPairwise⟩ := List.pairwise_cons.mp pairwise
      obtain ⟨fresh, inside⟩ := untouched X List.mem_cons_self
      obtain ⟨C₁, four₁, card₁⟩ := X.exists_chain full regular noTwo fresh inside epsilon
        presentations support contacts
      have restUntouched : ∀ Y ∈ rest, Y.Fresh (S \ X.atoms) ∧ Y.atoms ⊆ S \ X.atoms := by
        intro Y yMem
        obtain ⟨yFresh, yInside⟩ := untouched Y (List.mem_cons_of_mem _ yMem)
        refine ⟨Y.fresh_sdiff yFresh X.atoms (headSeparated Y yMem), ?_⟩
        intro y yIn
        refine Finset.mem_sdiff.mpr ⟨yInside yIn, fun yX => ?_⟩
        exact (headSeparated Y yMem y yX).2 yIn
      obtain ⟨C₂, four₂, card₂⟩ := ih (S \ X.atoms) restUntouched restPairwise
      have last : (S \ X.atoms) \ unionAtoms rest = S \ unionAtoms (X :: rest) := by
        ext a
        simp only [unionAtoms, List.map_cons, List.foldr_cons, Finset.mem_sdiff, Finset.mem_union,
          not_or]
        tauto
      refine ⟨C₁.append (C₂.castTarget last), ?_, ?_⟩
      · rw [Chain.fourTotal_append]
        change C₁.fourTotal + C₂.fourTotal ≤ (X :: rest).length
        rw [List.length_cons]
        omega
      · rw [Chain.card_append]
        change Fintype.card C₁.Q + Fintype.card C₂.Q = _
        rw [card₁, card₂, List.map_cons, List.sum_cons]

/-- **Choice 2 on a deletion target with the physical support.** -/
theorem exists_physical_multi_chain {source : InitialGainMolecule} {family : Family} {d : ℕ}
    {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    {N : MoleculeData} (trace : ODeletionPrefix source.molecule.data N)
    (noTwo : N.incidence.NoTwoOvSegments) (Xs : List (Setup N)) (S : Finset N.incidence.Atom)
    (untouched : ∀ X ∈ Xs, X.Fresh S ∧ X.atoms ⊆ S)
    (separated : Xs.Pairwise
      (fun X Y => ∀ x ∈ X.atoms, N.layers.atomLayer x = Y.layer ∧ x ∉ Y.atoms)) :
    ∃ C : Chain N epsilon (physicalSupport input trace) S (S \ unionAtoms Xs),
      C.fourTotal ≤ Xs.length ∧ Fintype.card C.Q = (Xs.map fun X => Fintype.card X.Cyclic).sum := by
  have full := trace.target_isFull input.full
  exact exists_multi_chain_from full (N.incidence.isRegular_of_isFull full) noTwo epsilon
    trace.target_wellFormed.definition73AtomBranchPresentationFamily (physicalSupport input trace)
    (physicalSupport_contacts input trace) Xs S untouched separated

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
