module

public import Boltzmann.HardSphere.AlexanderTruncatedCollisionWord
public import Boltzmann.HardSphere.AlexanderPrescribedAtomUniqueness

/-!
# Literal event-to-atom parsing of prescribed collision words

The word is stored in reverse chronological order. Its older tail is parsed
first, starting from the empty atom subset. Each new event uses exactly the
fresh C-atom, proper-descendant and unordered physical-pair tests in the
prescribed gate. This is a recursive relation on the finite word, not an
oracle or a certificate containing a cardinality bound.

The proof constructs an equivalence from actual word positions to retained
ambient atoms, preserving the two particle lines at every event. Only then
is the atom bound obtained. This combinatorial construction does not assert
that a layered topological reduction exists or that the current prefix
oracle has the same semantics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Parse every older event before inserting the newest enabled source atom.
The completed subset is the literal set of atoms already used. -/
def AlexanderPrescribedWordParse (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence) :
    List (AlexanderBackwardPair data.incidence.lineCount) → AtomSubmolecule data → Prop
  | [], completed => completed = ∅
  | pair :: word, completed =>
      ∃ earlier atom,
        AlexanderPrescribedWordParse data labels word earlier ∧
        IsEnabledNextCollisionAtom data earlier atom ∧
        NormalizedParticlePairIntersectsAtAtom data labels
          (distinctParticlePair pair.1.1 pair.1.2 (ne_of_lt pair.2)) atom ∧
        completed = insert atom earlier

/-- The actual line order makes the recursive parse deterministic: two
parses of the same word have the same literal completed atom subset. -/
theorem AlexanderPrescribedWordParse.unique
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    {labels : NormalizedLineLabeling data.incidence}
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed other : AtomSubmolecule data}
    (first : AlexanderPrescribedWordParse data labels word completed)
    (second : AlexanderPrescribedWordParse data labels word other) : completed = other := by
  induction word generalizing completed other with
  | nil => exact first.trans second.symm
  | cons pair word ih =>
      obtain ⟨earlier, atom, old, enabled, incident, rfl⟩ := first
      obtain ⟨otherEarlier, otherAtom, otherOld, otherEnabled, otherIncident, rfl⟩ := second
      have sameEarlier := ih old otherOld
      subst otherEarlier
      have sameAtom := enabled.eq_of_same_particlePair hpath labels otherEnabled incident otherIncident
      rw [sameAtom]

/-- Each parsed event position corresponds to exactly one retained atom,
with its actual unordered particle pair preserved. -/
theorem AlexanderPrescribedWordParse.exists_atomEquiv
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (parsed : AlexanderPrescribedWordParse data labels word completed) :
    ∃ equiv : AlexanderCollisionWordEdge word ≃ RetainedSubmoleculeAtom data completed,
      ∀ edge, ∃ first second : data.incidence.Line,
        (alexanderCollisionWordGraph word).endpoints edge = Sym2.mk (labels first) (labels second) ∧
        ParticleLinesIntersectAtAtom data first second (equiv edge).1 := by
  induction word generalizing completed with
  | nil =>
      have empty : completed = ∅ := parsed
      subst completed
      refine ⟨⟨Empty.elim, (fun atom => False.elim (Finset.notMem_empty _ atom.2)),
        (fun edge => Empty.elim edge), (fun atom => False.elim (Finset.notMem_empty _ atom.2))⟩,
        ?_⟩
      intro edge
      exact Empty.elim edge
  | cons pair word ih =>
      obtain ⟨earlier, atom, older, enabled, incident, rfl⟩ := parsed
      obtain ⟨oldEquiv, oldPairs⟩ := ih older
      let assign : Option (AlexanderCollisionWordEdge word) →
          RetainedSubmoleculeAtom data (insert atom earlier)
        | none => ⟨atom, Finset.mem_insert_self _ _⟩
        | some edge => ⟨(oldEquiv edge).1, Finset.mem_insert_of_mem (oldEquiv edge).2⟩
      have injective : Function.Injective assign := by
        intro first second same
        have values := congrArg Subtype.val same
        cases first with
        | none =>
            cases second with
            | none => rfl
            | some edge =>
                change atom = (oldEquiv edge).1 at values
                exact False.elim (enabled.2.1 (values.symm ▸ (oldEquiv edge).2))
        | some edge =>
            cases second with
            | none =>
                change (oldEquiv edge).1 = atom at values
                exact False.elim (enabled.2.1 (values ▸ (oldEquiv edge).2))
            | some other =>
                exact congrArg some (oldEquiv.injective (Subtype.ext values))
      have surjective : Function.Surjective assign := by
        intro target
        rcases Finset.mem_insert.mp target.2 with equal | member
        · exact ⟨none, Subtype.ext equal.symm⟩
        · refine ⟨some (oldEquiv.symm ⟨target.1, member⟩), ?_⟩
          apply Subtype.ext
          exact congrArg (fun value : RetainedSubmoleculeAtom data earlier => value.1)
            (oldEquiv.apply_symm_apply ⟨target.1, member⟩)
      refine ⟨Equiv.ofBijective assign ⟨injective, surjective⟩, ?_⟩
      intro edge
      cases edge with
      | none => exact incident
      | some old => exact oldPairs old

/-- The exact retained-atom count is a consequence of the genuine event
equivalence, not a substitute for that equivalence. -/
theorem AlexanderPrescribedWordParse.length_eq_card
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (parsed : AlexanderPrescribedWordParse data labels word completed) :
    word.length = completed.card := by
  obtain ⟨equiv, _pairs⟩ := parsed.exists_atomEquiv
  calc
    word.length = Fintype.card (AlexanderCollisionWordEdge word) :=
      (card_alexanderCollisionWordEdge word).symm
    _ = Fintype.card (RetainedSubmoleculeAtom data completed) := Fintype.card_congr equiv
    _ = completed.card := Fintype.card_coe completed

/-- No parsed collision word uses more events than ambient source atoms. -/
theorem AlexanderPrescribedWordParse.length_le_atomNumber
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (parsed : AlexanderPrescribedWordParse data labels word completed) :
    word.length ≤ data.incidence.atomNumber := by
  rw [parsed.length_eq_card]
  exact Finset.card_le_card (Finset.subset_univ completed)

end Boltzmann.HardSphere
