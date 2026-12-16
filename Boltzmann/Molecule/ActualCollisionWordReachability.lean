module

public import Boltzmann.Molecule.ActualCollisionWordBranch

/-!
# Exact finite collision reachability and actual branch words

Locked source: arXiv:2408.07818v3, equation (1.14), Remark 3.24(1),
Definition 7.3 and Appendix A, printed pages 6, 33, 64 and 187.
The original existential-time strict C-collision relation is equivalent
to evaluation of a finite word of the actual ordered-distinct-line
branches. Membership in the composed partial-equivalence source retains
every successive contact-domain condition, with the first listed branch
executed first. The empty word is the identity on the entire carrier.

The equivalence is proved in both directions using the existing exact
single-step bridge. Thus the word implementation is not an additional
finite-word assumption or a replacement collision relation. No chronology,
selected physical-flow coverage, measurability or volume premise is used.
All original lines and their complementary coordinates are unchanged
except for the actual pair updates already specified by each branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set

noncomputable section

/-- Every admissible actual word is a finite path in the ORIGINAL genuine
collision relation. The zero-length path is included on the whole carrier. -/
theorem definition73ActualCollisionWordBranch_reachable
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (initial : Definition73LinePhaseConfiguration d M)
    (member : initial ∈ (definition73ActualCollisionWordBranch he word).source) :
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) initial
      (definition73ActualCollisionWordBranch he word initial) := by
  induction word generalizing initial with
  | nil => exact Relation.ReflTransGen.refl
  | cons pair rest ih =>
      change initial ∈ (definition73ActualCollisionBranch
          he pair.1.1 pair.1.2 pair.2).source ∧
        definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 initial ∈
          (definition73ActualCollisionWordBranch he rest).source at member
      have step := (definition73ActualCollisionStep_iff_exists_branch he initial
        (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 initial)).mpr
          ⟨pair.1.1, pair.1.2, pair.2, member.1, rfl⟩
      exact (ih _ member.2).head step

/-- Exact representation bridge: finite genuine strict collision paths
are precisely source-admissible evaluations of the actual branch words.
The existential original times are discharged by the proved single-step
selector identity, not by any new contact-time or finite-word hypothesis. -/
theorem definition73ActualCollision_reflTransGen_iff_exists_word
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (initial output : Definition73LinePhaseConfiguration d M) :
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) initial output ↔
      ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (definition73ActualCollisionWordBranch he word).source ∧
        output = definition73ActualCollisionWordBranch he word initial := by
  constructor
  · intro path
    refine Relation.ReflTransGen.head_induction_on path ?_ ?_
    · exact ⟨[], Set.mem_univ _, rfl⟩
    · intro firstInput nextInput step _ restWitness
      rcases (definition73ActualCollisionStep_iff_exists_branch
        he firstInput nextInput).mp step with ⟨first, second, distinct, member, update⟩
      rcases restWitness with ⟨rest, restMember, restOutput⟩
      refine ⟨⟨(first, second), distinct⟩ :: rest, ?_, ?_⟩
      · change firstInput ∈ (definition73ActualCollisionBranch
            he first second distinct).source ∧
          definition73ActualCollisionBranch he first second distinct firstInput ∈
            (definition73ActualCollisionWordBranch he rest).source
        exact ⟨member, update ▸ restMember⟩
      · change output = definition73ActualCollisionWordBranch he rest
          (definition73ActualCollisionBranch he first second distinct firstInput)
        exact restOutput.trans (congrArg
          (fun phases => definition73ActualCollisionWordBranch he rest phases) update)
  · rintro ⟨word, member, rfl⟩
    exact definition73ActualCollisionWordBranch_reachable he word initial member

end

end Boltzmann.Molecule
