module

public import Boltzmann.HardSphere.AlexanderWordObservationMolecule
public import Boltzmann.HardSphere.AlexanderPrescribedWordParse

/-!
# The actual finite word parses its own constructed source molecule

Chronological word positions are fresh collision atoms. Every proper
descendant has an earlier position, and both physical participants have
actual ports at their atom. These facts prove the EXISTING prescribed parse
on the full atom carrier, without an ambient source or a parse premise.
This allows reuse of the already proved physical prefix realization APIs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical
open scoped NNReal

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

/-- Every participating label has an actual port at its literal occurrence. -/
theorem atomOnLine_of_mem_visits (i : Fin N) (a : Fin word.length) (member : a ∈ visits word i) :
    (incidence word).AtomOnLine ⟨a⟩ ⟨i⟩ := by
  let p := portAt word i a member false
  refine ⟨portNaming word p, ?_, ?_⟩
  · exact (portAtom_named word p).trans (by simp [p, portAt, portAtom])
  · exact (congrArg (incidence word).lineOfEdge (portEdge_named word p)).trans
      (lineOfEdge_named word (portEdge word p))

/-- Every strict source descendant has a strictly earlier literal position. -/
theorem precedes_rank_lt {child parent : (incidence word).Atom}
    (chain : (incidence word).Precedes child parent) : child.val < parent.val := by
  change Relation.TransGen (incidence word).Parent parent child at chain
  induction chain with
  | single step => exact parent_rank_lt word step
  | tail _ step earlier => exact (parent_rank_lt word step).trans earlier

private theorem parse_reverse_ofFn (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence)
    {K : ℕ} (atoms : Fin K → data.incidence.Atom)
    (pairs : Fin K → AlexanderBackwardPair data.incidence.lineCount)
    (injective : Function.Injective atoms)
    (allC : ∀ k, data.incidence.atomKind (atoms k) = .C)
    (prior : ∀ k child, child ∈ properDescendantsOf data (atoms k) →
      ∃ j : Fin K, j < k ∧ atoms j = child)
    (incident : ∀ k, NormalizedParticlePairIntersectsAtAtom data labels
      (distinctParticlePair (pairs k).1.1 (pairs k).1.2 (ne_of_lt (pairs k).2)) (atoms k)) :
    AlexanderPrescribedWordParse data labels (List.ofFn pairs).reverse (Finset.univ.image atoms) := by
  induction K with
  | zero => simp [AlexanderPrescribedWordParse]
  | succ K ih =>
      let olderAtoms : Fin K → data.incidence.Atom := fun j => atoms j.castSucc
      let olderPairs : Fin K → AlexanderBackwardPair data.incidence.lineCount := fun j => pairs j.castSucc
      have olderInjective : Function.Injective olderAtoms := by
        intro j k same
        exact Fin.ext (congrArg (fun index : Fin (K + 1) => index.val) (injective same))
      have olderPrior : ∀ k child, child ∈ properDescendantsOf data (olderAtoms k) →
          ∃ j : Fin K, j < k ∧ olderAtoms j = child := by
        intro k child member
        obtain ⟨j, before, equal⟩ := prior k.castSucc child member
        let old : Fin K := ⟨j.val, (show j.val < k.val from before).trans k.isLt⟩
        exact ⟨old, before, equal⟩
      have parsed := ih olderAtoms olderPairs olderInjective (fun k => allC k.castSucc)
        olderPrior (fun k => incident k.castSucc)
      have fresh : atoms (Fin.last K) ∉ Finset.univ.image olderAtoms := by
        intro member
        obtain ⟨j, _member, same⟩ := Finset.mem_image.mp member
        have index := congrArg Fin.val (injective same)
        exact (ne_of_lt j.isLt) index
      have descendants : properDescendantsOf data (atoms (Fin.last K)) ⊆
          Finset.univ.image olderAtoms := by
        intro child member
        obtain ⟨j, before, equal⟩ := prior (Fin.last K) child member
        let old : Fin K := ⟨j.val, before⟩
        exact Finset.mem_image.mpr ⟨old, Finset.mem_univ _, equal⟩
      have complete : Finset.univ.image atoms = insert (atoms (Fin.last K))
          (Finset.univ.image olderAtoms) := by
        apply Finset.ext
        intro a
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨k, rfl⟩
          refine Fin.lastCases ?_ (fun j => ?_) k
          · exact Or.inl rfl
          · exact Or.inr ⟨j, rfl⟩
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨Fin.last K, rfl⟩
          · exact ⟨j.castSucc, rfl⟩
      rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append]
      exact ⟨Finset.univ.image olderAtoms, atoms (Fin.last K), parsed,
        ⟨allC _, fresh, descendants⟩, incident _, complete⟩

/-- Literal chronological pairs enumerate exactly the reversed input word. -/
theorem ofFn_pairAt : List.ofFn (pairAt word) = word.reverse := by
  apply List.ext_getElem <;> simp [pairAt]

variable {d : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {S : ℝ≥0}
  (actual : ActualBackwardCollisionWord ε γ S word)
  (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0)

/-- The original unordered particle pair meets at its own actual word atom. -/
theorem pair_intersects (a : Fin word.length) :
    NormalizedParticlePairIntersectsAtAtom (observationMolecule actual ell positive tau)
      (lineLabels word)
      (distinctParticlePair (pairAt word a).1.1 (pairAt word a).1.2 (ne_of_lt (pairAt word a).2)) ⟨a⟩ := by
  refine ⟨⟨(pairAt word a).1.1⟩, ⟨(pairAt word a).1.2⟩, rfl, ?_, ?_⟩
  · exact atomOnLine_of_mem_visits word _ a (by simp)
  · exact atomOnLine_of_mem_visits word _ a (by simp)

/-- The EXISTING full-word prescribed parse is constructed for the actual
word's own source molecule. Its completed carrier is ALL literal atoms;
source well-formedness or a parse is not added as a hypothesis. -/
theorem selfParse : AlexanderPrescribedWordParse
    (observationMolecule actual ell positive tau) (lineLabels word) word Finset.univ := by
  let atoms : Fin word.length → (incidence word).Atom := fun k => ⟨k⟩
  have injective : Function.Injective atoms := by
    intro k l same
    exact congrArg Identity.val same
  have prior : ∀ k child,
      child ∈ properDescendantsOf (observationMolecule actual ell positive tau) (atoms k) →
      ∃ j : Fin word.length, j < k ∧ atoms j = child := by
    intro k child member
    obtain ⟨different, descendant⟩ := (mem_properDescendantsOf _ _ _).mp member
    have strict := ((incidence word).isDescendant_iff_eq_or_precedes child (atoms k)).mp descendant
    exact ⟨child.val, precedes_rank_lt word (strict.resolve_left different), rfl⟩
  have parsed := parse_reverse_ofFn (observationMolecule actual ell positive tau) (lineLabels word)
    atoms (pairAt word) injective (fun _ => rfl) prior (pair_intersects word actual ell positive tau)
  have full : Finset.univ.image atoms = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    exact Finset.mem_image.mpr ⟨a.val, Finset.mem_univ _, rfl⟩
  simpa only [ofFn_pairAt, List.reverse_reverse, full] using parsed

end Boltzmann.HardSphere.AlexanderWordIncidence
