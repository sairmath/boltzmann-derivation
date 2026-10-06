module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Root-line transport and full line coverage of the actual finite assembly

Source: locked `2408.07818v3`, Proposition 5.16, printed pp. 49–54,
especially the actual component family in (5.61)–(5.64), pp. 52–53.

Root status is preserved and reflected by induction on the actual nonempty
nodup list construction.  Joint coverage follows from the literal folded
label carrier and the recorded label square, not from a cardinality count.
The results retain empty summands and atom-free lines and make no assertion
about component ownership or canonical discarded-root classification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- Every recorded line embedding of the actual list recursion preserves
and reflects the original root sentinel. -/
theorem definition514Equation561FiniteAssembly_lineEmbedding_isRootLine_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    ∀ part (member : part ∈ parts)
      (line : (definition514Equation561AllocatedComponent realization part
        ).data.incidence.Line),
    let state := definition514Equation561FiniteAssemblyStateOfList
      realization parts hnonempty hnodup
    state.molecule.data.layers.IsRootLine (state.lineEmbedding part member line) ↔
      (definition514Equation561AllocatedComponent realization part
        ).data.layers.IsRootLine line := by
  revert hnonempty hnodup
  induction parts with
  | nil =>
      intro hnonempty _
      exact False.elim (hnonempty rfl)
  | cons head tail ih =>
      intro hnonempty hnodup
      cases tail with
      | nil =>
          intro part member line
          have equal : part = head := by simpa using member
          subst part
          rfl
      | cons next tail =>
          let tailState := definition514Equation561FiniteAssemblyStateOfList
            realization (next :: tail) (by simp) (List.nodup_cons.1 hnodup).2
          have tailGood := ih (by simp) (List.nodup_cons.1 hnodup).2
          let whole := definition514Equation561FiniteAssemblyState_cons
            realization head (next :: tail) tailState (List.nodup_cons.1 hnodup).1
          let headMolecule := definition514Equation561AllocatedComponent realization head
          have boundsEq : headMolecule.data.layers.bounds =
              tailState.molecule.data.layers.bounds := by
            rw [definition514Equation561AllocatedComponent_bounds, tailState.bounds_eq]
          have headImage (member : head ∈ head :: next :: tail)
              (line : headMolecule.data.incidence.Line) :
              whole.lineEmbedding head member line =
                RawIncidence.inlLine headMolecule.data.incidence
                  tailState.molecule.data.incidence line := by
            change (definition514Equation561FiniteAssemblyConsLineEmbedding
              realization head (next :: tail) tailState whole.molecule rfl
              head member) line = _
            simp [definition514Equation561FiniteAssemblyConsLineEmbedding]
            rfl
          have tailImage (part : Definition514Equation561Component rhs.classChoice)
              (member : part ∈ head :: next :: tail) (different : part ≠ head)
              (line : (definition514Equation561AllocatedComponent realization part
                ).data.incidence.Line) :
              whole.lineEmbedding part member line =
                RawIncidence.inrLine headMolecule.data.incidence
                  tailState.molecule.data.incidence
                  (tailState.lineEmbedding part
                    ((List.mem_cons.1 member).resolve_left different) line) := by
            change (definition514Equation561FiniteAssemblyConsLineEmbedding
              realization head (next :: tail) tailState whole.molecule rfl
              part member) line = _
            simp [definition514Equation561FiniteAssemblyConsLineEmbedding, different]
            rfl
          intro part member line
          change whole.molecule.data.layers.IsRootLine
              (whole.lineEmbedding part member line) ↔ _
          by_cases equal : part = head
          · subst part
            rw [headImage member line]
            change (MoleculeData.disjointUnionLayers headMolecule.data
              tailState.molecule.data boundsEq).IsRootLine
                (RawIncidence.inlLine headMolecule.data.incidence
                  tailState.molecule.data.incidence line) ↔ _
            unfold LayerData.IsRootLine
            rw [MoleculeData.disjointUnionLayers_finishLayer_inl]
            rfl
          · rw [tailImage part member equal line]
            change (MoleculeData.disjointUnionLayers headMolecule.data
              tailState.molecule.data boundsEq).IsRootLine
                (RawIncidence.inrLine headMolecule.data.incidence
                  tailState.molecule.data.incidence
                  (tailState.lineEmbedding part
                    ((List.mem_cons.1 member).resolve_left equal) line)) ↔ _
            unfold LayerData.IsRootLine
            rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
            exact (FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm _).trans
              (tailGood part ((List.mem_cons.1 member).resolve_left equal) line)

/-- Every line of the actual list assembly lies in a recorded component
image.  The witness is obtained from its literal label, with all original
component membership and line identities retained. -/
theorem definition514Equation561FiniteAssembly_lineEmbedding_jointly_surjective
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup)
    (line : (definition514Equation561FiniteAssemblyStateOfList realization
      parts hnonempty hnodup).molecule.data.incidence.Line) :
    ∃ part, ∃ member : part ∈ parts,
      ∃ original : (definition514Equation561AllocatedComponent realization part
        ).data.incidence.Line,
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup).lineEmbedding part member original = line := by
  let state := definition514Equation561FiniteAssemblyStateOfList
    realization parts hnonempty hnodup
  have labelMem : state.molecule.labels line ∈ state.molecule.labels.labelSet :=
    (state.molecule.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  have foldMembership (sets : List (Finset ℕ)) (value : ℕ) :
      value ∈ sets.foldr (· ∪ ·) ∅ ↔ ∃ set ∈ sets, value ∈ set := by
    induction sets with
    | nil => simp
    | cons head tail ih =>
        simp only [List.foldr_cons, Finset.mem_union, ih]
        constructor
        · intro member
          rcases member with atHead | ⟨set, atTail, inSet⟩
          · exact ⟨head, List.mem_cons_self, atHead⟩
          · exact ⟨set, List.mem_cons_of_mem _ atTail, inSet⟩
        · rintro ⟨set, member, inSet⟩
          rcases List.mem_cons.mp member with rfl | atTail
          · exact Or.inl inSet
          · exact Or.inr ⟨set, atTail, inSet⟩
  rw [state.labelSet_eq, foldMembership] at labelMem
  obtain ⟨carrier, inMap, labelMem⟩ := labelMem
  obtain ⟨part, member, rfl⟩ := List.mem_map.mp inMap
  obtain ⟨original, labelEq⟩ :=
    ((definition514Equation561AllocatedComponent realization part
      ).labels.mem_labelSet _).mp labelMem
  refine ⟨part, member, original, state.molecule.labels.injective ?_⟩
  rw [state.lineEmbedding_label]
  exact labelEq

/-- Root status under the actual globally recorded component embedding. -/
theorem definition514Equation561AssembledComponentLineEmbedding_isRootLine_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (line : (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Line) :
    (definition514Equation561AssembledMolecule realization).data.layers.IsRootLine
        (definition514Equation561AssembledComponentLineEmbedding
          realization part line) ↔
      (definition514Equation561AllocatedComponent realization part
        ).data.layers.IsRootLine line := by
  exact definition514Equation561FiniteAssembly_lineEmbedding_isRootLine_iff
    realization rhs.componentOrder (definition514Equation561ComponentOrder_nonempty rhs)
    rhs.componentOrder_nodup part (by
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part) line

/-- All lines of the actual complete assembly are covered by its original
allocated component embeddings, including atom-free lines. -/
theorem definition514Equation561AssembledComponentLineEmbedding_jointly_surjective
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : (definition514Equation561AssembledMolecule realization
      ).data.incidence.Line) :
    ∃ part, ∃ original : (definition514Equation561AllocatedComponent realization part
        ).data.incidence.Line,
      definition514Equation561AssembledComponentLineEmbedding
        realization part original = line := by
  obtain ⟨part, _member, original, equal⟩ :=
    definition514Equation561FiniteAssembly_lineEmbedding_jointly_surjective
      realization rhs.componentOrder (definition514Equation561ComponentOrder_nonempty rhs)
      rhs.componentOrder_nodup line
  exact ⟨part, original, equal⟩

end

end Boltzmann.HardSphere
