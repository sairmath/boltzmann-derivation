module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Complete-component ownership in the actual finite assembly

The inverse component assembly in Proposition 5.16, (5.61)--(5.64),
locked paper pp. 52--53, must neither split a summand component nor merge
components belonging to different summands.  We prove both statements for
the recorded line embeddings of the actual nonempty nodup list recursion.

No incidence-coherence property is inferred from the abstract assembly-state
record.  The proof reduces its actual singleton and cons constructors;
the cons step uses the literal complete-component coproduct and the actual
branches of `definition514Equation561FiniteAssemblyConsLineEmbedding`.
Empty retained summands and atom-free particle lines remain permitted.
This is component ownership, not canonical single-root or decoder recovery.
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

private def definition514AssemblyOwnerPredicates
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    {parts : List (Definition514Equation561Component rhs.classChoice)}
    (state : Definition514Equation561FiniteAssemblyState realization parts) : Prop :=
  (∀ part (member : part ∈ parts)
      (first second : (definition514Equation561AllocatedComponent
        realization part).data.incidence.Line),
    definition57ExactComponentOfLine state.molecule
        (state.lineEmbedding part member first) =
      definition57ExactComponentOfLine state.molecule
        (state.lineEmbedding part member second) ↔
    definition57ExactComponentOfLine
        (definition514Equation561AllocatedComponent realization part) first =
      definition57ExactComponentOfLine
        (definition514Equation561AllocatedComponent realization part) second) ∧
  (∀ firstPart secondPart (firstMember : firstPart ∈ parts)
      (secondMember : secondPart ∈ parts), firstPart ≠ secondPart →
    ∀ (first : (definition514Equation561AllocatedComponent
        realization firstPart).data.incidence.Line)
      (second : (definition514Equation561AllocatedComponent
        realization secondPart).data.incidence.Line),
    definition57ExactComponentOfLine state.molecule
        (state.lineEmbedding firstPart firstMember first) ≠
      definition57ExactComponentOfLine state.molecule
        (state.lineEmbedding secondPart secondMember second))

private theorem definition514_actualFiniteAssembly_ownerPredicates
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    definition514AssemblyOwnerPredicates realization
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup) := by
  revert hnonempty hnodup
  induction parts with
  | nil =>
      intro hnonempty _
      exact False.elim (hnonempty rfl)
  | cons head tail ih =>
      intro hnonempty hnodup
      cases tail with
      | nil =>
          constructor
          · intro part member first second
            have equal : part = head := by simpa using member
            subst part
            rfl
          · intro firstPart secondPart firstMember secondMember different _ _
            have firstEqual : firstPart = head := by simpa using firstMember
            have secondEqual : secondPart = head := by simpa using secondMember
            exact False.elim (different (firstEqual.trans secondEqual.symm))
      | cons next tail =>
          let tailState := definition514Equation561FiniteAssemblyStateOfList
            realization (next :: tail) (by simp) (List.nodup_cons.1 hnodup).2
          have tailGood : definition514AssemblyOwnerPredicates realization tailState :=
            ih (by simp) (List.nodup_cons.1 hnodup).2
          let whole := definition514Equation561FiniteAssemblyState_cons
            realization head (next :: tail) tailState (List.nodup_cons.1 hnodup).1
          let headMolecule := definition514Equation561AllocatedComponent realization head
          let components := RawIncidence.disjointUnionComponentEquiv
            headMolecule.data.incidence tailState.molecule.data.incidence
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
              (line : (definition514Equation561AllocatedComponent
                realization part).data.incidence.Line) :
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
          have headOwner (member : head ∈ head :: next :: tail)
              (line : headMolecule.data.incidence.Line) :
              definition57ExactComponentOfLine whole.molecule
                  (whole.lineEmbedding head member line) =
                components (.inl (definition57ExactComponentOfLine headMolecule line)) := by
            rw [headImage member line]
            exact (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
              headMolecule.data.incidence tailState.molecule.data.incidence
              headMolecule.wellFormed.lineEndWellFormed
              tailState.molecule.wellFormed.lineEndWellFormed line).symm
          have tailOwner (part : Definition514Equation561Component rhs.classChoice)
              (member : part ∈ head :: next :: tail) (different : part ≠ head)
              (line : (definition514Equation561AllocatedComponent
                realization part).data.incidence.Line) :
              definition57ExactComponentOfLine whole.molecule
                  (whole.lineEmbedding part member line) =
                components (.inr (definition57ExactComponentOfLine tailState.molecule
                  (tailState.lineEmbedding part
                    ((List.mem_cons.1 member).resolve_left different) line))) := by
            rw [tailImage part member different line]
            exact (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inr
              headMolecule.data.incidence tailState.molecule.data.incidence
              headMolecule.wellFormed.lineEndWellFormed
              tailState.molecule.wellFormed.lineEndWellFormed _).symm
          change definition514AssemblyOwnerPredicates realization whole
          constructor
          · intro part member first second
            by_cases equal : part = head
            · subst part
              rw [headOwner member first, headOwner member second]
              constructor
              · intro owners
                exact Sum.inl.inj (components.injective owners)
              · intro owners
                exact congrArg (fun owner => components (.inl owner)) owners
            · rw [tailOwner part member equal first, tailOwner part member equal second]
              have original := tailGood.1 part
                ((List.mem_cons.1 member).resolve_left equal) first second
              constructor
              · intro owners
                exact original.mp (Sum.inr.inj (components.injective owners))
              · intro owners
                exact congrArg (fun owner => components (.inr owner))
                  (original.mpr owners)
          · intro firstPart secondPart firstMember secondMember different first second
            by_cases firstEqual : firstPart = head
            · subst firstPart
              have secondDifferent : secondPart ≠ head := Ne.symm different
              rw [headOwner firstMember first,
                tailOwner secondPart secondMember secondDifferent second]
              intro owners
              have impossible := components.injective owners
              cases impossible
            · by_cases secondEqual : secondPart = head
              · subst secondPart
                rw [tailOwner firstPart firstMember firstEqual first,
                  headOwner secondMember second]
                intro owners
                have impossible := components.injective owners
                cases impossible
              · rw [tailOwner firstPart firstMember firstEqual first,
                  tailOwner secondPart secondMember secondEqual second]
                intro owners
                exact tailGood.2 firstPart secondPart
                  ((List.mem_cons.1 firstMember).resolve_left firstEqual)
                  ((List.mem_cons.1 secondMember).resolve_left secondEqual)
                  different first second (Sum.inr.inj (components.injective owners))

/-- Two lines in one original part have the same complete-component owner
exactly when their recorded images in the actual finite assembly do. -/
theorem definition514Equation561FiniteAssembly_componentOwner_eq_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup)
    (part : Definition514Equation561Component rhs.classChoice) (member : part ∈ parts)
    (first second : (definition514Equation561AllocatedComponent
      realization part).data.incidence.Line) :
    let state := definition514Equation561FiniteAssemblyStateOfList
      realization parts hnonempty hnodup
    definition57ExactComponentOfLine state.molecule
        (state.lineEmbedding part member first) =
      definition57ExactComponentOfLine state.molecule
        (state.lineEmbedding part member second) ↔
    definition57ExactComponentOfLine
        (definition514Equation561AllocatedComponent realization part) first =
      definition57ExactComponentOfLine
        (definition514Equation561AllocatedComponent realization part) second :=
  (definition514_actualFiniteAssembly_ownerPredicates realization
    parts hnonempty hnodup).1 part member first second

/-- Lines from distinct original parts never share a complete-component
owner in the actual assembly, including atom-free lines and empty summands. -/
theorem definition514Equation561FiniteAssembly_componentOwner_ne
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup)
    (firstPart secondPart : Definition514Equation561Component rhs.classChoice)
    (firstMember : firstPart ∈ parts) (secondMember : secondPart ∈ parts)
    (different : firstPart ≠ secondPart)
    (first : (definition514Equation561AllocatedComponent
      realization firstPart).data.incidence.Line)
    (second : (definition514Equation561AllocatedComponent
      realization secondPart).data.incidence.Line) :
    let state := definition514Equation561FiniteAssemblyStateOfList
      realization parts hnonempty hnodup
    definition57ExactComponentOfLine state.molecule
        (state.lineEmbedding firstPart firstMember first) ≠
      definition57ExactComponentOfLine state.molecule
        (state.lineEmbedding secondPart secondMember second) :=
  (definition514_actualFiniteAssembly_ownerPredicates realization
    parts hnonempty hnodup).2 firstPart secondPart firstMember secondMember
      different first second

end

end Boltzmann.HardSphere
