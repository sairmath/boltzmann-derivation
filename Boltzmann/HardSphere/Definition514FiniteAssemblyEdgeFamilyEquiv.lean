module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Exact edge-family recovery for the actual finite component assembly

The component reconstruction preceding (5.58) and used in (5.61), printed
pp. 52--53 of the locked paper, requires actual carrier recovery, not only
additivity of carrier counts. Here the recorded edge embeddings of the
genuine nonempty, nodup list assembly form a dependent-sum equivalence.

The proof follows the actual singleton and cons constructors. Every union
edge is read through the literal binary coproduct, and distinct component
slots are separated by its left/right injections. Empty component edge
fibers remain in the family. No arbitrary assembly-state coherence,
cardinality equality, incidence alignment, or partition hypothesis is
supplied. This is an edge-carrier theorem, not a full ambient molecule
isomorphism, a source initial-link partition, or outer decoder injectivity.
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

private theorem actualFiniteAssembly_edgeFamily_bijective
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    Function.Bijective
      (fun entry : Σ part : {part // part ∈ parts},
          (definition514Equation561AllocatedComponent realization part.1
            ).data.incidence.Edge =>
        (definition514Equation561FiniteAssemblyStateOfList realization
          parts hnonempty hnodup).edgeEmbedding entry.1.1 entry.1.2 entry.2) := by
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
          · rintro ⟨⟨first, firstMember⟩, firstEdge⟩
              ⟨⟨second, secondMember⟩, secondEdge⟩ equal
            have firstEq : first = head := by simpa using firstMember
            have secondEq : second = head := by simpa using secondMember
            subst first
            subst second
            change firstEdge = secondEdge at equal
            cases equal
            rfl
          · intro edge
            exact ⟨⟨⟨head, List.mem_cons_self⟩, edge⟩, rfl⟩
      | cons second tail =>
          let tailState := definition514Equation561FiniteAssemblyStateOfList
            realization (second :: tail) (by simp) (List.nodup_cons.mp hnodup).2
          let whole := definition514Equation561FiniteAssemblyState_cons
            realization head (second :: tail) tailState (List.nodup_cons.mp hnodup).1
          let headMolecule := definition514Equation561AllocatedComponent realization head
          have tailBijective := ih (by simp) (List.nodup_cons.mp hnodup).2
          have headImage (member : head ∈ head :: second :: tail)
              (edge : headMolecule.data.incidence.Edge) :
              whole.edgeEmbedding head member edge =
                RawIncidence.inlEdge headMolecule.data.incidence
                  tailState.molecule.data.incidence edge := by
            simp [whole, definition514Equation561FiniteAssemblyState_cons]
            rfl
          have tailImage
              (part : Definition514Equation561Component rhs.classChoice)
              (member : part ∈ head :: second :: tail) (different : part ≠ head)
              (edge : (definition514Equation561AllocatedComponent realization part
                ).data.incidence.Edge) :
              whole.edgeEmbedding part member edge =
                RawIncidence.inrEdge headMolecule.data.incidence
                  tailState.molecule.data.incidence
                  (tailState.edgeEmbedding part
                    ((List.mem_cons.mp member).resolve_left different) edge) := by
            simp [whole, definition514Equation561FiniteAssemblyState_cons, different]
            rfl
          change Function.Bijective
            (fun entry : Σ part : {part // part ∈ head :: second :: tail},
                (definition514Equation561AllocatedComponent realization part.1
                  ).data.incidence.Edge =>
              whole.edgeEmbedding entry.1.1 entry.1.2 entry.2)
          constructor
          · rintro ⟨⟨first, firstMember⟩, firstEdge⟩
              ⟨⟨last, lastMember⟩, lastEdge⟩ equal
            change whole.edgeEmbedding first firstMember firstEdge =
              whole.edgeEmbedding last lastMember lastEdge at equal
            by_cases firstHead : first = head
            · subst first
              by_cases lastHead : last = head
              · subst last
                rw [headImage, headImage] at equal
                have edgeEq := (RawIncidence.inlEdge headMolecule.data.incidence
                  tailState.molecule.data.incidence).injective equal
                cases edgeEq
                rfl
              · rw [headImage, tailImage last lastMember lastHead] at equal
                exact False.elim ((RawIncidence.inlEdge_ne_inrEdge
                  headMolecule.data.incidence tailState.molecule.data.incidence
                  firstEdge _) equal)
            · by_cases lastHead : last = head
              · subst last
                rw [tailImage first firstMember firstHead, headImage] at equal
                exact False.elim ((RawIncidence.inlEdge_ne_inrEdge
                  headMolecule.data.incidence tailState.molecule.data.incidence
                  lastEdge _) equal.symm)
              · rw [tailImage first firstMember firstHead,
                  tailImage last lastMember lastHead] at equal
                have tailEqual := (RawIncidence.inrEdge headMolecule.data.incidence
                  tailState.molecule.data.incidence).injective equal
                have entryEqual :
                    (⟨⟨first, (List.mem_cons.mp firstMember).resolve_left firstHead⟩,
                      firstEdge⟩ :
                      Σ part : {part // part ∈ second :: tail},
                        (definition514Equation561AllocatedComponent realization part.1
                          ).data.incidence.Edge) =
                    ⟨⟨last, (List.mem_cons.mp lastMember).resolve_left lastHead⟩,
                      lastEdge⟩ :=
                  tailBijective.1 tailEqual
                exact congrArg
                  (fun entry : Σ part : {part // part ∈ second :: tail},
                      (definition514Equation561AllocatedComponent realization part.1
                        ).data.incidence.Edge =>
                    (⟨⟨entry.1.1, List.mem_cons_of_mem head entry.1.2⟩, entry.2⟩ :
                      Σ part : {part // part ∈ head :: second :: tail},
                        (definition514Equation561AllocatedComponent realization part.1
                          ).data.incidence.Edge)) entryEqual
          · intro edge
            refine RawIncidence.disjointUnion_edge_cases
              headMolecule.data.incidence tailState.molecule.data.incidence
              (fun target => ∃ entry :
                Σ part : {part // part ∈ head :: second :: tail},
                  (definition514Equation561AllocatedComponent realization part.1
                    ).data.incidence.Edge,
                whole.edgeEmbedding entry.1.1 entry.1.2 entry.2 = target)
              ?_ ?_ edge
            · intro original
              exact ⟨⟨⟨head, List.mem_cons_self⟩, original⟩,
                headImage List.mem_cons_self original⟩
            · intro tailEdge
              obtain ⟨⟨⟨part, member⟩, original⟩, equal⟩ := tailBijective.2 tailEdge
              have different : part ≠ head := by
                intro same
                subst part
                exact (List.nodup_cons.mp hnodup).1 member
              refine ⟨⟨⟨part, List.mem_cons_of_mem head member⟩, original⟩, ?_⟩
              exact (tailImage part (List.mem_cons_of_mem head member)
                different original).trans
                  (congrArg (RawIncidence.inrEdge headMolecule.data.incidence
                    tailState.molecule.data.incidence) equal)

/-- The dependent sum of all original edge carriers, indexed by actual
membership in the displayed list, is exactly the actual assembled edge
carrier. Its forward map is the previously recorded edge embedding. -/
def definition514Equation561FiniteAssemblyEdgeFamilyEquiv
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    (Σ part : {part // part ∈ parts},
      (definition514Equation561AllocatedComponent realization part.1
        ).data.incidence.Edge) ≃
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup).molecule.data.incidence.Edge :=
  Equiv.ofBijective
    (fun entry => (definition514Equation561FiniteAssemblyStateOfList realization
      parts hnonempty hnodup).edgeEmbedding entry.1.1 entry.1.2 entry.2)
    (actualFiniteAssembly_edgeFamily_bijective realization parts hnonempty hnodup)

/-- The carrier equivalence preserves the literal recorded component name
and original edge; it is not obtained from a cardinality comparison. -/
@[simp]
theorem definition514Equation561FiniteAssemblyEdgeFamilyEquiv_apply
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup)
    (entry : Σ part : {part // part ∈ parts},
      (definition514Equation561AllocatedComponent realization part.1
        ).data.incidence.Edge) :
    definition514Equation561FiniteAssemblyEdgeFamilyEquiv realization
        parts hnonempty hnodup entry =
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup).edgeEmbedding entry.1.1 entry.1.2 entry.2 :=
  rfl

end

end Boltzmann.HardSphere
