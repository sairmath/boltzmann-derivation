module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Exact link-family recovery for the actual finite component assembly

Initial links are a separate original carrier in Definition 3.1(3), printed
p. 26. The component reconstruction preceding (5.58) and used in (5.61),
printed pp. 52--53, requires actual carrier recovery, not only additivity of
counts. Here the recorded link embeddings of the genuine nonempty, nodup
list assembly form a dependent-sum equivalence.

The proof follows the actual singleton and cons constructors. Every union
link is read through the literal binary coproduct, and distinct component
slots are separated by its left/right injections. Empty component link
fibers remain in the family. No arbitrary assembly-state coherence,
cardinality equality, endpoint alignment, or partition hypothesis is
supplied. This does not yet assert canonical-part internality of the links,
coverage for arbitrary original marked molecules, or outer decoder
injectivity.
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

private theorem actualFiniteAssembly_linkFamily_bijective
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    Function.Bijective
      (fun entry : Σ part : {part // part ∈ parts},
          (definition514Equation561AllocatedComponent realization part.1
            ).data.incidence.Link =>
        (definition514Equation561FiniteAssemblyStateOfList realization
          parts hnonempty hnodup).linkEmbedding entry.1.1 entry.1.2 entry.2) := by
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
          · rintro ⟨⟨first, firstMember⟩, firstLink⟩
              ⟨⟨second, secondMember⟩, secondLink⟩ equal
            have firstEq : first = head := by simpa using firstMember
            have secondEq : second = head := by simpa using secondMember
            subst first
            subst second
            change firstLink = secondLink at equal
            cases equal
            rfl
          · intro link
            exact ⟨⟨⟨head, List.mem_cons_self⟩, link⟩, rfl⟩
      | cons second tail =>
          let tailState := definition514Equation561FiniteAssemblyStateOfList
            realization (second :: tail) (by simp) (List.nodup_cons.mp hnodup).2
          let whole := definition514Equation561FiniteAssemblyState_cons
            realization head (second :: tail) tailState (List.nodup_cons.mp hnodup).1
          let headMolecule := definition514Equation561AllocatedComponent realization head
          have tailBijective := ih (by simp) (List.nodup_cons.mp hnodup).2
          have headImage (member : head ∈ head :: second :: tail)
              (link : headMolecule.data.incidence.Link) :
              whole.linkEmbedding head member link =
                RawIncidence.inlLink headMolecule.data.incidence
                  tailState.molecule.data.incidence link := by
            simp [whole, definition514Equation561FiniteAssemblyState_cons]
            rfl
          have tailImage
              (part : Definition514Equation561Component rhs.classChoice)
              (member : part ∈ head :: second :: tail) (different : part ≠ head)
              (link : (definition514Equation561AllocatedComponent realization part
                ).data.incidence.Link) :
              whole.linkEmbedding part member link =
                RawIncidence.inrLink headMolecule.data.incidence
                  tailState.molecule.data.incidence
                  (tailState.linkEmbedding part
                    ((List.mem_cons.mp member).resolve_left different) link) := by
            simp [whole, definition514Equation561FiniteAssemblyState_cons, different]
            rfl
          change Function.Bijective
            (fun entry : Σ part : {part // part ∈ head :: second :: tail},
                (definition514Equation561AllocatedComponent realization part.1
                  ).data.incidence.Link =>
              whole.linkEmbedding entry.1.1 entry.1.2 entry.2)
          constructor
          · rintro ⟨⟨first, firstMember⟩, firstLink⟩
              ⟨⟨last, lastMember⟩, lastLink⟩ equal
            change whole.linkEmbedding first firstMember firstLink =
              whole.linkEmbedding last lastMember lastLink at equal
            by_cases firstHead : first = head
            · subst first
              by_cases lastHead : last = head
              · subst last
                rw [headImage, headImage] at equal
                have linkEq := (RawIncidence.inlLink headMolecule.data.incidence
                  tailState.molecule.data.incidence).injective equal
                cases linkEq
                rfl
              · rw [headImage, tailImage last lastMember lastHead] at equal
                exact False.elim ((RawIncidence.inlLink_ne_inrLink
                  headMolecule.data.incidence tailState.molecule.data.incidence
                  firstLink _) equal)
            · by_cases lastHead : last = head
              · subst last
                rw [tailImage first firstMember firstHead, headImage] at equal
                exact False.elim ((RawIncidence.inlLink_ne_inrLink
                  headMolecule.data.incidence tailState.molecule.data.incidence
                  lastLink _) equal.symm)
              · rw [tailImage first firstMember firstHead,
                  tailImage last lastMember lastHead] at equal
                have tailEqual := (RawIncidence.inrLink headMolecule.data.incidence
                  tailState.molecule.data.incidence).injective equal
                have entryEqual :
                    (⟨⟨first, (List.mem_cons.mp firstMember).resolve_left firstHead⟩,
                      firstLink⟩ :
                      Σ part : {part // part ∈ second :: tail},
                        (definition514Equation561AllocatedComponent realization part.1
                          ).data.incidence.Link) =
                    ⟨⟨last, (List.mem_cons.mp lastMember).resolve_left lastHead⟩,
                      lastLink⟩ :=
                  tailBijective.1 tailEqual
                exact congrArg
                  (fun entry : Σ part : {part // part ∈ second :: tail},
                      (definition514Equation561AllocatedComponent realization part.1
                        ).data.incidence.Link =>
                    (⟨⟨entry.1.1, List.mem_cons_of_mem head entry.1.2⟩, entry.2⟩ :
                      Σ part : {part // part ∈ head :: second :: tail},
                        (definition514Equation561AllocatedComponent realization part.1
                          ).data.incidence.Link)) entryEqual
          · intro link
            refine RawIncidence.disjointUnion_link_cases
              headMolecule.data.incidence tailState.molecule.data.incidence
              (fun target => ∃ entry :
                Σ part : {part // part ∈ head :: second :: tail},
                  (definition514Equation561AllocatedComponent realization part.1
                    ).data.incidence.Link,
                whole.linkEmbedding entry.1.1 entry.1.2 entry.2 = target)
              ?_ ?_ link
            · intro original
              exact ⟨⟨⟨head, List.mem_cons_self⟩, original⟩,
                headImage List.mem_cons_self original⟩
            · intro tailLink
              obtain ⟨⟨⟨part, member⟩, original⟩, equal⟩ := tailBijective.2 tailLink
              have different : part ≠ head := by
                intro same
                subst part
                exact (List.nodup_cons.mp hnodup).1 member
              refine ⟨⟨⟨part, List.mem_cons_of_mem head member⟩, original⟩, ?_⟩
              exact (tailImage part (List.mem_cons_of_mem head member)
                different original).trans
                  (congrArg (RawIncidence.inrLink headMolecule.data.incidence
                    tailState.molecule.data.incidence) equal)

/-- The dependent sum of all original link carriers, indexed by actual
membership in the displayed list, is exactly the actual assembled link
carrier. Its forward map is the previously recorded link embedding. -/
def definition514Equation561FiniteAssemblyLinkFamilyEquiv
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    (Σ part : {part // part ∈ parts},
      (definition514Equation561AllocatedComponent realization part.1
        ).data.incidence.Link) ≃
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup).molecule.data.incidence.Link :=
  Equiv.ofBijective
    (fun entry => (definition514Equation561FiniteAssemblyStateOfList realization
      parts hnonempty hnodup).linkEmbedding entry.1.1 entry.1.2 entry.2)
    (actualFiniteAssembly_linkFamily_bijective realization parts hnonempty hnodup)

/-- The carrier equivalence preserves the literal recorded component name
and original link; it is not obtained from a cardinality comparison. -/
@[simp]
theorem definition514Equation561FiniteAssemblyLinkFamilyEquiv_apply
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup)
    (entry : Σ part : {part // part ∈ parts},
      (definition514Equation561AllocatedComponent realization part.1
        ).data.incidence.Link) :
    definition514Equation561FiniteAssemblyLinkFamilyEquiv realization
        parts hnonempty hnodup entry =
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup).linkEmbedding entry.1.1 entry.1.2 entry.2 :=
  rfl

end

end Boltzmann.HardSphere
