module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Exact port-family recovery for the actual finite component assembly

The component reconstruction preceding (5.58) and used in (5.61), printed
pp. 52--53 of the locked paper, requires actual carrier recovery, not only
additivity of carrier counts. Here the recorded port embeddings of the
genuine nonempty, nodup list assembly form a dependent-sum equivalence.

The proof follows the actual singleton and cons constructors. Every union
port is read through the literal binary coproduct, and distinct component
slots are separated by its left/right injections. Empty component port
fibers remain in the family. No arbitrary assembly-state coherence,
cardinality equality, incidence alignment, or partition hypothesis is
supplied. This is a port-carrier theorem, not a full ambient molecule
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

private theorem actualFiniteAssembly_portFamily_bijective
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    Function.Bijective
      (fun entry : Σ part : {part // part ∈ parts},
          (definition514Equation561AllocatedComponent realization part.1
            ).data.incidence.Port =>
        (definition514Equation561FiniteAssemblyStateOfList realization
          parts hnonempty hnodup).portEmbedding entry.1.1 entry.1.2 entry.2) := by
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
          · rintro ⟨⟨first, firstMember⟩, firstPort⟩
              ⟨⟨second, secondMember⟩, secondPort⟩ equal
            have firstEq : first = head := by simpa using firstMember
            have secondEq : second = head := by simpa using secondMember
            subst first
            subst second
            change firstPort = secondPort at equal
            cases equal
            rfl
          · intro port
            exact ⟨⟨⟨head, List.mem_cons_self⟩, port⟩, rfl⟩
      | cons second tail =>
          let tailState := definition514Equation561FiniteAssemblyStateOfList
            realization (second :: tail) (by simp) (List.nodup_cons.mp hnodup).2
          let whole := definition514Equation561FiniteAssemblyState_cons
            realization head (second :: tail) tailState (List.nodup_cons.mp hnodup).1
          let headMolecule := definition514Equation561AllocatedComponent realization head
          have tailBijective := ih (by simp) (List.nodup_cons.mp hnodup).2
          have headImage (member : head ∈ head :: second :: tail)
              (port : headMolecule.data.incidence.Port) :
              whole.portEmbedding head member port =
                RawIncidence.inlPort headMolecule.data.incidence
                  tailState.molecule.data.incidence port := by
            simp [whole, definition514Equation561FiniteAssemblyState_cons]
            rfl
          have tailImage
              (part : Definition514Equation561Component rhs.classChoice)
              (member : part ∈ head :: second :: tail) (different : part ≠ head)
              (port : (definition514Equation561AllocatedComponent realization part
                ).data.incidence.Port) :
              whole.portEmbedding part member port =
                RawIncidence.inrPort headMolecule.data.incidence
                  tailState.molecule.data.incidence
                  (tailState.portEmbedding part
                    ((List.mem_cons.mp member).resolve_left different) port) := by
            simp [whole, definition514Equation561FiniteAssemblyState_cons, different]
            rfl
          change Function.Bijective
            (fun entry : Σ part : {part // part ∈ head :: second :: tail},
                (definition514Equation561AllocatedComponent realization part.1
                  ).data.incidence.Port =>
              whole.portEmbedding entry.1.1 entry.1.2 entry.2)
          constructor
          · rintro ⟨⟨first, firstMember⟩, firstPort⟩
              ⟨⟨last, lastMember⟩, lastPort⟩ equal
            change whole.portEmbedding first firstMember firstPort =
              whole.portEmbedding last lastMember lastPort at equal
            by_cases firstHead : first = head
            · subst first
              by_cases lastHead : last = head
              · subst last
                rw [headImage, headImage] at equal
                have portEq := (RawIncidence.inlPort headMolecule.data.incidence
                  tailState.molecule.data.incidence).injective equal
                cases portEq
                rfl
              · rw [headImage, tailImage last lastMember lastHead] at equal
                exact False.elim ((RawIncidence.inlPort_ne_inrPort
                  headMolecule.data.incidence tailState.molecule.data.incidence
                  firstPort _) equal)
            · by_cases lastHead : last = head
              · subst last
                rw [tailImage first firstMember firstHead, headImage] at equal
                exact False.elim ((RawIncidence.inlPort_ne_inrPort
                  headMolecule.data.incidence tailState.molecule.data.incidence
                  lastPort _) equal.symm)
              · rw [tailImage first firstMember firstHead,
                  tailImage last lastMember lastHead] at equal
                have tailEqual := (RawIncidence.inrPort headMolecule.data.incidence
                  tailState.molecule.data.incidence).injective equal
                have entryEqual :
                    (⟨⟨first, (List.mem_cons.mp firstMember).resolve_left firstHead⟩,
                      firstPort⟩ :
                      Σ part : {part // part ∈ second :: tail},
                        (definition514Equation561AllocatedComponent realization part.1
                          ).data.incidence.Port) =
                    ⟨⟨last, (List.mem_cons.mp lastMember).resolve_left lastHead⟩,
                      lastPort⟩ :=
                  tailBijective.1 tailEqual
                exact congrArg
                  (fun entry : Σ part : {part // part ∈ second :: tail},
                      (definition514Equation561AllocatedComponent realization part.1
                        ).data.incidence.Port =>
                    (⟨⟨entry.1.1, List.mem_cons_of_mem head entry.1.2⟩, entry.2⟩ :
                      Σ part : {part // part ∈ head :: second :: tail},
                        (definition514Equation561AllocatedComponent realization part.1
                          ).data.incidence.Port)) entryEqual
          · intro port
            refine RawIncidence.disjointUnion_port_cases
              headMolecule.data.incidence tailState.molecule.data.incidence
              (fun target => ∃ entry :
                Σ part : {part // part ∈ head :: second :: tail},
                  (definition514Equation561AllocatedComponent realization part.1
                    ).data.incidence.Port,
                whole.portEmbedding entry.1.1 entry.1.2 entry.2 = target)
              ?_ ?_ port
            · intro original
              exact ⟨⟨⟨head, List.mem_cons_self⟩, original⟩,
                headImage List.mem_cons_self original⟩
            · intro tailPort
              obtain ⟨⟨⟨part, member⟩, original⟩, equal⟩ := tailBijective.2 tailPort
              have different : part ≠ head := by
                intro same
                subst part
                exact (List.nodup_cons.mp hnodup).1 member
              refine ⟨⟨⟨part, List.mem_cons_of_mem head member⟩, original⟩, ?_⟩
              exact (tailImage part (List.mem_cons_of_mem head member)
                different original).trans
                  (congrArg (RawIncidence.inrPort headMolecule.data.incidence
                    tailState.molecule.data.incidence) equal)

/-- The dependent sum of all original port carriers, indexed by actual
membership in the displayed list, is exactly the actual assembled port
carrier. Its forward map is the previously recorded port embedding. -/
def definition514Equation561FiniteAssemblyPortFamilyEquiv
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    (Σ part : {part // part ∈ parts},
      (definition514Equation561AllocatedComponent realization part.1
        ).data.incidence.Port) ≃
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup).molecule.data.incidence.Port :=
  Equiv.ofBijective
    (fun entry => (definition514Equation561FiniteAssemblyStateOfList realization
      parts hnonempty hnodup).portEmbedding entry.1.1 entry.1.2 entry.2)
    (actualFiniteAssembly_portFamily_bijective realization parts hnonempty hnodup)

/-- The carrier equivalence preserves the literal recorded component name
and original port; it is not obtained from a cardinality comparison. -/
@[simp]
theorem definition514Equation561FiniteAssemblyPortFamilyEquiv_apply
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup)
    (entry : Σ part : {part // part ∈ parts},
      (definition514Equation561AllocatedComponent realization part.1
        ).data.incidence.Port) :
    definition514Equation561FiniteAssemblyPortFamilyEquiv realization
        parts hnonempty hnodup entry =
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup).portEmbedding entry.1.1 entry.1.2 entry.2 :=
  rfl

end

end Boltzmann.HardSphere
