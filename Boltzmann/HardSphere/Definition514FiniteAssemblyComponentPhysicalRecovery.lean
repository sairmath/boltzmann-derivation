module

public import Boltzmann.Molecule.CanonicalComponentRestrictionAllRecovery
public import Boltzmann.Molecule.DisjointUnionRestrictedPhysicalRecovery
public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Actual full component recovery in finite inverse assembly

Proposition 5.16, (5.61)--(5.64), locked paper pp. 52--53, assembles
independently allocated components and recovers those actual components.
The selected ambient components below are literally the owner image of
every original line in one allocated part.  Their canonical restriction
is physically isomorphic to the entire original allocated molecule.

The proof follows the actual nonempty nodup list constructor.  The singleton
case retains all components, the head case is genuine left-summand recovery,
and the tail case composes its inductive recovery with actual right-subset
recovery.  Both cons selectors are proved from the recorded line embedding
and the exact component coproduct.  All five carriers, original layers,
unordered initial links and physical labels are retained; no coherence
property is assumed of an arbitrary assembly record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open ComponentRestrictionConstruction
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The actual complete-component image of all original lines in one
allocated part of the concrete nonempty nodup list assembly. -/
def definition514Equation561FiniteAssemblyComponentSet
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup)
    (part : Definition514Equation561Component rhs.classChoice) (member : part ∈ parts) :
    Finset (definition514Equation561FiniteAssemblyStateOfList
      realization parts hnonempty hnodup).molecule.data.incidence.MoleculeComponent :=
  (definition514Equation561AllocatedComponent realization part).data.incidence.lineFinset.image
    (fun line => definition57ExactComponentOfLine
      (definition514Equation561FiniteAssemblyStateOfList
        realization parts hnonempty hnodup).molecule
      ((definition514Equation561FiniteAssemblyStateOfList
        realization parts hnonempty hnodup).lineEmbedding part member line))

/-- Every original allocated part is recovered, with all physical labels,
by the canonical restriction to its actual component image in the assembly. -/
def definition514Equation561FiniteAssemblyComponentPhysicalIso
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    ∀ (part : Definition514Equation561Component rhs.classChoice) (member : part ∈ parts),
    PhysicalLabeledMoleculeIso
      (definition514Equation561AllocatedComponent realization part)
      (canonicalComponentRestrictionLabeledMolecule
        (definition514Equation561FiniteAssemblyStateOfList
          realization parts hnonempty hnodup).molecule
        (definition514Equation561FiniteAssemblyComponentSet
          realization parts hnonempty hnodup part member)) := by
  revert hnonempty hnodup
  induction parts with
  | nil =>
      intro hnonempty _ _ _
      exact False.elim (hnonempty rfl)
  | cons head tail ih =>
      intro hnonempty hnodup part member
      cases tail with
      | nil =>
          have equal : part = head := by simpa using member
          subst part
          let original := definition514Equation561AllocatedComponent realization head
          have selection : definition514Equation561FiniteAssemblyComponentSet
              realization [head] hnonempty hnodup head member =
              (Finset.univ : Finset original.data.incidence.MoleculeComponent) := by
            change original.data.incidence.lineFinset.image
                (definition57ExactComponentOfLine original) = _
            ext component
            constructor
            · intro _
              exact Finset.mem_univ component
            · intro _
              obtain ⟨line, owner⟩ := original.data.incidence.moleculeComponentOfLine_surjective
                original.wellFormed.linePathWellFormed component
              exact Finset.mem_image.mpr ⟨line, by simp, owner⟩
          change PhysicalLabeledMoleculeIso original
            (canonicalComponentRestrictionLabeledMolecule original
              (definition514Equation561FiniteAssemblyComponentSet
                realization [head] hnonempty hnodup head member))
          rw [selection]
          exact original.canonicalComponentRestrictionAllPhysicalIso
      | cons next tail =>
          let tailState := definition514Equation561FiniteAssemblyStateOfList
            realization (next :: tail) (by simp) (List.nodup_cons.1 hnodup).2
          let whole := definition514Equation561FiniteAssemblyState_cons
            realization head (next :: tail) tailState (List.nodup_cons.1 hnodup).1
          let headMolecule := definition514Equation561AllocatedComponent realization head
          have boundsEq : headMolecule.data.layers.bounds =
              tailState.molecule.data.layers.bounds :=
            (definition514Equation561AllocatedComponent_bounds realization head).trans
              tailState.bounds_eq.symm
          have labelsDisjoint : Disjoint headMolecule.labels.labelSet
              tailState.molecule.labels.labelSet := by
            rw [tailState.labelSet_eq]
            exact definition514Equation561AllocatedComponent_disjoint_tailUnion
              realization head (next :: tail) (List.nodup_cons.1 hnodup).1
          have headImage (headMember : head ∈ head :: next :: tail)
              (line : headMolecule.data.incidence.Line) :
              whole.lineEmbedding head headMember line =
                RawIncidence.inlLine headMolecule.data.incidence
                  tailState.molecule.data.incidence line := by
            change (definition514Equation561FiniteAssemblyConsLineEmbedding
              realization head (next :: tail) tailState whole.molecule rfl
              head headMember) line = _
            simp [definition514Equation561FiniteAssemblyConsLineEmbedding]
            rfl
          have tailImage (current : Definition514Equation561Component rhs.classChoice)
              (currentMember : current ∈ head :: next :: tail) (different : current ≠ head)
              (line : (definition514Equation561AllocatedComponent
                realization current).data.incidence.Line) :
              whole.lineEmbedding current currentMember line =
                RawIncidence.inrLine headMolecule.data.incidence
                  tailState.molecule.data.incidence
                  (tailState.lineEmbedding current
                    ((List.mem_cons.1 currentMember).resolve_left different) line) := by
            change (definition514Equation561FiniteAssemblyConsLineEmbedding
              realization head (next :: tail) tailState whole.molecule rfl
              current currentMember) line = _
            simp [definition514Equation561FiniteAssemblyConsLineEmbedding, different]
            rfl
          have headOwner (headMember : head ∈ head :: next :: tail)
              (line : headMolecule.data.incidence.Line) :
              definition57ExactComponentOfLine whole.molecule
                  (whole.lineEmbedding head headMember line) =
                RawIncidence.disjointUnionComponentInl headMolecule.data.incidence
                  tailState.molecule.data.incidence
                  (definition57ExactComponentOfLine headMolecule line) := by
            rw [headImage headMember line]
            exact (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
              headMolecule.data.incidence tailState.molecule.data.incidence
              headMolecule.wellFormed.lineEndWellFormed
              tailState.molecule.wellFormed.lineEndWellFormed line).symm
          have tailOwner (current : Definition514Equation561Component rhs.classChoice)
              (currentMember : current ∈ head :: next :: tail) (different : current ≠ head)
              (line : (definition514Equation561AllocatedComponent
                realization current).data.incidence.Line) :
              definition57ExactComponentOfLine whole.molecule
                  (whole.lineEmbedding current currentMember line) =
                RawIncidence.disjointUnionComponentInr headMolecule.data.incidence
                  tailState.molecule.data.incidence
                  (definition57ExactComponentOfLine tailState.molecule
                    (tailState.lineEmbedding current
                      ((List.mem_cons.1 currentMember).resolve_left different) line)) := by
            rw [tailImage current currentMember different line]
            exact (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inr
              headMolecule.data.incidence tailState.molecule.data.incidence
              headMolecule.wellFormed.lineEndWellFormed
              tailState.molecule.wellFormed.lineEndWellFormed _).symm
          by_cases equal : part = head
          · subst part
            have selection : headMolecule.data.incidence.lineFinset.image
                (fun line => definition57ExactComponentOfLine whole.molecule
                  (whole.lineEmbedding head member line)) =
                MoleculeData.disjointUnionDataLeftComponents
                  headMolecule.data tailState.molecule.data boundsEq := by
              ext component
              refine Iff.trans ?_
                (RawIncidence.mem_disjointUnionLeftComponents_iff
                  headMolecule.data.incidence tailState.molecule.data.incidence component).symm
              constructor
              · intro selected
                obtain ⟨line, _, owner⟩ := Finset.mem_image.mp selected
                exact ⟨definition57ExactComponentOfLine headMolecule line,
                  owner.symm.trans (headOwner member line)⟩
              · rintro ⟨original, owner⟩
                obtain ⟨line, lineOwner⟩ := headMolecule.data.incidence.moleculeComponentOfLine_surjective
                  headMolecule.wellFormed.linePathWellFormed original
                exact Finset.mem_image.mpr ⟨line, by simp,
                  (headOwner member line).trans
                    ((congrArg (RawIncidence.disjointUnionComponentInl
                      headMolecule.data.incidence tailState.molecule.data.incidence)
                      lineOwner).trans owner.symm)⟩
            change PhysicalLabeledMoleculeIso headMolecule
              (canonicalComponentRestrictionLabeledMolecule whole.molecule
                (headMolecule.data.incidence.lineFinset.image
                  (fun line => definition57ExactComponentOfLine whole.molecule
                    (whole.lineEmbedding head member line))))
            rw [selection]
            exact headMolecule.disjointUnionLeftCanonicalRestrictionPhysicalIso
              tailState.molecule boundsEq labelsDisjoint
          · let tailMember := (List.mem_cons.1 member).resolve_left equal
            let selected := definition514Equation561FiniteAssemblyComponentSet realization
              (next :: tail) (by simp) (List.nodup_cons.1 hnodup).2 part tailMember
            have recovered := ih (by simp) (List.nodup_cons.1 hnodup).2 part tailMember
            have lifted := LabeledMolecule.disjointUnionRightRestrictedPhysicalIso
              headMolecule tailState.molecule boundsEq labelsDisjoint selected
            have complete := recovered.trans lifted
            have selection : (definition514Equation561AllocatedComponent realization part
                ).data.incidence.lineFinset.image
                (fun line => definition57ExactComponentOfLine whole.molecule
                  (whole.lineEmbedding part member line)) =
                selected.map (RawIncidence.disjointUnionComponentInrEmbedding
                  headMolecule.data.incidence tailState.molecule.data.incidence) := by
              ext component
              constructor
              · intro selectedLine
                obtain ⟨line, lineMember, owner⟩ := Finset.mem_image.mp selectedLine
                refine Finset.mem_map.mpr
                  ⟨definition57ExactComponentOfLine tailState.molecule
                    (tailState.lineEmbedding part tailMember line), ?_,
                    (tailOwner part member equal line).symm.trans owner⟩
                exact Finset.mem_image.mpr ⟨line, lineMember, rfl⟩
              · intro selectedComponent
                obtain ⟨original, originalSelected, owner⟩ := Finset.mem_map.mp selectedComponent
                obtain ⟨line, lineMember, lineOwner⟩ := Finset.mem_image.mp originalSelected
                exact Finset.mem_image.mpr ⟨line, lineMember,
                  (tailOwner part member equal line).trans
                    ((congrArg (RawIncidence.disjointUnionComponentInr
                      headMolecule.data.incidence tailState.molecule.data.incidence)
                      lineOwner).trans owner)⟩
            change PhysicalLabeledMoleculeIso
              (definition514Equation561AllocatedComponent realization part)
              (canonicalComponentRestrictionLabeledMolecule whole.molecule
                ((definition514Equation561AllocatedComponent realization part
                  ).data.incidence.lineFinset.image
                  (fun line => definition57ExactComponentOfLine whole.molecule
                    (whole.lineEmbedding part member line))))
            rw [selection]
            exact complete

/-- The actual complete displayed assembly recovers each allocated part
at the literal image of its original lines' ambient component owners. -/
def definition514Equation561AssembledComponentPhysicalIso
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    PhysicalLabeledMoleculeIso
      (definition514Equation561AllocatedComponent realization part)
      (canonicalComponentRestrictionLabeledMolecule
        (definition514Equation561AssembledMolecule realization)
        ((definition514Equation561AllocatedComponent realization part
          ).data.incidence.lineFinset.image
          (fun line => definition57ExactComponentOfLine
            (definition514Equation561AssembledMolecule realization)
            (definition514Equation561AssembledComponentLineEmbedding realization part line)))) :=
  definition514Equation561FiniteAssemblyComponentPhysicalIso realization rhs.componentOrder
    (definition514Equation561ComponentOrder_nonempty rhs) rhs.componentOrder_nodup part (by
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part)

/-- The full recovered component decodes to the recorded original-line
embedding in the actual assembled molecule. -/
theorem definition514Equation561AssembledComponentPhysicalIso_line_source
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (line : (definition514Equation561AllocatedComponent realization part).data.incidence.Line) :
    ((componentRestrictionLineNaming
      (definition514Equation561AssembledMolecule realization).data
      (definition514Equation561AssembledMolecule realization).wellFormed
      ((definition514Equation561AllocatedComponent realization part
        ).data.incidence.lineFinset.image
        (fun original => definition57ExactComponentOfLine
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledComponentLineEmbedding realization part original)))
      ).symm
      ((definition514Equation561AssembledComponentPhysicalIso realization part
        ).dataIso.incidenceIso.lineEquiv line)).1 =
      definition514Equation561AssembledComponentLineEmbedding realization part line := by
  apply (definition514Equation561AssembledMolecule realization).labels.injective
  exact ((definition514Equation561AssembledComponentPhysicalIso realization part).label_map line).trans
    (definition514Equation561AssembledComponentLineEmbedding_label realization part line).symm

end

end Boltzmann.HardSphere
