module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly

/-!
# Original unordered link-line pairs in the actual finite assembly

Definition 3.1(3), printed p. 26, records initial links as unordered
bottom-end pairs, equivalently unordered particle-line pairs. The actual
component assembly preceding (5.58) and used in (5.61), printed pp. 52--53,
must preserve those pairs on its original recorded link carrier.

The proofs below follow the genuine nonempty nodup list constructor.
Singleton embeddings are identities; the cons branches use the actual
binary link-endpoint maps and the matching line injections. The output
is the full symmetric-square pair, so diagonal links and shared endpoints
are retained. Source and target line-end certificates are those of the
actual well-formed molecules, not supplied alignment data.

No coherence is postulated for an arbitrary assembly record. Neither
canonical-part internality nor original marked-molecule link coverage,
outer decoder injectivity, or operator factorization is concluded here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

private theorem binary_linkLines_inl
    (left right : MoleculeData)
    (sourceEnds : left.incidence.LineEndWellFormed)
    (unionEnds : (RawIncidence.disjointUnion left.incidence right.incidence).LineEndWellFormed)
    (link : left.incidence.Link) :
    (MoleculeData.disjointUnionLinks left right).linkLines unionEnds
        (RawIncidence.inlLink left.incidence right.incidence link) =
      Sym2.map (RawIncidence.inlLine left.incidence right.incidence)
        (left.links.linkLines sourceEnds link) := by
  change Sym2.map
      (fun endEdge : (RawIncidence.disjointUnion left.incidence right.incidence).BottomEnd =>
        (RawIncidence.disjointUnion left.incidence right.incidence).lineOfEdge endEdge.1)
      ((MoleculeData.disjointUnionLinks left right).linkEnds
        (RawIncidence.inlLink left.incidence right.incidence link)) =
    Sym2.map (RawIncidence.inlLine left.incidence right.incidence)
      (Sym2.map (fun endEdge : left.incidence.BottomEnd => left.incidence.lineOfEdge endEdge.1)
        (left.links.linkEnds link))
  simp only [MoleculeData.disjointUnionLinks_linkEnds_inl, Sym2.map_map]
  apply congrArg (fun mapping => Sym2.map mapping (left.links.linkEnds link))
  funext endEdge
  exact RawIncidence.disjointUnion_lineOfEdge_inl left.incidence right.incidence endEdge.1

private theorem binary_linkLines_inr
    (left right : MoleculeData)
    (sourceEnds : right.incidence.LineEndWellFormed)
    (unionEnds : (RawIncidence.disjointUnion left.incidence right.incidence).LineEndWellFormed)
    (link : right.incidence.Link) :
    (MoleculeData.disjointUnionLinks left right).linkLines unionEnds
        (RawIncidence.inrLink left.incidence right.incidence link) =
      Sym2.map (RawIncidence.inrLine left.incidence right.incidence)
        (right.links.linkLines sourceEnds link) := by
  change Sym2.map
      (fun endEdge : (RawIncidence.disjointUnion left.incidence right.incidence).BottomEnd =>
        (RawIncidence.disjointUnion left.incidence right.incidence).lineOfEdge endEdge.1)
      ((MoleculeData.disjointUnionLinks left right).linkEnds
        (RawIncidence.inrLink left.incidence right.incidence link)) =
    Sym2.map (RawIncidence.inrLine left.incidence right.incidence)
      (Sym2.map (fun endEdge : right.incidence.BottomEnd => right.incidence.lineOfEdge endEdge.1)
        (right.links.linkEnds link))
  simp only [MoleculeData.disjointUnionLinks_linkEnds_inr, Sym2.map_map]
  apply congrArg (fun mapping => Sym2.map mapping (right.links.linkEnds link))
  funext endEdge
  exact RawIncidence.disjointUnion_lineOfEdge_inr left.incidence right.incidence endEdge.1

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The recorded link and line embeddings of the actual list assembly
commute with the entire original unordered link-line pair. -/
theorem definition514Equation561FiniteAssembly_linkLines_map
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    ∀ (part : Definition514Equation561Component rhs.classChoice) (member : part ∈ parts)
      (link : (definition514Equation561AllocatedComponent realization part).data.incidence.Link),
      let state := definition514Equation561FiniteAssemblyStateOfList
        realization parts hnonempty hnodup
      state.molecule.data.links.linkLines state.molecule.wellFormed.lineEndWellFormed
          (state.linkEmbedding part member link) =
        Sym2.map (state.lineEmbedding part member)
          ((definition514Equation561AllocatedComponent realization part).data.links.linkLines
            (definition514Equation561AllocatedComponent realization part).wellFormed.lineEndWellFormed
            link) := by
  revert hnonempty hnodup
  induction parts with
  | nil =>
      intro hnonempty _ _ _ _
      exact False.elim (hnonempty rfl)
  | cons head tail ih =>
      intro hnonempty hnodup part member link
      cases tail with
      | nil =>
          have equal : part = head := by simpa using member
          subst part
          exact (congrFun
            (Sym2.map_id (α :=
              (definition514Equation561AllocatedComponent realization head).data.incidence.Line))
            ((definition514Equation561AllocatedComponent realization head).data.links.linkLines
              (definition514Equation561AllocatedComponent realization head
                ).wellFormed.lineEndWellFormed link)).symm
      | cons next tail =>
          let tailState := definition514Equation561FiniteAssemblyStateOfList
            realization (next :: tail) (by simp) (List.nodup_cons.mp hnodup).2
          let whole := definition514Equation561FiniteAssemblyState_cons
            realization head (next :: tail) tailState (List.nodup_cons.mp hnodup).1
          let headMolecule := definition514Equation561AllocatedComponent realization head
          let pair := (definition514Equation561AllocatedComponent realization part).data.links.linkLines
            (definition514Equation561AllocatedComponent realization part).wellFormed.lineEndWellFormed
            link
          have headLink (headMember : head ∈ head :: next :: tail)
              (original : headMolecule.data.incidence.Link) :
              whole.linkEmbedding head headMember original =
                RawIncidence.inlLink headMolecule.data.incidence tailState.molecule.data.incidence
                  original := by
            simp [whole, definition514Equation561FiniteAssemblyState_cons]
            rfl
          have tailLink (current : Definition514Equation561Component rhs.classChoice)
              (currentMember : current ∈ head :: next :: tail) (different : current ≠ head)
              (original : (definition514Equation561AllocatedComponent realization current
                ).data.incidence.Link) :
              whole.linkEmbedding current currentMember original =
                RawIncidence.inrLink headMolecule.data.incidence tailState.molecule.data.incidence
                  (tailState.linkEmbedding current
                    ((List.mem_cons.mp currentMember).resolve_left different) original) := by
            simp [whole, definition514Equation561FiniteAssemblyState_cons, different]
            rfl
          have headLine (headMember : head ∈ head :: next :: tail)
              (original : headMolecule.data.incidence.Line) :
              whole.lineEmbedding head headMember original =
                RawIncidence.inlLine headMolecule.data.incidence tailState.molecule.data.incidence
                  original := by
            change (definition514Equation561FiniteAssemblyConsLineEmbedding
              realization head (next :: tail) tailState whole.molecule rfl head headMember) original = _
            simp [definition514Equation561FiniteAssemblyConsLineEmbedding]
            rfl
          have tailLine (current : Definition514Equation561Component rhs.classChoice)
              (currentMember : current ∈ head :: next :: tail) (different : current ≠ head)
              (original : (definition514Equation561AllocatedComponent realization current
                ).data.incidence.Line) :
              whole.lineEmbedding current currentMember original =
                RawIncidence.inrLine headMolecule.data.incidence tailState.molecule.data.incidence
                  (tailState.lineEmbedding current
                    ((List.mem_cons.mp currentMember).resolve_left different) original) := by
            change (definition514Equation561FiniteAssemblyConsLineEmbedding
              realization head (next :: tail) tailState whole.molecule rfl current currentMember)
                original = _
            simp [definition514Equation561FiniteAssemblyConsLineEmbedding, different]
            rfl
          change whole.molecule.data.links.linkLines whole.molecule.wellFormed.lineEndWellFormed
              (whole.linkEmbedding part member link) = Sym2.map (whole.lineEmbedding part member) pair
          by_cases equal : part = head
          · subst part
            rw [headLink member link]
            exact (binary_linkLines_inl headMolecule.data tailState.molecule.data
              headMolecule.wellFormed.lineEndWellFormed
              whole.molecule.wellFormed.lineEndWellFormed link).trans (by
                apply congrArg (fun mapping => Sym2.map mapping pair)
                funext original
                exact (headLine member original).symm)
          · let tailMember := (List.mem_cons.mp member).resolve_left equal
            rw [tailLink part member equal link]
            exact (binary_linkLines_inr headMolecule.data tailState.molecule.data
              tailState.molecule.wellFormed.lineEndWellFormed
              whole.molecule.wellFormed.lineEndWellFormed
              (tailState.linkEmbedding part tailMember link)).trans
              ((congrArg (Sym2.map (RawIncidence.inrLine headMolecule.data.incidence
                tailState.molecule.data.incidence))
                (ih (by simp) (List.nodup_cons.mp hnodup).2 part tailMember link)).trans
              ((Sym2.map_map _).trans (by
                apply congrArg (fun mapping => Sym2.map mapping pair)
                funext original
                exact (tailLine part member equal original).symm)))

/-- The original complete displayed assembly preserves each actual
allocated link's unordered particle-line pair through its recorded maps. -/
theorem definition514Equation561AssembledComponentLinkEmbedding_linkLines
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (link : (definition514Equation561AllocatedComponent realization part).data.incidence.Link) :
    (definition514Equation561AssembledMolecule realization).data.links.linkLines
        (definition514Equation561AssembledMolecule realization).wellFormed.lineEndWellFormed
        (definition514Equation561AssembledComponentLinkEmbedding realization part link) =
      Sym2.map (definition514Equation561AssembledComponentLineEmbedding realization part)
        ((definition514Equation561AllocatedComponent realization part).data.links.linkLines
          (definition514Equation561AllocatedComponent realization part).wellFormed.lineEndWellFormed
          link) :=
  definition514Equation561FiniteAssembly_linkLines_map realization rhs.componentOrder
    (definition514Equation561ComponentOrder_nonempty rhs) rhs.componentOrder_nodup part (by
      apply List.mem_toFinset.mp
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part) link

end

end Boltzmann.HardSphere
