module

public import Boltzmann.HardSphere.Definition514ComponentEdgePortFamilies

/-!
# Primitive incidence readers for the actual Definition 5.14 source families

The residual and single-component decomposition preceding (5.58), used in
(5.61) on printed pp. 52--53, has genuine canonical restriction maps. This
file proves that the actual dependent-sum edge, port, atom and line
equivalences commute with the original port-to-atom, port-to-edge and
edge-to-line maps. Every equality is decoded from the primitive fields of
the actual restriction for the same component slot.

The original line start layer and full finish-layer code are retained,
including the root sentinel and atom-free lines. Atom kinds and atom layers,
edge forms and port sides already have readers in the imported modules.
No initial-link coverage, full ambient isomorphism, outer injectivity or
equation (5.61) is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open ComponentRestrictionConstruction

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The actual source port belongs to exactly the decoded local atom. -/
theorem definition514ComponentPortFamilyEquiv_portAtom
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Port) :
    M.1.data.incidence.portAtom
        (definition514ComponentPortFamilyEquiv M Hprev entry) =
      definition514ComponentAtomFamilyEquiv M Hprev
        ⟨entry.1,
          (definition514ComponentPart M Hprev entry.1).data.incidence.portAtom
            entry.2⟩ := by
  rcases entry with ⟨part, port⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  have mapped := restriction.portAtom_map (restriction.portEquiv.symm port)
  rw [restriction.portEquiv.apply_symm_apply] at mapped
  have decoded := congrArg
    (fun atom => (restriction.atomEquiv.symm atom).1) mapped
  rw [restriction.atomEquiv.symm_apply_apply] at decoded
  change M.1.data.incidence.portAtom (restriction.portEquiv.symm port).1 =
    definition514ComponentAtomEmbedding M Hprev part
      ((definition514ComponentPart M Hprev part).data.incidence.portAtom port)
  rw [← definition514ActualComponentRestriction_atom_source M Hprev part]
  exact decoded.symm

/-- The actual source port has exactly the decoded local edge. -/
theorem definition514ComponentPortFamilyEquiv_portEdge
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Port) :
    M.1.data.incidence.portEdge
        (definition514ComponentPortFamilyEquiv M Hprev entry) =
      definition514ComponentEdgeFamilyEquiv M Hprev
        ⟨entry.1,
          (definition514ComponentPart M Hprev entry.1).data.incidence.portEdge
            entry.2⟩ := by
  rcases entry with ⟨part, port⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  have mapped := restriction.portEdge_map (restriction.portEquiv.symm port)
  rw [restriction.portEquiv.apply_symm_apply] at mapped
  have decoded := congrArg
    (fun edge => (restriction.edgeEquiv.symm edge).1) mapped
  rw [restriction.edgeEquiv.symm_apply_apply] at decoded
  change M.1.data.incidence.portEdge (restriction.portEquiv.symm port).1 =
    (restriction.edgeEquiv.symm
      ((definition514ComponentPart M Hprev part).data.incidence.portEdge port)).1
  exact decoded.symm

/-- The actual source edge has exactly the decoded local particle line,
including for an atom-free edge. -/
theorem definition514ComponentEdgeFamilyEquiv_lineOfEdge
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Edge) :
    M.1.data.incidence.lineOfEdge
        (definition514ComponentEdgeFamilyEquiv M Hprev entry) =
      definition514ComponentLinesEquiv M Hprev
        ⟨entry.1,
          (definition514ComponentPart M Hprev entry.1).data.incidence.lineOfEdge
            entry.2⟩ := by
  rcases entry with ⟨part, edge⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  have mapped := restriction.lineOfEdge_map (restriction.edgeEquiv.symm edge)
  rw [restriction.edgeEquiv.apply_symm_apply] at mapped
  have decoded := congrArg
    (fun line => (restriction.lineEquiv.symm line).1) mapped
  rw [restriction.lineEquiv.symm_apply_apply] at decoded
  change M.1.data.incidence.lineOfEdge (restriction.edgeEquiv.symm edge).1 =
    definition514ComponentLineEmbedding M Hprev part
      ((definition514ComponentPart M Hprev part).data.incidence.lineOfEdge edge)
  rw [← definition514ActualComponentRestriction_line_source M Hprev part]
  exact decoded.symm

/-- The actual line-family decoder preserves the original start-layer value. -/
theorem definition514ComponentLinesEquiv_startLayer
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Line) :
    (M.1.data.layers.startLayer
      (definition514ComponentLinesEquiv M Hprev entry)).1 =
      ((definition514ComponentPart M Hprev entry.1).data.layers.startLayer
        entry.2).1 := by
  rcases entry with ⟨part, line⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  have mapped := restriction.startLayer_map (restriction.lineEquiv.symm line)
  rw [restriction.lineEquiv.apply_symm_apply] at mapped
  have decoded := congrArg Subtype.val mapped
  rw [definition514ActualComponentRestriction_line_source M Hprev part line]
    at decoded
  change (M.1.data.layers.startLayer
      (definition514ComponentLineEmbedding M Hprev part line)).1 = _
  simpa only [AtomLayer.val_cast] using decoded.symm

/-- The actual line-family decoder preserves the full finish-layer code,
not merely its root/non-root status. -/
theorem definition514ComponentLinesEquiv_finishLayer
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Line) :
    FinishLayer.exactCode (M.1.data.layers.finishLayer
      (definition514ComponentLinesEquiv M Hprev entry)) =
      FinishLayer.exactCode
        ((definition514ComponentPart M Hprev entry.1).data.layers.finishLayer
          entry.2) := by
  rcases entry with ⟨part, line⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  have mapped := restriction.finishLayer_map (restriction.lineEquiv.symm line)
  rw [restriction.lineEquiv.apply_symm_apply] at mapped
  have decoded := congrArg FinishLayer.exactCode mapped
  rw [definition514ActualComponentRestriction_line_source M Hprev part line]
    at decoded
  change FinishLayer.exactCode (M.1.data.layers.finishLayer
      (definition514ComponentLineEmbedding M Hprev part line)) = _
  simpa only [FinishLayer.exactCode_cast] using decoded.symm

end

end Boltzmann.HardSphere
