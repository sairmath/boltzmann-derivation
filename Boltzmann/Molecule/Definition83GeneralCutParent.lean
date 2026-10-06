module

public import Boltzmann.Molecule.Definition83GeneralCutArity
public import Boltzmann.Molecule.Definition83OriginalCutBondAncestor

/-!
# Acyclicity from genuine original ancestor paths

An unchanged bond retains its original single parent step. A newly joined
bond retains a NONEMPTY original parent chain through skipped segment atoms.
Concatenation therefore transports any new parent cycle to an original one.
No target acyclicity certificate and no false one-step bond reflection is
used. The carrier is the exact global raw general-cut construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutParent

open AffectedSegmentPorts OriginalCutArity GeneralCutRaw GeneralCutArity OriginalCutBondAncestor

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- Each actual new parent bond witnesses a genuine original ancestor path. -/
theorem generalCutRaw_parentVia_original_transGen
    (edge : (generalCutRaw hpath hacyclic selection).Edge) (parent child : M.Atom)
    (via : (generalCutRaw hpath hacyclic selection).ParentVia edge parent child) :
    Relation.TransGen M.Parent parent child := by
  obtain ⟨original | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming hpath hacyclic selection).surjective edge
  · have form : M.edgeForm original.val = .bond :=
      (generalCutRaw_untouched_edgeForm hpath hacyclic selection original).symm.trans via.1
    have originalInc (atom : M.Atom) (side : Side)
        (incident : (generalCutRaw hpath hacyclic selection).EdgeAtAtomOnSide atom side
          (generalCutEdgeNaming hpath hacyclic selection (Sum.inl original))) :
        M.EdgeAtAtomOnSide atom side original.val := by
      obtain ⟨port, pa, ps, pe⟩ :=
        ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp incident
      exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, pa, ps,
        (generalCutRaw_untouched_fiber hpath hacyclic selection original port).mp pe⟩
    exact Relation.TransGen.single
      ⟨original.val, form, originalInc parent .bottom via.2.1, originalInc child .top via.2.2⟩
  · obtain ⟨p, pa, ps, pe⟩ :=
      ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp via.2.1
    obtain ⟨q, qa, qs, qe⟩ :=
      ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp via.2.2
    obtain ⟨localParent, sameParent, parentIncident⟩ :=
      (generalCutRaw_affected_fiber hpath hacyclic selection edgeClass localEdge p).mp pe
    obtain ⟨localChild, sameChild, childIncident⟩ :=
      (generalCutRaw_affected_fiber hpath hacyclic selection edgeClass localEdge q).mp qe
    have form := via.1
    rw [generalCutRaw_edgeForm_named] at form
    change M.portAtom p = parent at pa
    change M.portAtom q = child at qa
    change M.portSide p = .bottom at ps
    change M.portSide q = .top at qs
    have chain := originalCutBond_endpoints_transGen_parent hpath hacyclic
      (canonicalOriginalSegment hpath edgeClass.val)
      (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
      (affectedClass_atoms_nonempty hpath selection edgeClass)
      selection (affectedClass_selected_nonempty hpath selection edgeClass)
      localEdge form localParent localChild parentIncident childIncident
      (by simpa only [sameParent] using ps) (by simpa only [sameChild] using qs)
    simpa only [sameParent, sameChild, pa, qa] using chain

/-- New parent steps imply nonempty original parent paths. -/
theorem generalCutRaw_parent_original_transGen (parent child : M.Atom)
    (step : (generalCutRaw hpath hacyclic selection).Parent parent child) :
    Relation.TransGen M.Parent parent child := by
  obtain ⟨edge, via⟩ := step
  exact generalCutRaw_parentVia_original_transGen hpath hacyclic selection edge parent child via

/-- Concatenating the true original paths reflects every new strict path. -/
theorem generalCutRaw_transGen_parent_original (parent child : M.Atom)
    (path : Relation.TransGen (generalCutRaw hpath hacyclic selection).Parent parent child) :
    Relation.TransGen M.Parent parent child := by
  induction path with
  | single step => exact generalCutRaw_parent_original_transGen hpath hacyclic selection _ _ step
  | tail _ step ih =>
      exact ih.trans (generalCutRaw_parent_original_transGen hpath hacyclic selection _ _ step)

/-- Output parent acyclicity is derived from original acyclicity, including
new bonds that skip intermediate original atoms. -/
theorem generalCutRaw_parentAcyclic : (generalCutRaw hpath hacyclic selection).ParentAcyclic := by
  intro atom cycle
  exact hacyclic atom (generalCutRaw_transGen_parent_original hpath hacyclic selection atom atom cycle)

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutParent
