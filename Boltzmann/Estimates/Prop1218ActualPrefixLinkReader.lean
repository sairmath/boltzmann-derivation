module

public import Boltzmann.Estimates.Prop1218ActualPrefixPhysicalState

/-!
# Actual original initial links through a partial O-deletion prefix

Compose the actual bottom-end and Link equivalences. Each unordered pair
of original bottom ends is carried to the literal target pair, including
empty ends and diagonal links. Membership in the original link collection
is preserved and reflected; no new link relation is chosen.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Compose the genuine bottom-end equivalences in the deletion order. -/
noncomputable def q1218_actual_prefix_bottomEndEquiv :
    {source target : MoleculeData} → ODeletionPrefix source target →
      source.incidence.BottomEnd ≃ target.incidence.BottomEnd
  | _, _, .done _ _ => Equiv.refl _
  | _, _, .step first rest =>
      first.bottomEndEquiv.trans (q1218_actual_prefix_bottomEndEquiv rest)

/-- Compose the genuine original Link identities, retaining every link. -/
noncomputable def q1218_actual_prefix_linkEquiv :
    {source target : MoleculeData} → ODeletionPrefix source target →
      source.incidence.Link ≃ target.incidence.Link
  | _, _, .done _ _ => Equiv.refl _
  | _, _, .step first rest =>
      first.linkEquiv.trans (q1218_actual_prefix_linkEquiv rest)

/-- The bottom-end carrier reads the same actual quotient edge. -/
theorem q1218_actual_prefix_bottomEndEdge
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ ending : source.incidence.BottomEnd,
      (q1218_actual_prefix_bottomEndEquiv trace ending).val = trace.edgeMap ending.val := by
  induction trace with
  | done _ _ => intro ending; rfl
  | step first rest ih =>
      intro ending
      exact (ih (first.bottomEndEquiv ending)).trans
        (congrArg rest.edgeMap (first.bottomEndEquiv_edge ending))

/-- Each initial link has exactly its original unordered endpoint pair,
read through the same actual bottom-end equivalence. -/
theorem q1218_actual_prefix_linkEnds
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ link, target.links.linkEnds (q1218_actual_prefix_linkEquiv trace link) =
      Sym2.map (q1218_actual_prefix_bottomEndEquiv trace) (source.links.linkEnds link) := by
  induction trace with
  | done data _ =>
      intro link
      change data.links.linkEnds link = Sym2.map (fun x => x) (data.links.linkEnds link)
      simp
  | step first rest ih =>
      intro link
      exact ((ih (first.linkEquiv link)).trans
        (congrArg (Sym2.map (q1218_actual_prefix_bottomEndEquiv rest))
          (first.linkEnds_map link))).trans (Sym2.map_map _)

/-- Original initial-link membership is equivalent in both directions;
this uses the actual link identities rather than an arbitrary predicate. -/
theorem q1218_actual_prefix_linkPair_iff
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (first second : source.incidence.BottomEnd) :
    Sym2.mk (q1218_actual_prefix_bottomEndEquiv trace first)
        (q1218_actual_prefix_bottomEndEquiv trace second) ∈ target.links.linkPairFinset ↔
      Sym2.mk first second ∈ source.links.linkPairFinset := by
  rw [InitialLinkData.mem_linkPairFinset, InitialLinkData.mem_linkPairFinset]
  constructor
  · rintro ⟨link, linked⟩
    obtain ⟨original, rfl⟩ := (q1218_actual_prefix_linkEquiv trace).surjective link
    rw [q1218_actual_prefix_linkEnds] at linked
    refine ⟨original, ?_⟩
    have back := congrArg (Sym2.map (q1218_actual_prefix_bottomEndEquiv trace).symm) linked
    simpa only [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, Sym2.map_id', id_eq,
      Sym2.map_mk, Equiv.symm_apply_apply] using back
  · rintro ⟨link, linked⟩
    exact ⟨q1218_actual_prefix_linkEquiv trace link, by
      rw [q1218_actual_prefix_linkEnds, linked, Sym2.map_mk]⟩

/-- Every target original bottom end reads the original physical phase,
including an endpoint changed to an empty end by actual surgery. -/
theorem q1218_actual_prefix_bottomEndPhase
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (ending : source.incidence.BottomEnd) :
    (trace.stateTransport state).1 (q1218_actual_prefix_bottomEndEquiv trace ending).val =
      state.1 ending.val := by
  rw [q1218_actual_prefix_bottomEndEdge]
  exact q1218_actual_prefix_phase trace presentations epsilon state regular _

end Boltzmann.HardSphere
