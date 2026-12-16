module

public import Boltzmann.Estimates.Prop1213OriginalBoundarySource
public import Boltzmann.Estimates.Prop1218ActualPrefixLinkReader

/-!
# Original H0 and full Definition 7.1 rho through the same actual O-prefix

The existing link and bottom-end equivalences preserve every raw link
identity. Their line reader is the SAME surgery line equivalence used for
positive physical crossings. Thus H0, the full boundary family and the
original rho including s0 transport exactly, without a replacement source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem lineOfEdge_map {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ edge, target.incidence.lineOfEdge (trace.edgeMap edge) =
      trace.lineEquiv (source.incidence.lineOfEdge edge) := by
  induction trace with
  | done _ _ => intro edge; rfl
  | step first rest ih =>
      intro edge
      exact (ih (first.edgeMap edge)).trans (congrArg rest.lineEquiv (first.lineOfEdge_map edge))

private theorem linkLines_map {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (sourceWF : source.WellFormed)
    (targetWF : target.WellFormed) (link : source.incidence.Link) :
    target.links.linkLines targetWF.lineEndWellFormed (q1218_actual_prefix_linkEquiv trace link) =
      Sym2.map trace.lineEquiv (source.links.linkLines sourceWF.lineEndWellFormed link) := by
  change Sym2.map (fun e : target.incidence.BottomEnd => target.incidence.lineOfEdge e.val)
      (target.links.linkEnds (q1218_actual_prefix_linkEquiv trace link)) =
    Sym2.map trace.lineEquiv (Sym2.map (fun e : source.incidence.BottomEnd => source.incidence.lineOfEdge e.val)
      (source.links.linkEnds link))
  rw [q1218_actual_prefix_linkEnds, Sym2.map_map, Sym2.map_map]
  congr 1
  funext ending
  exact (congrArg target.incidence.lineOfEdge (q1218_actual_prefix_bottomEndEdge trace ending)).trans
    (lineOfEdge_map trace ending.val)

/-- Initial-link support is preserved and reflected by the actual line
equivalence, using the same original raw link identities. -/
theorem q1213_actual_prefix_initial_support_iff (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (line : M.data.incidence.Line) :
    N.data.LineHasInitialLink N.wellFormed (trace.lineEquiv line) ↔
      M.data.LineHasInitialLink M.wellFormed line := by
  constructor
  · rintro ⟨link, incident⟩
    obtain ⟨original, rfl⟩ := (q1218_actual_prefix_linkEquiv trace).surjective link
    change trace.lineEquiv line ∈ N.data.links.linkLines N.wellFormed.lineEndWellFormed
      (q1218_actual_prefix_linkEquiv trace original) at incident
    rw [linkLines_map trace M.wellFormed N.wellFormed] at incident
    obtain ⟨oldLine, member, same⟩ := Sym2.mem_map.mp incident
    have equal : oldLine = line := trace.lineEquiv.injective same
    exact ⟨original, by simpa only [InitialLinkData.LineIncident, equal] using member⟩
  · rintro ⟨link, incident⟩
    refine ⟨q1218_actual_prefix_linkEquiv trace link, ?_⟩
    change trace.lineEquiv line ∈ N.data.links.linkLines N.wellFormed.lineEndWellFormed
      (q1218_actual_prefix_linkEquiv trace link)
    rw [linkLines_map trace M.wellFormed N.wellFormed]
    exact Sym2.mem_map.mpr ⟨line, incident, rfl⟩

/-- The actual line map carries all of the original H0 onto current H0,
including initially linked lines which surgery has made empty. -/
theorem q1213_actual_prefix_initial_support (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) :
    (linesWithInitialLink M).map trace.lineEquiv.toEmbedding = linesWithInitialLink N := by
  classical
  ext line
  obtain ⟨original, rfl⟩ := trace.lineEquiv.surjective line
  rw [Finset.mem_map]
  constructor
  · rintro ⟨earlier, member, same⟩
    have equal : earlier = original := trace.lineEquiv.injective same
    subst earlier
    exact (mem_linesWithInitialLink N _).mpr
      ((q1213_actual_prefix_initial_support_iff M N trace original).mpr
        ((mem_linesWithInitialLink M _).mp member))
  · intro member
    exact ⟨original, (mem_linesWithInitialLink M _).mpr
      ((q1213_actual_prefix_initial_support_iff M N trace original).mp
        ((mem_linesWithInitialLink N _).mp member)), rfl⟩

/-- Zero and positive boundaries use one and the same actual line map. -/
theorem q1213_actual_prefix_boundary_lines (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (boundary : q1213Boundary M.data.layers.bounds) :
    (q1213BoundaryLines M boundary).map trace.lineEquiv.toEmbedding =
      q1213BoundaryLines N (boundary.map (AtomLayer.cast trace.bounds_eq)) := by
  cases boundary with
  | none => exact q1213_actual_prefix_initial_support M N trace
  | some layer => exact q1213_actual_prefix_crossing_lines trace layer

/-- The full original rho, including s0, survives the actual O-prefix.
The recollision identity uses the original exact auxiliary forests. -/
theorem q1213_actual_prefix_original_rho (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    N.definition71Rho = M.definition71Rho := by
  rw [q1213_original_rho_positive_relation, q1213_original_rho_positive_relation,
    q1213_actual_prefix_rho_eq M N trace forests]
  congr 1
  have card := congrArg Finset.card (q1213_actual_prefix_initial_support M N trace)
  rw [Finset.card_map] at card
  exact card.symm

end Boltzmann.HardSphere
