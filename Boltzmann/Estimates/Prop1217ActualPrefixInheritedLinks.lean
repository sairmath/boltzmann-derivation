module

public import Boltzmann.Estimates.Prop1217ActualInheritedLinkReader
public import Boltzmann.Estimates.Prop1217ActualPrefixTallyPhysical

/-!
# Inherited cut-port links read the same pre-deletion physical source

Compose the genuine O-deletion transport, Definition 9.4's link-variable
reader, and the actual tally history. Every original physical coordinate
is retained. Bottom-pair membership is the original membership, and every
inherited port link reads one original raw link identity with its exact
original endpoint phases and printed factor relation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- One source, its actual deletion prefix, its inherited variables, and
the generated history of this same target tally. -/
noncomputable def q1217_actual_prefix_inherited_splittingData
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) (T : target.incidence.proposition1217Tally) :
    target.incidence.SplittingData d :=
  q1217_actual_tally_splittingData
    (q1217_inherited_link_splittingData (q1218_actual_prefix_splittingData trace D) target.links) T

/-- Source clocks/layers and bottom links are literal; chronological and
port-form history are exactly those of this target tally. -/
theorem q1217_actual_prefix_inherited_readers
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) (T : target.incidence.proposition1217Tally)
    (originalLinks : ∀ e f : source.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ source.links.linkPairFinset) :
    let actual := q1217_actual_prefix_inherited_splittingData trace D T
    actual.eps = D.eps ∧
      (∀ n, actual.t n = D.t (trace.retainedAtomEmbedding n)) ∧
      (∀ n, actual.layer n = D.layer (trace.retainedAtomEmbedding n)) ∧
      (∀ e f : target.incidence.BottomEnd, actual.initialLink e.val f.val ↔
        D.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
          ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
      (∀ A B, actual.precedesCut A B ↔ target.incidence.CutPrecedes
        (q1217StepsCutTree target.incidence T.steps) A B) ∧
      (∀ sa ∈ T.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
        target.incidence.portAtom p ∈ sa.2 ∧
          (target.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
            target.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) := by
  obtain ⟨eps, clocks, layers, _, _⟩ := q1218_actual_prefix_splittingData_readers trace D
  refine ⟨eps, clocks, layers, ?_, fun _ _ => Iff.rfl,
    q1217_actual_tally_port_history
      (q1217_inherited_link_splittingData (q1218_actual_prefix_splittingData trace D) target.links) T⟩
  intro e f
  exact (q1217_linksEdges_bottom_iff trace.target_wellFormed.linePathWellFormed target.links e f).trans
    ((q1218_actual_prefix_splittingData_originalLinks trace D originalLinks e f).symm.trans
      (q1218_actual_prefix_splittingData_initialLink trace D e f))

/-- Inheriting link variables leaves every original edge phase and every
literal target-port phase unchanged under the original contact constraints. -/
theorem q1217_actual_prefix_inherited_phase
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) (T : target.incidence.proposition1217Tally)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps) :
    let actual := q1217_actual_prefix_inherited_splittingData trace D T
    (∀ edge, (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) = (D.x edge, D.v edge)) ∧
      (∀ port, (actual.x (target.incidence.portEdge port), actual.v (target.incidence.portEdge port)) =
        (D.x (source.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
          D.v (source.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) :=
  q1217_actual_prefix_tally_phase trace D T presentations regular

/-- Every target inherited link is one SAME pre-deletion link identity,
with exact original endpoint phases and the original printed link factor. -/
theorem q1217_actual_prefix_inherited_original_factor
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) (T : target.incidence.proposition1217Tally)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (e f : target.incidence.Edge)
    (linked : (q1217_actual_prefix_inherited_splittingData trace D T).initialLink e f) :
    let actual := q1217_actual_prefix_inherited_splittingData trace D T
    ∃ (first second : source.incidence.BottomEnd) (link : source.incidence.Link),
      source.links.linkEnds link = Sym2.mk first second ∧
      (actual.x e, actual.v e) = (D.x first.val, D.v first.val) ∧
      (actual.x f, actual.v f) = (D.x second.val, D.v second.val) ∧
      ∀ value, InitialLinkDistanceFactorRelation d actual.eps (dist (actual.x e) (actual.x f)) value ↔
        InitialLinkDistanceFactorRelation d D.eps (dist (D.x first.val) (D.x second.val)) value := by
  intro actual
  let current := q1218_actual_prefix_splittingData trace D
  let family := trace.target_wellFormed.definition73AtomBranchPresentationFamily
  have contact : ∀ atom, ((fun edge => (current.x edge, current.v edge)), current.t) ∈
      (family atom).definition73RegularContactStateSet current.eps :=
    q1218_actual_prefix_regularContact trace presentations D.eps
      ((fun edge => (D.x edge, D.v edge)), D.t) regular family
  obtain ⟨b, c, link, endpoints, _sameB, _sameC, phaseB, phaseC, _factor, _conventions⟩ :=
    q1217_inherited_link_original_factor trace.target_wellFormed.linePathWellFormed current target.links
      family contact e f linked
  let ends := q1218_actual_prefix_bottomEndEquiv trace
  let original := (q1218_actual_prefix_linkEquiv trace).symm link
  have originalEnds : source.links.linkEnds original = Sym2.mk (ends.symm b) (ends.symm c) := by
    have transported := q1218_actual_prefix_linkEnds trace original
    rw [Equiv.apply_symm_apply, endpoints] at transported
    have decoded := congrArg (Sym2.map ends.symm) transported
    simpa only [ends, Sym2.map_mk, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, Sym2.map_id', id_eq]
      using decoded.symm
  have readB : (current.x b.val, current.v b.val) = (D.x (ends.symm b).val, D.v (ends.symm b).val) := by
    have law := q1218_actual_prefix_splittingData_phase trace D presentations regular (ends.symm b).val
    rw [← q1218_actual_prefix_bottomEndEdge trace (ends.symm b)] at law
    simpa only [ends, Equiv.apply_symm_apply] using law
  have readC : (current.x c.val, current.v c.val) = (D.x (ends.symm c).val, D.v (ends.symm c).val) := by
    have law := q1218_actual_prefix_splittingData_phase trace D presentations regular (ends.symm c).val
    rw [← q1218_actual_prefix_bottomEndEdge trace (ends.symm c)] at law
    simpa only [ends, Equiv.apply_symm_apply] using law
  have firstPhase : (actual.x e, actual.v e) = (D.x (ends.symm b).val, D.v (ends.symm b).val) := phaseB.trans readB
  have secondPhase : (actual.x f, actual.v f) = (D.x (ends.symm c).val, D.v (ends.symm c).val) := phaseC.trans readC
  refine ⟨ends.symm b, ends.symm c, original, originalEnds, firstPhase, secondPhase, ?_⟩
  intro value
  have firstX : actual.x e = D.x (ends.symm b).val := congrArg Prod.fst firstPhase
  have secondX : actual.x f = D.x (ends.symm c).val := congrArg Prod.fst secondPhase
  rw [firstX, secondX]
  rfl

end Boltzmann.HardSphere
