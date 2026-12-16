module

public import Boltzmann.Estimates.Prop1218ActualPrefixPortReader
public import Boltzmann.Estimates.Prop1218ActualPrefixLinkReader
public import Boltzmann.Molecule.Cutting.Good

/-!
# Read original splitting data along the actual deletion prefix

Use the existing actual stateTransport for phases and clocks, the genuine
bottom-end equivalence for initial links, and literal retained atoms and
ports for layer and cut history. Original regularity proves exact phase
readback; actual original link membership proves exact target membership.
No free target phase assignment, new history, or replacement link relation
is supplied. This does not yet realize a complete original operation tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Transport every field of the SAME original D by actual physical and
retained-carrier readers. Initial links are read only at actual bottom ends. -/
noncomputable def q1218_actual_prefix_splittingData
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) : target.incidence.SplittingData d := by
  classical
  let state : Definition73AllEdgeRealAssociatedVariables d source.incidence :=
    (fun e => (D.x e, D.v e), D.t)
  let transported := trace.stateTransport state
  let ends := q1218_actual_prefix_bottomEndEquiv trace
  exact {
    eps := D.eps
    eps_pos := D.eps_pos
    x := fun e => (transported.1 e).1
    v := fun e => (transported.1 e).2
    t := transported.2
    initialLink := fun e f => ∃ e₀ f₀ : target.incidence.BottomEnd,
      e₀.val = e ∧ f₀.val = f ∧ D.initialLink (ends.symm e₀).val (ends.symm f₀).val
    initialLink_symm := by
      rintro e f ⟨e₀, f₀, he, hf, linked⟩
      exact ⟨f₀, e₀, hf, he, D.initialLink_symm _ _ linked⟩
    precedesCut := fun S T => D.precedesCut
      (S.image trace.retainedAtomEmbedding) (T.image trace.retainedAtomEmbedding)
    freeEndOrBondIn := fun S p => D.freeEndOrBondIn
      (S.image trace.retainedAtomEmbedding) (q1218_actual_prefix_portEmbedding trace p)
    layer := fun a => D.layer (trace.retainedAtomEmbedding a) }

/-- Epsilon, clocks, layers and both actual history readers retain their
original values; no phase or goodness assumption is needed for these readers. -/
theorem q1218_actual_prefix_splittingData_readers
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) :
    let current := q1218_actual_prefix_splittingData trace D
    current.eps = D.eps ∧
      (∀ atom, current.t atom = D.t (trace.retainedAtomEmbedding atom)) ∧
      (∀ atom, current.layer atom = D.layer (trace.retainedAtomEmbedding atom)) ∧
      (∀ S T, current.precedesCut S T ↔ D.precedesCut
        (S.image trace.retainedAtomEmbedding) (T.image trace.retainedAtomEmbedding)) ∧
      (∀ S p, current.freeEndOrBondIn S p ↔ D.freeEndOrBondIn
        (S.image trace.retainedAtomEmbedding) (q1218_actual_prefix_portEmbedding trace p)) := by
  exact ⟨rfl, q1218_actual_prefix_clock trace (fun e => (D.x e, D.v e), D.t),
    fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- The actual quotient reads both physical coordinates of EVERY original
edge exactly under the original D's regular contact condition. -/
theorem q1218_actual_prefix_splittingData_phase
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom,
      ((fun e => (D.x e, D.v e)), D.t) ∈
        (presentations atom).definition73RegularContactStateSet D.eps)
    (edge : source.incidence.Edge) :
    ((q1218_actual_prefix_splittingData trace D).x (trace.edgeMap edge),
      (q1218_actual_prefix_splittingData trace D).v (trace.edgeMap edge)) = (D.x edge, D.v edge) := by
  exact q1218_actual_prefix_phase trace presentations D.eps
    (fun e => (D.x e, D.v e), D.t) regular edge

/-- At an actual target port, phase reads the SAME retained original port,
without an arbitrary section of the quotient or a synthetic phase. -/
theorem q1218_actual_prefix_splittingData_portPhase
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom,
      ((fun e => (D.x e, D.v e)), D.t) ∈
        (presentations atom).definition73RegularContactStateSet D.eps)
    (port : target.incidence.Port) :
    ((q1218_actual_prefix_splittingData trace D).x (target.incidence.portEdge port),
      (q1218_actual_prefix_splittingData trace D).v (target.incidence.portEdge port)) =
        (D.x (source.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
          D.v (source.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port))) := by
  exact q1218_actual_prefix_portPhase trace presentations D.eps
    (fun e => (D.x e, D.v e), D.t) regular port

/-- Initial links read their exact original bottom ends in both directions. -/
theorem q1218_actual_prefix_splittingData_initialLink
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (first second : target.incidence.BottomEnd) :
    (q1218_actual_prefix_splittingData trace D).initialLink first.val second.val ↔
      D.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm first).val
        ((q1218_actual_prefix_bottomEndEquiv trace).symm second).val := by
  constructor
  · rintro ⟨e, f, he, hf, linked⟩
    have sameE : e = first := Subtype.ext he
    have sameF : f = second := Subtype.ext hf
    simpa only [sameE, sameF] using linked
  · intro linked
    exact ⟨first, second, rfl, rfl, linked⟩

/-- If original D uses the molecule's actual initial links, so does the
transported D. This discharges target link alignment from literal source data. -/
theorem q1218_actual_prefix_splittingData_originalLinks
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (originalLinks : ∀ e f : source.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ source.links.linkPairFinset)
    (first second : target.incidence.BottomEnd) :
    (q1218_actual_prefix_splittingData trace D).initialLink first.val second.val ↔
      Sym2.mk first second ∈ target.links.linkPairFinset := by
  rw [q1218_actual_prefix_splittingData_initialLink, originalLinks]
  simpa only [Equiv.apply_symm_apply] using
    (q1218_actual_prefix_linkPair_iff trace
      ((q1218_actual_prefix_bottomEndEquiv trace).symm first)
      ((q1218_actual_prefix_bottomEndEquiv trace).symm second)).symm

end Boltzmann.HardSphere
