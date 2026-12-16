module

public import Boltzmann.Estimates.Prop1217ActualRestrictionLink
public import Boltzmann.Molecule.Cutting.Definition94

/-!
# Actual cut-output links and layers for Definition 9.4

The unchanged physical output reader links only inherited original edges.
If its source links name actual original bottom pairs, both inherited ends
are retained in this output, so the SAME raw link is internal and supplies
the actual output link.  New affected copies acquire no invented links.
The atom-layer reader likewise follows the actual component restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutData
open OvSegment.GeneralCutRaw OvSegment.GeneralCutInheritedEnds

private noncomputable def inherited (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (e : (generalCutOutputData data wf A side).incidence.Edge) : Option data.incidence.Edge :=
  match (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic A).symm
    (generalCutOutputEdgeEquiv data wf A side e).val with
  | Sum.inl old => some old.val
  | Sum.inr _ => none

private theorem inherited_bottom (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (e : (generalCutOutputData data wf A side).incidence.Edge) (old : data.incidence.BottomEnd)
    (read : inherited data wf A side e = some old.val) :
    ∃ ending : (generalCutOutputData data wf A side).incidence.BottomEnd,
      ending.val = e ∧
      ((generalCutOutputRealization data wf A side).bottomEndEquiv.symm ending).val =
        generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A old := by
  let R := generalCutOutputRealization data wf A side
  let naming := generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic A
  let edges := generalCutOutputEdgeEquiv data wf A side
  let embedded := generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A old
  have raw : (edges e).val = embedded.val := by
    change (match naming.symm (edges e).val with
      | Sum.inl original => some original.val | Sum.inr _ => none) = some old.val at read
    cases named : naming.symm (edges e).val with
    | inl original =>
      rw [named] at read
      have same : original.val = old.val := Option.some.inj read
      have decoded := congrArg naming named
      rw [Equiv.apply_symm_apply] at decoded
      rw [decoded]
      change naming (Sum.inl original) = naming (Sum.inl
        (generalCutEndUntouched wf.linePathWellFormed A
          ⟨old.val, ((data.incidence.isBottomEnd_iff old.val).mp old.property).1⟩))
      exact congrArg (fun edge => naming (Sum.inl edge)) (Subtype.ext same)
    | inr affected => rw [named] at read; cases read
  change (R.edgeEquiv.symm e).val = embedded.val at raw
  have selected := ((generalCutData data wf A).mem_edgesInMoleculeComponents_iff _ _).mp
    (R.edgeEquiv.symm e).property
  rw [raw] at selected
  let retained : ComponentRestrictionBottomEnd (generalCutData data wf A)
      (generalCutOutputComponents data wf A side) := ⟨embedded, selected⟩
  refine ⟨R.bottomEndEquiv retained, ?_, ?_⟩
  · rw [R.bottomEndEquiv_edge]
    have same : (⟨retained.val.val,
        ((generalCutData data wf A).mem_edgesInMoleculeComponents_iff _ _).mpr retained.property⟩ :
        ComponentRestrictionEdge (generalCutData data wf A) (generalCutOutputComponents data wf A side)) =
          R.edgeEquiv.symm e := Subtype.ext raw.symm
    rw [same, Equiv.apply_symm_apply]
  · rw [Equiv.symm_apply_apply]

/-- The existing physical output link relation implies the genuine
Definition 9.4 initial link on that SAME output, without changing D. -/
theorem q1217_actual_output_linksEdges
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) (side : Bool)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (original : ∀ e f, D.initialLink e f → ∃ first second : data.incidence.BottomEnd,
      first.val = e ∧ second.val = f ∧ Sym2.mk first second ∈ data.links.linkPairFinset)
    (e f : (generalCutOutputData data wf A side).incidence.Edge)
    (linked : (p1218_actual_output_splittingData data wf A side D).initialLink e f) :
    LinksEdges (generalCutOutputData data wf A side).links e f := by
  change ∃ a b, inherited data wf A side e = some a ∧
    inherited data wf A side f = some b ∧ D.initialLink a b at linked
  obtain ⟨a, b, readA, readB, old⟩ := linked
  obtain ⟨first, second, firstEdge, secondEdge, pair⟩ := original a b old
  subst a
  subst b
  obtain ⟨nativeFirst, firstNative, firstRead⟩ := inherited_bottom data wf A side e first readA
  obtain ⟨nativeSecond, secondNative, secondRead⟩ := inherited_bottom data wf A side f second readB
  obtain ⟨link, ends⟩ := (data.links.mem_linkPairFinset _).mp pair
  have rawPair := generalCutLinks_linkEnds data wf A link
  rw [ends, Sym2.map_mk] at rawPair
  obtain ⟨native, nativePair⟩ := q1217_actual_restriction_link_from_pair
    (generalCutOutputRealization data wf A side) nativeFirst nativeSecond link
    (by rw [firstRead, secondRead]; exact rawPair)
  subst e
  subst f
  exact ⟨nativeFirst.val, nativeSecond.val, native, nativeFirst.property, nativeSecond.property,
    nativePair, (generalCutOutputData data wf A side).incidence.sameMaximalOvSegment_refl _,
    (generalCutOutputData data wf A side).incidence.sameMaximalOvSegment_refl _⟩

/-- The physical output layer reader equals the actual output layer,
proved through the same retained atom and whole-cut layer identities. -/
theorem q1217_actual_output_layer_reader
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) (side : Bool)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (original : ∀ n : data.incidence.Atom, D.layer n = (data.layers.atomLayer n).val)
    (n : (generalCutOutputData data wf A side).incidence.Atom) :
    (p1218_actual_output_splittingData data wf A side D).layer n =
      ((generalCutOutputData data wf A side).layers.atomLayer n).val := by
  change D.layer (generalCutOutputAtomEquiv data wf A side n).val = _
  rw [original]
  rfl

end Boltzmann.HardSphere
