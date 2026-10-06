module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData

/-!
# Physical output goodness reads the same history and inherited links

The physical splitting data already records literal images of past pieces
and their original port histories. Its links exist only on inherited edges.
Decode such an edge through the actual restriction and untouched raw-cut
fiber: the resulting link uses precisely the original edges of these ports.
No new link or cut ordering is chosen.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents OvSegment.GeneralCutRaw

/-- The actual physical output's initial-link witness names exactly the
two original edges read at its literal ports, on either output side. -/
theorem p1218_actual_output_splittingData_initialLink_ports
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let output := generalCutOutputData data wf selection side
    let ports := generalCutOutputPortEquiv data wf selection side
    let nativeD := p1218_actual_output_splittingData data wf selection side D
    ∀ p q : output.incidence.Port,
      nativeD.initialLink (output.incidence.portEdge p) (output.incidence.portEdge q) →
        D.initialLink (data.incidence.portEdge (ports p).val)
          (data.incidence.portEdge (ports q).val) := by
  intro output ports nativeD p q linked
  let R := generalCutOutputRealization data wf selection side
  let naming := generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic selection
  let edges := generalCutOutputEdgeEquiv data wf selection side
  let inherited (e : output.incidence.Edge) : Option data.incidence.Edge :=
    match naming.symm (edges e).val with
    | Sum.inl original => some original.val
    | Sum.inr _ => none
  have read (r : output.incidence.Port) (e : data.incidence.Edge)
      (retained : inherited (output.incidence.portEdge r) = some e) :
      data.incidence.portEdge (ports r).val = e := by
    have edgeDecode : (edges (output.incidence.portEdge r)).val =
        (generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).portEdge (ports r).val := by
      change (R.edgeEquiv.symm (output.incidence.portEdge r)).val = (R.portEquiv.symm r).edge.val
      have mapped := congrArg (fun edge => (R.edgeEquiv.symm edge).val)
        (R.portEdge_map (R.portEquiv.symm r))
      simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using mapped
    dsimp only [inherited] at retained
    rw [edgeDecode] at retained
    cases named : naming.symm
        ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).portEdge (ports r).val) with
    | inl original =>
        rw [named] at retained
        have originalEq : original.val = e := Option.some.inj retained
        have rawEq := congrArg naming named
        simp only [Equiv.apply_symm_apply] at rawEq
        exact ((generalCutRaw_untouched_fiber wf.linePathWellFormed wf.parentAcyclic
          selection original (ports r).val).mp rawEq).trans originalEq
    | inr affected =>
        rw [named] at retained
        cases retained
  change ∃ e f, inherited (output.incidence.portEdge p) = some e ∧
    inherited (output.incidence.portEdge q) = some f ∧ D.initialLink e f at linked
  obtain ⟨e, f, first, second, original⟩ := linked
  rwa [read p e first, read q f second]

/-- Earlier atoms and their stored free/bond port histories are read at
the literal images of the very same earlier pieces. -/
theorem p1218_actual_output_splittingData_prior
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let output := generalCutOutputData data wf selection side
    let atoms := generalCutOutputAtomEquiv data wf selection side
    let ports := generalCutOutputPortEquiv data wf selection side
    let decode := fun a : output.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf selection side D
    (∀ (B : Finset output.incidence.Atom) (a : output.incidence.Atom),
      output.incidence.PriorAtom nativeD B a →
        data.incidence.PriorAtom D (B.image decode) (decode a)) ∧
    (∀ (B : Finset output.incidence.Atom) (a : output.incidence.Atom) (p : output.incidence.Port),
      output.incidence.PriorFreeEndOrBond nativeD B a p →
        data.incidence.PriorFreeEndOrBond D (B.image decode) (decode a) (ports p).val) := by
  intro output atoms ports decode nativeD
  constructor
  · rintro B a ⟨earlier, ordered, member⟩
    exact ⟨earlier.image decode, ordered, Finset.mem_image.mpr ⟨a, member, rfl⟩⟩
  · rintro B a p ⟨earlier, ordered, member, owner, history⟩
    obtain ⟨_, literalOwner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf selection side
    exact ⟨earlier.image decode, ordered, Finset.mem_image.mpr ⟨a, member, rfl⟩,
      (literalOwner p).trans (congrArg decode owner), history⟩

end Boltzmann.Molecule.RawIncidence
