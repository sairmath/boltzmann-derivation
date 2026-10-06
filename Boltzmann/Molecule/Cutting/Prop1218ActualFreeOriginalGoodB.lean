module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceBond
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData

/-!
# Actual free-output 33B witnesses retain the original physical D

For a parent-convex selection, the established physical reader gives
the original velocity at every literal port. Atom clocks and epsilon
are unchanged. Decode the same two C-atoms and the same two end ports;
the exact piece-bond law preserves their end status. The positive
velocity separation also proves that the original edges are distinct.
Thus the same physical witness proves original 33B goodness, without an
arbitrary native D, a diagonal assignment or a new execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- A physical actual-output Good33B witness proves goodness of its
literal decoded original 33B piece under the same original D. -/
theorem p1218_actual_free_goodThirtyThreeB_original
    (data : MoleculeData) (wf : data.WellFormed)
    (A E : Finset data.incidence.Atom) (inside : E ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ E)
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ B : Finset free.incidence.Atom,
      free.incidence.GoodThirtyThreeB V B nativeD →
      data.incidence.PieceIsThirtyThreeB (Finset.univ \ E) (B.image decode) →
        data.incidence.GoodThirtyThreeB (Finset.univ \ E) (B.image decode) D := by
  intro free atoms decode V nativeD B good originalShape
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  obtain ⟨kinds, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have velocities (p : free.incidence.Port) :
      nativeD.v (free.incidence.portEdge p) = D.v (M.portEdge (ports p).val) := by
    have phase := (p1218_actual_output_splittingData_phase data wf A true D
      (free.incidence.portEdge p)).trans
        (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun e => (D.x e, D.v e)) p)
    exact congrArg Prod.snd phase
  have ends (m : free.incidence.Atom) (p : free.incidence.Port)
      (ending : free.incidence.PieceEndAt V B m p) :
      M.PieceEndAt (Finset.univ \ E) (B.image decode) (decode m) (ports p).val := by
    refine ⟨(owner p).trans (congrArg decode ending.1), ?_⟩
    intro bond
    exact ending.2 ((p1218_actual_free_piece_bond_iff data wf A E inside B p).mpr bond)
  obtain ⟨_nativeShape, first, last, different, pair, firstC, lastC,
    ⟨m, which, pI, pJ, endI, endJ, _nativeDifferent, separated⟩, timeSeparated⟩ := good
  change D.epsUpsilon ≤ dist (nativeD.v (free.incidence.portEdge pI))
    (nativeD.v (free.incidence.portEdge pJ)) at separated
  rw [velocities pI, velocities pJ] at separated
  change D.epsUpsilon ≤ |D.t (decode first) - D.t (decode last)| at timeSeparated
  refine ⟨originalShape, decode first, decode last, fun same => different (injective same), ?_,
    (kinds first).symm.trans firstC, (kinds last).symm.trans lastC, ?_, timeSeparated⟩
  · rw [pair, Finset.image_insert, Finset.image_singleton]
  · refine ⟨decode m, which.elim (fun h => Or.inl (congrArg decode h))
      (fun h => Or.inr (congrArg decode h)), (ports pI).val, (ports pJ).val,
      ends m pI endI, ends m pJ endJ, ?_, separated⟩
    intro same
    have zero : dist (D.v (M.portEdge (ports pI).val)) (D.v (M.portEdge (ports pJ).val)) = 0 :=
      dist_eq_zero.mpr (congrArg D.v same)
    exact (not_le_of_gt D.epsUpsilon_pos) (separated.trans_eq zero)

end Boltzmann.Molecule.RawIncidence
