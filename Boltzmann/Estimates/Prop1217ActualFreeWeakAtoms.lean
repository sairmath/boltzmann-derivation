module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOriginalGoodThree

/-!
# Weakly degenerate atoms on an actual convex free output

The physical output reader preserves the two incident velocity witnesses
at every retained atom. The literal port equivalence and well-formedness
preserve their distinctness in both directions. No phase diagonal or
replacement splitting data is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Definition 12.16 weak atom degeneracy is exactly preserved by the
actual physical free output on a parent-convex selection. -/
theorem q1217_actual_free_convex_weak_atom_iff
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ n : free.incidence.Atom,
      free.incidence.definition1216WeaklyDegenerateAtom nativeD n ↔
        data.incidence.definition1216WeaklyDegenerateAtom D (atoms n).val := by
  classical
  intro free atoms nativeD n
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let decode := fun p : free.incidence.Port => (ports p).val
  let nativeWf := generalCutOutputData_wellFormed data wf A true
  obtain ⟨kinds, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have velocities (p : free.incidence.Port) :
      nativeD.v (free.incidence.portEdge p) = D.v (M.portEdge (decode p)) :=
    congrArg Prod.snd ((p1218_actual_output_splittingData_phase data wf A true D
      (free.incidence.portEdge p)).trans
        (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun e => (D.x e, D.v e)) p))
  constructor
  · rintro ⟨e, f, kind, incidentE, incidentF, different, close⟩
    obtain ⟨p, pOwner, rfl⟩ := (free.incidence.mem_edgesAtAtom n e).mp incidentE
    obtain ⟨q, qOwner, rfl⟩ := (free.incidence.mem_edgesAtAtom n f).mp incidentF
    change dist (nativeD.v _) (nativeD.v _) ≤ D.epsUpsilon at close
    rw [velocities p, velocities q] at close
    refine ⟨M.portEdge (decode p), M.portEdge (decode q), (kinds n).symm.trans kind,
      (M.mem_edgesAtAtom _ _).mpr ⟨decode p, ?_, rfl⟩,
      (M.mem_edgesAtAtom _ _).mpr ⟨decode q, ?_, rfl⟩,
      p1218_actual_free_port_edges_distinct data wf A p q (pOwner.trans qOwner.symm) different, close⟩
    · exact (owner p).trans (congrArg (fun a => (atoms a).val) pOwner)
    · exact (owner q).trans (congrArg (fun a => (atoms a).val) qOwner)
  · rintro ⟨e, f, kind, incidentE, incidentF, different, close⟩
    obtain ⟨p, pOwner, pEdge⟩ := (M.mem_edgesAtAtom _ e).mp incidentE
    obtain ⟨q, qOwner, qEdge⟩ := (M.mem_edgesAtAtom _ f).mp incidentF
    have lift (p : M.Port) (atN : M.portAtom p = (atoms n).val) :
        ∃ native : free.incidence.Port, decode native = p ∧ free.incidence.portAtom native = n := by
      have selected : decide (M.portAtom p ∈ A) = true := by
        rw [atN]
        exact decide_eq_true (of_decide_eq_true (atoms n).property)
      let native := ports.symm ⟨p, selected⟩
      have decoded : decode native = p := congrArg Subtype.val (ports.apply_symm_apply ⟨p, selected⟩)
      refine ⟨native, decoded, ?_⟩
      apply atoms.injective
      apply Subtype.ext
      exact (owner native).symm.trans (by rw [show (ports native).val = p from decoded, atN])
    obtain ⟨P, decodedP, ownerP⟩ := lift p pOwner
    obtain ⟨Q, decodedQ, ownerQ⟩ := lift q qOwner
    have differentNative : free.incidence.portEdge P ≠ free.incidence.portEdge Q := by
      intro sameEdge
      have samePort := free.incidence.portEdge_injOn_portsAtAtom
        nativeWf.linePathWellFormed nativeWf.parentAcyclic n
        ((free.incidence.mem_portsAtAtom n P).mpr ownerP)
        ((free.incidence.mem_portsAtAtom n Q).mpr ownerQ) sameEdge
      have originalPorts : p = q := decodedP.symm.trans ((congrArg decode samePort).trans decodedQ)
      exact different (pEdge.symm.trans ((congrArg M.portEdge originalPorts).trans qEdge))
    refine ⟨free.incidence.portEdge P, free.incidence.portEdge Q, (kinds n).trans kind,
      (free.incidence.mem_edgesAtAtom _ _).mpr ⟨P, ownerP, rfl⟩,
      (free.incidence.mem_edgesAtAtom _ _).mpr ⟨Q, ownerQ, rfl⟩, differentNative, ?_⟩
    change dist (nativeD.v _) (nativeD.v _) ≤ D.epsUpsilon
    rwa [velocities P, velocities Q, decodedP, decodedQ, pEdge, qEdge]

end Boltzmann.HardSphere
