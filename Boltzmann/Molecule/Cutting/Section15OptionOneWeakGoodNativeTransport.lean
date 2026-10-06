module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodNative
public import Boltzmann.Molecule.Cutting.Section15TransFinalShapes

/-!
# Weak-three transport to actual common-source complete outputs

Source: Definition 9.4(3a), (9.46), and Proposition 15.10(1).
Structural maps and literal port readers, not a supplied good-output
predicate, transfer each original witness. The prior output comes from
the same chronological list relation, and its reader is evaluated at the
same original point as the current reader. No independent image-support
interpretation is substituted for this cross-output dependence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem Section15WeakReadPiece.native_weakGoodThree
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {d : ℕ} {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {entry : Finset M.Atom × Finset M.Atom} {output : ToyCutReadOutput M d}
    (certificate : M.Section15WeakReadPiece d entry output)
    {priorRecords : List (Finset M.Atom × Finset M.Atom)} {priorOutputs : List (ToyCutReadOutput M d)}
    (prior : List.Forall₂ (fun out record => Nonempty (M.Section15WeakReadPiece d record out))
      priorOutputs priorRecords)
    {a : M.Atom} (singleton : entry.2 = {a})
    (good : M.Section15WeakGoodThree d epsilon support priorRecords entry.1 a) :
    M.Section15NativeWeakGoodThree d epsilon support priorOutputs output := by
  obtain ⟨shape, _, fixed, weak⟩ := good
  have nativeShape := (certificate.three path allC).mpr (singleton.symm ▸ shape)
  have inCut : a ∈ entry.2 := singleton.symm ▸ Finset.mem_singleton_self a
  let actualAtom := certificate.liftAtom ⟨a, inCut⟩
  have only : (Finset.univ : Finset output.1.incidence.Atom) = {actualAtom} := by
    obtain ⟨b, carrier, _⟩ := nativeShape
    have same : actualAtom = b := Finset.mem_singleton.mp (carrier ▸ Finset.mem_univ actualAtom)
    simpa only [same] using carrier
  have nativeC := certificate.map.isCMolecule (M.toyRefinementPiece_isCMolecule allC entry.1 entry.2)
  have atAtom (p : M.Port) (atSource : M.portAtom p = a) :
      output.1.incidence.portAtom (certificate.liftPort p (atSource.symm ▸ inCut)) = actualAtom := by
    simpa only [atSource, actualAtom] using certificate.liftPort_atom p (atSource.symm ▸ inCut)
  obtain ⟨fixedPort, fixedMember⟩ := fixed
  obtain ⟨fixedAt, fixedForm⟩ := (M.mem_fixedPiecePortsAt entry.1 {a} a fixedPort).mp fixedMember
  have fixedMember' : M.portAtom fixedPort ∈ entry.2 := fixedAt.symm ▸ inCut
  have nativeFixed : output.1.incidence.edgeForm
      (output.1.incidence.portEdge (certificate.liftPort fixedPort fixedMember')) = .nonemptyEnd .fixed := by
    rw [certificate.liftPort_form path allC, singleton]
    exact fixedForm
  have currentTime (z : Definition73AllEdgeRealAssociatedVariables d M) :
      (output.2 z).2 actualAtom = z.2 a := by
    rw [← atAtom fixedPort fixedAt]
    simpa only [fixedAt] using certificate.liftPort_time fixedPort fixedMember' z
  refine ⟨nativeShape, actualAtom, only, nativeC _,
    ⟨certificate.liftPort fixedPort fixedMember', atAtom fixedPort fixedAt, nativeFixed⟩, ?_⟩
  rcases weak with velocity | time
  · obtain ⟨p, q, hp, hq, distinct, pe, qe, close⟩ := velocity
    have pin : M.portAtom p ∈ entry.2 := hp.symm ▸ inCut
    have qin : M.portAtom q ∈ entry.2 := hq.symm ▸ inCut
    refine Or.inl ⟨certificate.liftPort p pin, certificate.liftPort q qin,
      atAtom p hp, atAtom q hq, certificate.liftPort_edges_distinct p q pin qin distinct, ?_, ?_, ?_⟩
    · obtain ⟨status, form⟩ := pe
      exact ⟨status, (certificate.liftPort_form path allC p pin).trans (singleton.symm ▸ form)⟩
    · obtain ⟨status, form⟩ := qe
      exact ⟨status, (certificate.liftPort_form path allC q qin).trans (singleton.symm ▸ form)⟩
    · intro z hz
      simpa only [certificate.liftPort_phase] using close z hz
  · obtain ⟨earlier, recorded, b, inEarlier, p, atB, form, close⟩ := time
    obtain ⟨previous, previousMember, ⟨earlierCertificate⟩⟩ :=
      section15_list_related prior.flip earlier recorded
    have retained : M.portAtom p ∈ earlier.2 := atB.symm ▸ inEarlier
    let actualPort := earlierCertificate.liftPort p retained
    refine Or.inr ⟨previous, previousMember, previous.1.incidence.portAtom actualPort,
      actualPort, rfl, ?_, ?_⟩
    · have forms := earlierCertificate.liftPort_form path allC p retained
      exact form.elim (fun free => Or.inl (forms.trans free)) (fun bond => Or.inr (forms.trans bond))
    · intro z hz
      rw [currentTime]
      have previousTime := earlierCertificate.liftPort_time p retained z
      simpa only [actualPort, previousTime, atB] using close z hz

end
end Boltzmann.Molecule.RawIncidence
