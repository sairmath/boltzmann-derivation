module

public import Boltzmann.Estimates.Prop97C12CertifiedOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport
public import Boltzmann.Estimates.Prop1218ActualPrefixPhysicalState
public import Boltzmann.Estimates.Prop1217ActualFreeWeakPairs

/-!
# The certified C12 native lower carrier on the final qualified leaf

Read the native source at the literal image of the same final restriction.
Original regular contact survives the actual deletion trace and makes the
general-cut reader preserve every retained port phase for any free set.
Lift weak-atom witnesses through the actual port equivalence and transport
weak pairs through the published physical correspondence. Native zero weak
count therefore gives zero count on the literal atom image in the parent.

The only public input is the frozen CertifiedOutput. Its nativeLower field
must still be produced by cc from the selected branch. This transport does
not choose that branch or prove the C12 producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree.P818
open RawIncidence.Definition73AtomBranchPresentation
open OvSegment.GeneralCutPhaseReader OvSegment.GeneralCutRegularContactSupport

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem leaf_contact
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    ∀ state ∈ (goodnessContext input word leaf).restriction, ∀ atom,
      state ∈ ((word.trace leaf.1).target_wellFormed.definition73AtomBranchPresentationFamily
        atom).definition73RegularContactStateSet epsilon := by
  intro state member atom
  change state ∈ definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    ((word.trace leaf.1).target_isFull input.full) ''
      (stageMap (word.trace leaf.1) input.full ''
        (input.support ∩ originalCell input word leaf)) at member
  obtain ⟨currentState, ⟨originalState, originalMember, rfl⟩, rfl⟩ := member
  have contact := q1218_actual_prefix_regularContact (word.trace leaf.1) input.presentations
    epsilon (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full originalState)
    originalMember.1.2
    (word.trace leaf.1).target_wellFormed.definition73AtomBranchPresentationFamily atom
  simpa only [stageMap, MeasurableEquiv.apply_symm_apply] using contact

private theorem port_phase
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition94Variables d data.incidence)
    (contact : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (p : (generalCutOutputData data wf A true).incidence.Port) :
    (q1217ActualOutputState data wf A true d state).1
        ((generalCutOutputData data wf A true).incidence.portEdge p) =
      state.1 (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true p).val) := by
  let r := generalCutOutputRealization data wf A true
  have mapped := congrArg (fun edge => (r.edgeEquiv.symm edge).val)
    (r.portEdge_map (r.portEquiv.symm p))
  have edgeRead : (generalCutOutputEdgeEquiv data wf A true
      ((generalCutOutputData data wf A true).incidence.portEdge p)).val =
      (generalCutData data wf A).incidence.portEdge
        (generalCutOutputPortEquiv data wf A true p).val := by
    change (r.edgeEquiv.symm
      ((generalCutOutputData data wf A true).incidence.portEdge p)).val = _
    calc
      _ = (r.portEquiv.symm p).edge.val := by
        simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using mapped
      _ = _ := rfl
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d state.1 _ = _
  rw [edgeRead]
  exact congrFun (generalCutPhaseReader_port_function_of_regularContact
    wf.linePathWellFormed A d wf.parentAcyclic presentations epsilon state contact)
      (generalCutOutputPortEquiv data wf A true p).val

/-- Only epsilon, velocities and clocks enter Definition 12.16. The other
fields retain the target's static links/layers and the empty cutting history. -/
private def physicalData (data : MoleculeData) {d : ℕ} (epsilon : ℝ)
    (positive : 0 < epsilon) (state : Definition94Variables d data.incidence) :
    data.incidence.SplittingData d where
  eps := epsilon
  eps_pos := positive
  x := fun e => (state.1 e).1
  v := fun e => (state.1 e).2
  t := state.2
  initialLink := fun e f => ∃ first second : data.incidence.BottomEnd,
    first.val = e ∧ second.val = f ∧ Sym2.mk first second ∈ data.links.linkPairFinset
  initialLink_symm := by
    rintro e f ⟨first, second, firstAt, secondAt, linked⟩
    refine ⟨second, first, secondAt, firstAt, ?_⟩
    simpa only [Sym2.eq_swap] using linked
  precedesCut := fun _ _ => False
  freeEndOrBondIn := fun _ _ => False
  layer := fun atom => (data.layers.atomLayer atom).val

private theorem mapped_zero_count
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition94Variables d data.incidence)
    (contact : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (nativeD : (generalCutOutputData data wf A true).incidence.SplittingData d)
    (eps : nativeD.eps = epsilon)
    (velocity : ∀ e, nativeD.v e = ((q1217ActualOutputState data wf A true d state).1 e).2)
    (time : nativeD.t = (q1217ActualOutputState data wf A true d state).2)
    (L : Finset (generalCutOutputData data wf A true).incidence.Atom)
    (zero : (generalCutOutputData data wf A true).incidence.definition1216WeakDegeneracyCount
      nativeD L = 0) :
    ∃ D : data.incidence.SplittingData d,
      D.eps = epsilon ∧ (∀ e, D.v e = (state.1 e).2) ∧ D.t = state.2 ∧
        data.incidence.definition1216WeakDegeneracyCount D
          (L.map (outputAtomEmbedding data wf A true)) = 0 := by
  let F := generalCutOutputData data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  let decode := fun n : F.incidence.Atom => (atoms n).val
  let port := fun p : F.incidence.Port => (ports p).val
  let D := physicalData data epsilon (eps ▸ nativeD.eps_pos) state
  let nativeWf := generalCutOutputData_wellFormed data wf A true
  obtain ⟨kinds, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have threshold : nativeD.epsUpsilon = D.epsUpsilon :=
    congrArg (fun scale : ℝ => scale ^ upsilon d) eps
  have velocities (p : F.incidence.Port) :
      nativeD.v (F.incidence.portEdge p) = D.v (data.incidence.portEdge (port p)) :=
    (velocity _).trans (congrArg Prod.snd (port_phase data wf A epsilon presentations state contact p))
  have atomBack (n : F.incidence.Atom)
      (weak : data.incidence.definition1216WeaklyDegenerateAtom D (decode n)) :
      F.incidence.definition1216WeaklyDegenerateAtom nativeD n := by
    obtain ⟨e, f, kind, incidentE, incidentF, different, close⟩ := weak
    obtain ⟨p, pOwner, pEdge⟩ := (data.incidence.mem_edgesAtAtom _ e).mp incidentE
    obtain ⟨q, qOwner, qEdge⟩ := (data.incidence.mem_edgesAtAtom _ f).mp incidentF
    have lift (p : data.incidence.Port) (atN : data.incidence.portAtom p = decode n) :
        ∃ native : F.incidence.Port, port native = p ∧ F.incidence.portAtom native = n := by
      have selected : decide (data.incidence.portAtom p ∈ A) = true := by
        rw [atN]
        exact decide_eq_true (of_decide_eq_true (atoms n).property)
      let native := ports.symm ⟨p, selected⟩
      have decoded : port native = p := congrArg Subtype.val (ports.apply_symm_apply ⟨p, selected⟩)
      refine ⟨native, decoded, ?_⟩
      apply atoms.injective
      apply Subtype.ext
      exact (owner native).symm.trans (by rw [show (ports native).val = p from decoded, atN])
    obtain ⟨P, decodedP, ownerP⟩ := lift p pOwner
    obtain ⟨Q, decodedQ, ownerQ⟩ := lift q qOwner
    have differentNative : F.incidence.portEdge P ≠ F.incidence.portEdge Q := by
      intro sameEdge
      have samePort := F.incidence.portEdge_injOn_portsAtAtom
        nativeWf.linePathWellFormed nativeWf.parentAcyclic n
        ((F.incidence.mem_portsAtAtom n P).mpr ownerP)
        ((F.incidence.mem_portsAtAtom n Q).mpr ownerQ) sameEdge
      have originalPorts : p = q := decodedP.symm.trans ((congrArg port samePort).trans decodedQ)
      exact different (pEdge.symm.trans ((congrArg data.incidence.portEdge originalPorts).trans qEdge))
    refine ⟨F.incidence.portEdge P, F.incidence.portEdge Q, (kinds n).trans kind,
      (F.incidence.mem_edgesAtAtom _ _).mpr ⟨P, ownerP, rfl⟩,
      (F.incidence.mem_edgesAtAtom _ _).mpr ⟨Q, ownerQ, rfl⟩, differentNative, ?_⟩
    change dist (nativeD.v _) (nativeD.v _) ≤ nativeD.epsUpsilon
    rwa [threshold, velocities P, velocities Q, decodedP, decodedQ, pEdge, qEdge]
  have pairBack (a b : F.incidence.Atom)
      (weak : data.incidence.definition1216WeaklyDegeneratePair D (decode a) (decode b)) :
      F.incidence.definition1216WeaklyDegeneratePair nativeD a b := by
    have native := (q1217_actual_free_weak_pair_iff data wf A D a b).mpr weak
    obtain ⟨different, adjacent, first, second, close⟩ := native
    refine ⟨different, adjacent, first, second, ?_⟩
    rw [threshold, time]
    exact close
  have zeros := Nat.add_eq_zero_iff.mp zero
  have emptyNativeAtoms : F.incidence.definition1216WeaklyDegenerateAtoms nativeD L = ∅ :=
    Finset.card_eq_zero.mp zeros.1
  have emptyNativePairs : F.incidence.definition1216WeaklyDegeneratePairs nativeD L = ∅ :=
    Finset.card_eq_zero.mp zeros.2
  have noAtom (a : F.incidence.Atom) (member : a ∈ L)
      (weak : F.incidence.definition1216WeaklyDegenerateAtom nativeD a) : False := by
    have bad := definition1216_mem_weaklyDegenerateAtoms.mpr ⟨member, weak⟩
    rw [emptyNativeAtoms] at bad
    simp at bad
  have noPair (a b : F.incidence.Atom) (ha : a ∈ L) (hb : b ∈ L)
      (weak : F.incidence.definition1216WeaklyDegeneratePair nativeD a b) : False := by
    have bad : ({a, b} : Finset F.incidence.Atom) ∈
        F.incidence.definition1216WeaklyDegeneratePairs nativeD L := by
      apply definition1216_mem_weaklyDegeneratePairs.mpr
      refine ⟨⟨?_, ?_⟩, a, by simp, b, by simp, weak⟩
      · intro n member
        simp only [Finset.mem_insert, Finset.mem_singleton] at member
        exact member.elim (fun same => same ▸ ha) (fun same => same ▸ hb)
      · simp [weak.1]
    rw [emptyNativePairs] at bad
    simp at bad
  have emptyAtoms : data.incidence.definition1216WeaklyDegenerateAtoms D
      (L.map (outputAtomEmbedding data wf A true)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨inside, weak⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp inside
    exact noAtom n hn (atomBack n weak)
  have emptyPairs : data.incidence.definition1216WeaklyDegeneratePairs D
      (L.map (outputAtomEmbedding data wf A true)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro pair member
    obtain ⟨⟨inside, _⟩, a, ha, b, hb, weak⟩ :=
      definition1216_mem_weaklyDegeneratePairs.mp member
    obtain ⟨x, hx, sameX⟩ := Finset.mem_map.mp (inside ha)
    obtain ⟨y, hy, sameY⟩ := Finset.mem_map.mp (inside hb)
    apply noPair x y hx hy (pairBack x y ?_)
    change data.incidence.definition1216WeaklyDegeneratePair D
      (outputAtomEmbedding data wf A true x) (outputAtomEmbedding data wf A true y)
    rwa [sameX, sameY]
  refine ⟨D, rfl, fun _ => rfl, rfl, ?_⟩
  unfold definition1216WeakDegeneracyCount
  simp only [emptyAtoms, emptyPairs, Finset.card_empty, Nat.zero_add]

/-- The same certified Output has the lower no-weak export on each final
leaf's own target and literal qualified restriction. -/
theorem q97_lowerNoWeakExport_of_certifiedC12Output
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (certificate : CertifiedOutput constants input) :
    Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport
      certificate.output := by
  intro leaf X member kind state stateMember
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
  cases certificate.thirtyThreeBSource leaf with
  | noThirtyThreeB none => exact False.elim (none i X atIndex kind)
  | native src =>
      let N := certificate.output.word.target leaf.1
      let wf := (certificate.output.word.trace leaf.1).target_wellFormed
      let reader := q1217ActualOutputState N wf src.freeSet true d
      have nativeMember : reader state ∈ (src.native.run ⟨CutMolecule.optional
          (CutComponent.remainderOf (c12FreeOutput certificate.output.word leaf src.freeSet).incidence
            Finset.univ), src.start⟩).restriction := by
        rw [← src.restriction]
        exact Set.mem_image_of_mem reader stateMember
      obtain ⟨Y, nativeAt, nativeKind, sameAtoms⟩ := src.thirtyThreeB i X atIndex kind
      obtain ⟨L, inside, nativeD, eps, velocity, time, zero⟩ :=
        src.nativeLower i Y nativeAt nativeKind (reader state) nativeMember
      obtain ⟨D, epsD, velocityD, timeD, zeroD⟩ := mapped_zero_count N wf src.freeSet epsilon
        wf.definition73AtomBranchPresentationFamily state
        (leaf_contact input certificate.output.word leaf state stateMember)
        nativeD eps velocity time L zero
      refine ⟨L.map (outputAtomEmbedding N wf src.freeSet true), ?_,
        D, epsD, velocityD, timeD, zeroD⟩
      rw [sameAtoms]
      intro a ha
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_map.mpr ⟨n, inside hn, rfl⟩

end

end Boltzmann.HardSphere.Proposition97Qualified
