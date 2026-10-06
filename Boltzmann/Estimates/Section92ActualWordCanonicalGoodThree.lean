module

public import Boltzmann.Estimates.Section92ActualWordComponentDispatch
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry
public import Boltzmann.Molecule.ActualNormalCFixedReadback

/-!
# Original good-three ports at the actual canonical C head

The last original component is the first peeled component of the reversed
word plan when it is a `{3}`. The actual legal run covers every atom and its
components are disjoint, so its earlier atoms leave exactly this singleton.
The run's real broken-segment invariant, followed by the existing actual
C-port decoder, identifies its fixed ports with the fixed ports of the SAME
canonical C child. Initial-gain goodness is retained, not replaced by an
old classification. This is the root head of the same-word recursion;
the remaining heads, phase/event consumption and whole J rate remain open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordCanonicalGoodThree

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition.Blocks MixedFixedRootComposition.Reorder.Word
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors ActualNormalCNativeState
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open GeneralCutOutputRegular

noncomputable section

private theorem union_disjoint {M : RawIncidence} (mol : M.CutMolecule)
    (X : M.CutComponent) (disjoint : ∀ Y ∈ mol, Disjoint Y.atoms X.atoms) :
    Disjoint (CutMolecule.atomsUnion mol) X.atoms := by
  induction mol with
  | nil => simp [CutMolecule.atomsUnion]
  | cons Y rest ih =>
      rw [atomsUnion_cons]
      exact Finset.disjoint_union_left.mpr
        ⟨disjoint Y List.mem_cons_self,
          ih (fun Z member => disjoint Z (List.mem_cons_of_mem Y member))⟩

private theorem last_surviving_atoms {M : RawIncidence} (mol : M.CutMolecule)
    (pairwise : mol.Pairwise (fun X Y => Disjoint X.atoms Y.atoms))
    (cover : CutMolecule.atomsUnion mol = Finset.univ)
    {i : ℕ} {X : M.CutComponent} {site : M.Atom}
    (lookup : mol[i]? = some X) (last : i + 1 = mol.length) (atoms : X.atoms = {site}) :
    Finset.univ \ CutMolecule.atomsUnion (mol.take i) = {site} := by
  have split : mol = mol.take i ++ [X] := by
    have split := split_at lookup
    simpa only [last, List.drop_length] using split
  have separated : Disjoint (CutMolecule.atomsUnion (mol.take i)) X.atoms := by
    apply union_disjoint
    intro Y member
    have cross := (List.pairwise_append.mp (split ▸ pairwise)).2.2
    exact cross Y member X (by simp)
  have absent : site ∉ CutMolecule.atomsUnion (mol.take i) := by
    have atSite : site ∈ X.atoms := by rw [atoms]; simp
    exact fun member => Finset.disjoint_left.mp separated member atSite
  have covered : CutMolecule.atomsUnion (mol.take i) ∪ {site} = Finset.univ := by
    rw [split, CutMolecule.atomsUnion_append] at cover
    simpa only [CutMolecule.atomsUnion, List.foldr_cons, List.foldr_nil,
      Finset.union_empty, atoms] using cover
  ext a
  constructor
  · intro member
    have belongs : a ∈ CutMolecule.atomsUnion (mol.take i) ∪ {site} := by
      rw [covered]
      exact Finset.mem_univ a
    exact (Finset.mem_union.mp belongs).resolve_left (Finset.mem_sdiff.mp member).2
  · intro member
    have same := Finset.mem_singleton.mp member
    rw [same]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ site, absent⟩

private theorem piece_same_portForm {M : RawIncidence} (S : Finset M.Atom)
    (p : M.Port) : M.piecePortForm S S p = M.portForm S p := by
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · rw [M.piecePortForm_of_inside intact intact, M.portForm_of_intact intact]
  · exact M.piecePortForm_of_broken intact

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The actual last unselected C-three has corrected goodness and supplies
the canonical child's shape and literal fixed-port reader. No fixed-port
matching or desired event qualification is assumed. -/
theorem actual_last_unselected_c_three_ports (output : Output constants input)
    (leaf : Leaf output.word) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (last : i + 1 = (outputMolecule output.word leaf).length)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X ∧
      let target := output.word.target leaf.1
      let wf := (output.word.trace leaf.1).target_wellFormed
      let fixed := generalCutOutputData target wf (Finset.univ.erase site) false
      fixed.incidence.PieceIsThree Finset.univ Finset.univ ∧
        ∀ p : fixed.incidence.Port,
          X.IsFixedPort (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false p).val ↔
            fixed.incidence.edgeForm (fixed.incidence.portEdge p) = .nonemptyEnd .fixed := by
  have good : InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X := by
    by_contra notGood
    have normal : InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X :=
      Or.inr (Or.inl ⟨three, notGood⟩)
    have flagged := (normalThreeSelect_iff output leaf i).mpr ⟨X, lookup, three, normal⟩
    rw [unselected] at flagged
    cases flagged
  refine ⟨good, ?_⟩
  let target := output.word.target leaf.1
  let wf := (output.word.trace leaf.1).target_wellFormed
  let fixed := generalCutOutputData target wf (Finset.univ.erase site) false
  have full : target.IsFull := targetFull output leaf
  have regular := target.incidence.isRegular_of_isFull full
  have cover : CutMolecule.atomsUnion (outputMolecule output.word leaf) = Finset.univ :=
    atomsUnion_run_initial leaf.2 Set.univ (output.legal leaf)
  have surviving := last_surviving_atoms (outputMolecule output.word leaf)
    (output.paidOnce leaf).1 cover lookup last atoms
  have chronological := equiv_chronologicalPiece
    (deadEarlier_run leaf.2 (initialState target) (output.legal leaf)
      (deadEarlier_initial target.incidence)) lookup
  change X.Equiv ((remainderOf target.incidence
    (Finset.univ \ CutMolecule.atomsUnion ((outputMolecule output.word leaf).take i))).piece
      X.atoms) at chronological
  rw [surviving, atoms] at chronological
  have originalShape : target.incidence.PieceIsThree {site} {site} :=
    (piece_remainderOf_isThree_iff target.incidence wf.linePathWellFormed
      wf.parentAcyclic regular {site} {site}).mp (chronological.isThree_iff.mp three)
  have shape := (fixedLeaf_shapes target wf regular site).2 originalShape
  refine ⟨shape, ?_⟩
  intro p
  let original := (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false p).val
  have owner : target.incidence.portAtom original = site := by
    have outside := of_decide_eq_false
      (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false p).property
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  have inside : target.incidence.portAtom original ∈ X.atoms := by rw [atoms, owner]; simp
  have form : X.portForm original = target.incidence.portForm {site} original := by
    rw [chronological.portForm_eq inside,
      piece_remainderOf_portForm target.incidence wf.linePathWellFormed
        wf.parentAcyclic regular {site} {site} (by rw [owner]; simp), piece_same_portForm]
  have raw : fixed.incidence.portForm Finset.univ p =
      fixed.incidence.edgeForm (fixed.incidence.portEdge p) :=
    fixed.incidence.portForm_of_intact (fixed.incidence.segmentIntact_univ _)
  have complements : ({site} : Finset target.incidence.Atom)ᶜ = Finset.univ.erase site :=
    Finset.compl_singleton site
  have bridge := p1218_actual_fixed_cPort_fixed_sdiff_iff target wf {site} ∅
  dsimp only at bridge
  rw [complements] at bridge
  have fixedForm : fixed.incidence.portForm Finset.univ p = .nonemptyEnd .fixed ↔
      target.incidence.portForm {site} original = .nonemptyEnd .fixed := by
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty]
      using bridge p (Finset.notMem_empty _) (by rw [owner]; exact kind)
  rw [raw] at fixedForm
  change (target.incidence.portAtom original ∈ X.atoms ∧ X.portForm original = _) ↔ _
  rw [form]
  exact (and_iff_right inside).trans fixedForm.symm

private theorem fixed_reader_port_phase (target : MoleculeData) (wf : target.WellFormed)
    (site : target.incidence.Atom) {dimension : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (p : (generalCutOutputData target wf (Finset.univ.erase site) false).incidence.Port) :
    (ActualNormalCFixedReadback.actualFixedReader target wf site state).1
        ((generalCutOutputData target wf (Finset.univ.erase site) false).incidence.portEdge p) =
      state.1 (target.incidence.portEdge
        (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false p).val) := by
  let restriction := generalCutOutputRealization target wf (Finset.univ.erase site) false
  have mapped := restriction.portEdge_map (restriction.portEquiv.symm p)
  have edgeRead := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at edgeRead
  change ((generalCutOutputEdgeEquiv target wf (Finset.univ.erase site) false
      ((generalCutOutputData target wf (Finset.univ.erase site) false).incidence.portEdge p)).val) =
    (generalCutData target wf (Finset.univ.erase site)).incidence.portEdge
      (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false p).val at edgeRead
  unfold ActualNormalCFixedReadback.actualFixedReader
  rw [generalCutOutputState_phase, edgeRead]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic
    (Finset.univ.erase site) dimension state.1
    (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed
      (Finset.univ.erase site) dimension presentations epsilon state regular) _

/-- The original fixed-end witness is the SAME canonical native slot zero,
and every port phase and signed clock reads the original head pointwise.
The actual copied tuple is not replaced or independently quantified. -/
theorem actual_last_unselected_c_three_canonical_reader (output : Output constants input)
    (leaf : Leaf output.word) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (last : i + 1 = (outputMolecule output.word leaf).length)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    let target := output.word.target leaf.1
    let wf := (output.word.trace leaf.1).target_wellFormed
    let fixed := generalCutOutputData target wf (Finset.univ.erase site) false
    ∃ shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ,
      ∃ port : fixed.incidence.Port,
        X.IsFixedPort (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false port).val ∧
        (∀ e1, X.IsFixedPort e1 →
          e1 = (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false port).val) ∧
        (∀ atom : fixed.incidence.Atom,
          let p := nativePresentations target wf site (targetFull output leaf) kind shape
            (ActualNativeFreeSpine.canonicalFamily wf) atom
          (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
            else p.topPortAtSlot 0) = port) ∧
        ∀ (dimension : ℕ)
          (state : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
          (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
          (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
          (∀ q : fixed.incidence.Port,
            (ActualNormalCFixedReadback.actualFixedReader target wf site state).1
                (fixed.incidence.portEdge q) =
              state.1 (target.incidence.portEdge
                (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false q).val)) ∧
          (∀ atom : fixed.incidence.Atom,
            (ActualNormalCFixedReadback.actualFixedReader target wf site state).2 atom = state.2 site) := by
  let target := output.word.target leaf.1
  let wf := (output.word.trace leaf.1).target_wellFormed
  let fixed := generalCutOutputData target wf (Finset.univ.erase site) false
  obtain ⟨_good, shape, portReader⟩ := actual_last_unselected_c_three_ports
    output leaf i X site lookup last atoms three kind unselected
  obtain ⟨port, _schedule, fixedForm, uniqueFixed, geometry⟩ :=
    ActualNormalCNativeFactory.exists_extreme_native_source target wf site
      (targetFull output leaf) kind shape (ActualNativeFreeSpine.canonicalFamily wf)
  refine ⟨shape, port, (portReader port).mpr fixedForm, ?_, ?_, ?_⟩
  · intro e1 fixedEnd
    have owner : target.incidence.portAtom e1 = site := by
      change (target.incidence.portAtom e1 ∈ X.atoms ∧ X.portForm e1 = _) at fixedEnd
      rw [atoms] at fixedEnd
      exact Finset.mem_singleton.mp fixedEnd.1
    have allocation : decide (target.incidence.portAtom e1 ∈ Finset.univ.erase site) = false := by
      rw [owner]
      simp
    let q := (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false).symm
      ⟨e1, allocation⟩
    have decoded : (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false q).val = e1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have qFixed : fixed.incidence.edgeForm (fixed.incidence.portEdge q) = .nonemptyEnd .fixed := by
      apply (portReader q).mp
      rw [decoded]
      exact fixedEnd
    have same := (uniqueFixed q).mp qFixed
    rw [same] at decoded
    exact decoded.symm
  · intro atom
    dsimp only
    rcases geometry with top | bottom
    · rw [ite_eq_right (by rw [top.1]; decide)]
      exact top.2.2.1 atom
    · rw [ite_eq_left bottom.1]
      exact bottom.2.2.1 atom
  · intro dimension state presentations regular
    exact ⟨fun q => fixed_reader_port_phase target wf site state presentations epsilon regular q,
      fun atom => ActualNormalCFixedReadback.actualFixedReader_time target wf site state atom⟩

end

end Boltzmann.Estimates.Section92ActualWordCanonicalGoodThree
