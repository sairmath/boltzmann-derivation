module

public import Boltzmann.Estimates.Section92ActualFortyFourRegularityFreeTransfersB
public import Boltzmann.Estimates.Prop1217ActualPairRestrictionBridgeRegularityFree
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLeafShapes
public import Boltzmann.Molecule.ActualNestedConsumedMask

/-!
# The regularity-free `{44}` certificate of a B-fold piece, from Definition 9.4(3d)

Locked arXiv:2408.07818v3: Definition 8.3(2) and Remark 8.6(1) (printed
pp. 68--69), Definition 8.11 (p. 71), Definition 9.4(3d) (p. 83), Proposition
10.4(2) (p. 96), the fold (9.74)--(9.80) (pp. 88--89).

At the isolated node of a `{44}` block (and at the terminal of a first `{44}`)
the fold integrates the actual FIXED output `P` of the prefix free remainder
`R` cut by the complement `{s, t}ᶜ` of the block. Definition 9.4(3d) reads the
run component `X = {n1, n2}` of the block on target ports, through
`X.portForm` and `X.remainder`. This module transports the published
`IsGoodFortyFour X` to the regularity-free certificate `FortyFourShapeRFB P`
of `Section92ActualFortyFourRegularityFreeTransfersB`:

* degrees: the chronological degrees `4` of the block (`BlockB.Valid`) and the
  degree `3` after cutting the partner (Proposition 10.4(2) in the target and
  the bond of `X`) pass to `R` (`FreeRemainder.degree_pair`,
  `FreeRemainder.degree_single`) and to `P` (`fixedOutput_degree_univ`,
  `fixedOutput_degree_single`); in `P` they give a bond, its uniqueness
  (`bond_unique_of_fortyFour_cut`), the whole `{44}` shape and a single
  component;
* the two selected ports of `X` are read in `R` (`prefix_port_of_target`) and
  in `P` (the literal output port decoder); they are free ends of `P`: a bond
  port of `P` sees the partner, visibility passes from `P` to `R`
  (`p1218_actual_fixed_live_seesAtom`) and from `R` to the target
  (`SeesFaithfulB`, a new prefix invariant), and a selected free port of `X`
  does not see the partner;
* the raw afterfix reading `IsThirtyThreeAAfterFixing` of `P` is the
  Definition 9.4 reading `IsTwoAfterFixing` of `X`: a port of `P` is fixed
  after the partner is cut exactly when the partner lies on the segment of its
  target port and the port is at a C-atom or on the bottom, i.e. exactly when
  the target port is fixed in `X.remainder`; segments pass from `P` through the
  cut incidence (`p1218_actual_output_state_segmentIntact`, `cut_segmentAtoms`
  for the unaffected cut) to `R` and through `FreeRemainder.intact_iff` to the
  target. Kinds, sides, owners and seriality are read literally.

No regularity after fixing is used or produced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualFortyFourCertificateB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualPrefixBlockReaderB Section92ActualGoodThreeTransfersB
open Section92ActualPrefixPortIdentificationB
open Section92ActualFortyFourRegularityFreeTransfersB
open scoped ENNReal

noncomputable section

/-! ## Generic facts on one molecule -/

section Generic

variable {M : RawIncidence}

/-- A broken port forces a fixed port at its atom: itself at a C-atom or on
the bottom of an O-atom, its serial bottom partner on the top of an O-atom. -/
theorem exists_fixed_of_broken (hpath : M.LinePathWellFormed) {S : Finset M.Atom} {p : M.Port}
    (broken : ¬ M.SegmentIntact S (M.portEdge p)) :
    ∃ q : M.Port, M.portAtom q = M.portAtom p ∧ M.portForm S q = .nonemptyEnd .fixed := by
  cases kind : M.atomKind (M.portAtom p) with
  | C => exact ⟨p, rfl, M.portForm_of_broken_cAtom broken kind⟩
  | O =>
      cases side : M.portSide p with
      | bottom => exact ⟨p, rfl, M.portForm_of_broken_oAtom_bottom broken kind side⟩
      | top =>
          let q := M.serialPartner hpath p
          have serial : M.SerialPortsAt p q := M.serialPortsAt_serialPartner hpath p
          have sameSegment : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
            M.sameMaximalOvSegment_of_serialPortsAt kind serial
          have brokenQ : ¬ M.SegmentIntact S (M.portEdge q) := by
            rwa [← M.segmentIntact_congr S sameSegment]
          have qSide : M.portSide q = .bottom := by
            cases h : M.portSide q with
            | bottom => rfl
            | top => exact False.elim (serial.2.1 (side.trans h.symm))
          have qKind : M.atomKind (M.portAtom q) = .O := by rw [← serial.1]; exact kind
          exact ⟨q, serial.1.symm, M.portForm_of_broken_oAtom_bottom brokenQ qKind qSide⟩

/-- At an atom of degree four in a state, every segment through it is intact. -/
theorem segmentIntact_of_degreeIn_four (hpath : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a : M.Atom} (four : M.degreeIn S a = 4) {p : M.Port}
    (atA : M.portAtom p = a) : M.SegmentIntact S (M.portEdge p) := by
  by_contra broken
  obtain ⟨q, qAtom, fixed⟩ := exists_fixed_of_broken hpath broken
  have member : q ∈ M.fixedPortsIn S a :=
    (M.mem_fixedPortsIn S a q).mpr ⟨qAtom.trans atA, fixed⟩
  have balance := M.degreeIn_add_card_fixedPortsIn top bottom S a
  have positive : 0 < (M.fixedPortsIn S a).card := Finset.card_pos.mpr ⟨q, member⟩
  omega

/-- On a full molecule a port is fixed in a state exactly when its segment is
broken and it sits at a C-atom or on the bottom. -/
theorem portForm_fixed_iff_of_full (full : M.IsFull) (S : Finset M.Atom) (p : M.Port) :
    M.portForm S p = .nonemptyEnd .fixed ↔
      ¬ M.SegmentIntact S (M.portEdge p) ∧
        (M.atomKind (M.portAtom p) = .C ∨ M.portSide p = .bottom) := by
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · rw [M.portForm_of_intact intact]
    exact ⟨fun fixed => False.elim ((M.isFull_iff_no_fixedEnd.mp full) _ fixed),
      fun h => False.elim (h.1 intact)⟩
  · refine ⟨fun fixed => ⟨intact, ?_⟩, fun h => ?_⟩
    · cases kind : M.atomKind (M.portAtom p) with
      | C => exact Or.inl rfl
      | O =>
          cases side : M.portSide p with
          | bottom => exact Or.inr rfl
          | top =>
              rw [M.portForm_of_broken_oAtom_top intact kind side] at fixed
              cases fixed
    · rcases h.2 with kind | side
      · exact M.portForm_of_broken_cAtom intact kind
      · cases kind : M.atomKind (M.portAtom p) with
        | C => exact M.portForm_of_broken_cAtom intact kind
        | O => exact M.portForm_of_broken_oAtom_bottom intact kind side

/-- Intactness in the complement of one atom. -/
theorem segmentIntact_compl_singleton_iff (o : M.Atom) (e : M.Edge) :
    M.SegmentIntact (Finset.univ \ {o}) e ↔ o ∉ M.segmentAtoms e := by
  constructor
  · intro intact member
    have := intact member
    simp at this
  · intro absent a member
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    rintro rfl
    exact absent member

/-- A bond port sees the other endpoint of its bond. -/
theorem exists_seesAtom_of_bond (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {p : M.Port} (bond : M.edgeForm (M.portEdge p) = .bond) :
    ∃ b : M.Atom, b ≠ M.portAtom p ∧ M.SeesAtom p b := by
  let certified : M.BondEdge := ⟨M.portEdge p, bond⟩
  have endpoints := hpath.bondOrientation.parentVia_endpoints certified
  have different := hacyclic.parent_ne ⟨M.portEdge p, endpoints⟩
  obtain ⟨pp, ppAtom, ppSide, ppEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp endpoints.2.1
  obtain ⟨cq, cqAtom, cqSide, cqEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp endpoints.2.2
  cases side : M.portSide p with
  | bottom =>
      have same : p = pp := M.eq_of_portEdge_eq_of_portSide_eq hpath ppEdge.symm
        (side.trans ppSide.symm)
      refine ⟨M.portAtom cq, ?_, M.seesAtom_of_bond_ports (cqEdge.trans ppEdge.symm ▸ by
        rw [same]) (by rw [cqSide, side]; exact fun h => Side.noConfusion h)⟩
      rw [same, ppAtom, cqAtom]
      exact fun h => different h.symm
  | top =>
      have same : p = cq := M.eq_of_portEdge_eq_of_portSide_eq hpath cqEdge.symm
        (side.trans cqSide.symm)
      refine ⟨M.portAtom pp, ?_, M.seesAtom_of_bond_ports (by rw [same, ppEdge, cqEdge])
        (by rw [ppSide, side]; exact fun h => Side.noConfusion h)⟩
      rw [same, ppAtom, cqAtom]
      exact different

/-- The two atoms of a two-atom molecule are joined in one direction or the
other by any bond. -/
theorem pair_parentVia (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond) :
    data.incidence.ParentVia bond F G ∨ data.incidence.ParentVia bond G F := by
  let certified : data.incidence.BondEdge := ⟨bond, bondForm⟩
  have endpoints := wf.bondOrientation.parentVia_endpoints certified
  have different := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
  · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
    · exact False.elim (different (parent.trans child.symm))
    · exact Or.inl (by simpa only [parent, child] using endpoints)
  · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
    · exact Or.inr (by simpa only [parent, child] using endpoints)
    · exact False.elim (different (parent.trans child.symm))

/-- A bond oriented between two atoms is a whole piece bond. -/
theorem whole_bond_of_parentVia (bond : M.Edge) (parent child : M.Atom)
    (incidence : M.ParentVia bond parent child) :
    M.PieceBondBetween Finset.univ Finset.univ parent child := by
  obtain ⟨p, parentOwner, parentSide, parentEdge⟩ :=
    (M.edgeAtAtomOnSide_iff parent .bottom bond).mp incidence.2.1
  obtain ⟨q, childOwner, childSide, childEdge⟩ :=
    (M.edgeAtAtomOnSide_iff child .top bond).mp incidence.2.2
  refine ⟨p, q, parentOwner, childOwner, ?_, ?_, ?_, ?_⟩
  · exact (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)).trans
      ((congrArg M.edgeForm parentEdge).trans incidence.1)
  · exact (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)).trans
      ((congrArg M.edgeForm childEdge).trans incidence.1)
  · refine Or.inl ⟨parentSide, bond, incidence.2.2, ?_⟩
    rw [parentEdge]
  · refine Or.inr ⟨childSide, bond, incidence.2.1, ?_⟩
    rw [childEdge]

/-- The whole pair piece reads the original edge forms. -/
theorem whole_pair_portForm (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (F G : M.Atom) (wholePair : ({F, G} : Finset M.Atom) = Finset.univ)
    (p : M.Port) :
    (M.pairPiece F G).portForm p = M.edgeForm (M.portEdge p) := by
  unfold RawIncidence.pairPiece
  rw [wholePair]
  exact (RawIncidence.CutComponent.piece_remainderOf_portForm M path acyclic regular
    Finset.univ Finset.univ (Finset.mem_univ _)).trans
      (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _))

/-- On a full molecule, a component remainder fixes a port exactly when the
port's segment is broken in the remainder and the port sits at a C-atom or on
the bottom. -/
theorem remainder_portForm_fixed_iff_of_full (full : M.IsFull) (X : M.CutComponent)
    (A : Finset M.Atom) (p : M.Port) :
    (X.remainder A).portForm p = .nonemptyEnd .fixed ↔
      (X.dead (M.portEdge p) ∨ ∃ a ∈ A, a ∈ M.segmentAtoms (M.portEdge p)) ∧
        (M.atomKind (M.portAtom p) = .C ∨ M.portSide p = .bottom) := by
  have broken : ∀ q : M.Port, RawIncidence.CutComponent.brokenForm M q = .nonemptyEnd .fixed ↔
      (M.atomKind (M.portAtom q) = .C ∨ M.portSide q = .bottom) := by
    intro q
    unfold RawIncidence.CutComponent.brokenForm
    by_cases kind : M.atomKind (M.portAtom q) = .C
    · rw [ite_eq_left kind]
      exact ⟨fun _ => Or.inl kind, fun _ => rfl⟩
    · rw [ite_eq_right kind]
      by_cases side : M.portSide q = .bottom
      · rw [ite_eq_left side]
        exact ⟨fun _ => Or.inr side, fun _ => rfl⟩
      · rw [ite_eq_right side]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h
        · rcases h with k | s
          · exact absurd k kind
          · exact absurd s side
  by_cases dead : (X.remainder A).dead (M.portEdge p)
  · rw [(X.remainder A).portForm_of_dead dead, broken]
    exact ⟨fun h => ⟨dead, h⟩, fun h => h.2⟩
  · have notFixed : (X.remainder A).portForm p ≠ .nonemptyEnd .fixed := by
      by_cases continues : (X.remainder A).Continues p
      · rw [(X.remainder A).portForm_of_continues dead continues]
        exact fun h => EdgeForm.noConfusion h
      · rw [(X.remainder A).portForm_of_outer dead continues]
        unfold RawIncidence.CutComponent.outerForm
        intro h
        cases form : M.edgeForm (M.portEdge p) with
        | bond =>
            rw [form] at h
            have h' : EdgeForm.nonemptyEnd EndStatus.free = .nonemptyEnd .fixed := h
            cases h'
        | nonemptyEnd status =>
            rw [form] at h
            have fixedForm : M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed := by
              rw [form]
              exact h
            exact (M.isFull_iff_no_fixedEnd.mp full) _ fixedForm
        | emptyEnd =>
            rw [form] at h
            have h' : EdgeForm.emptyEnd = .nonemptyEnd .fixed := h
            cases h'
    exact ⟨fun h => False.elim (notFixed h), fun h => False.elim (dead h.1)⟩

end Generic

/-! ## Visibility in the prefix remainders -/

section Visibility

/-- **The visibility of a free remainder is target visibility.** -/
def SeesFaithfulB {T : MoleculeData} (R : FreeRemainder T) : Prop :=
  ∀ (P : R.data.incidence.Port) (b : R.data.incidence.Atom),
    R.data.incidence.SeesAtom P b → T.incidence.SeesAtom (R.port P) (R.atom b)

theorem seesFaithfulB_root (T : MoleculeData) (twf : T.WellFormed) (full : T.IsFull) :
    SeesFaithfulB (FreeRemainder.root T twf full) :=
  fun _ _ sees => sees

/-- An actual free output keeps the visibility of the target. -/
theorem SeesFaithfulB.peel {T : MoleculeData} {R : FreeRemainder T}
    (faithful : SeesFaithfulB R) (A : Finset R.data.incidence.Atom) :
    SeesFaithfulB (R.peel A) := by
  intro P b sees
  have original := (RawIncidence.p1218_actual_free_output_seesAtom_iff R.data R.wf A P b).mp sees
  exact faithful _ _ original

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Every prefix remainder reads visibility faithfully.** -/
theorem prefix_remainder_seesB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ n, n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 →
      SeesFaithfulB (actualBuildPrefixFreeRemainderB output leaf select noTwo n)
  | 0, _ => seesFaithfulB_root _ (output.word.trace leaf.1).target_wellFormed
      (targetFullCore output leaf)
  | n + 1, bound => by
      have more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length := by
        omega
      obtain ⟨node, remainderEq, -⟩ := actual_build_prefix_headB output leaf select noTwo n more
      have faithful := prefix_remainder_seesB output leaf select noTwo n (Or.inl (by omega))
      rw [remainderEq]
      exact faithful.peel _

end Visibility


/-! ## The chronological degree after cutting the partner -/

section Degrees

variable {M : RawIncidence}

/-- **Exactly one newly fixed port** (Proposition 10.4(2) and one bond): an
atom of degree four in a state, with a port that sees an atom `b` of the
state, has degree three once `b` is cut away. -/
theorem degreeIn_erase_eq_three (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {S : Finset M.Atom} {a b : M.Atom} (hab : a ≠ b) (aS : a ∈ S)
    (four : M.degreeIn S a = 4) {pa : M.Port} (paAt : M.portAtom pa = a)
    (sees : M.SeesAtom pa b) :
    M.degreeIn (S.erase b) a = 3 := by
  have aErase : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, aS⟩
  have bounds := M.degreeIn_erase_bounds hpath hacyclic hreg noTwo (S := S) hab aErase
  have bOn : b ∈ M.segmentAtoms (M.portEdge pa) := M.mem_segmentAtoms_of_seesAtom sees
  have broken : ¬ M.SegmentIntact (S.erase b) (M.portEdge pa) := by
    intro intact
    exact (Finset.mem_erase.mp (intact bOn)).1 rfl
  obtain ⟨q, qAt, qFixed⟩ := exists_fixed_of_broken hpath broken
  have qIntact : M.SegmentIntact S (M.portEdge q) :=
    segmentIntact_of_degreeIn_four hpath top bottom four (qAt.trans paAt)
  have qNotFixed : M.portForm S q ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_of_intact qIntact]
    exact (M.isFull_iff_no_fixedEnd.mp full) _
  have newly : q ∈ M.newlyFixedPortsAt S (S.erase b) a :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨qAt.trans paAt, qNotFixed, qFixed⟩
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg (Finset.erase_subset b S) aErase
  have positive : 0 < (M.newlyFixedPortsAt S (S.erase b) a).card :=
    Finset.card_pos.mpr ⟨q, newly⟩
  omega

end Degrees

/-! ## The afterfix reading, transported along a port map -/

section Afterfix

/-- **The raw afterfix reading of a two-atom full molecule from the
Definition 9.4 reading of a component.** Let `P` be a full two-atom molecule
`{ak, ao}` and `φ` a map of its ports to the target ports that keeps owners
(on `ak`), kinds, sides and seriality, and reads intactness after cutting `ao`
as the absence of `o` from the target segment. If the component `X = {k, o}`
of a full target has degree four at `k` in the chronological state, no broken
segment at `k`, degree three at `k` once `o` is cut, and is a `{2}` at `k`
after fixing `f` (`IsTwoAfterFixing`), then `P` is a `{2}` at `ak` after
cutting `ao` and fixing the port `fP` read as `f`. -/
theorem isThirtyThreeAAfterFixing_of_isTwoAfterFixing
    {T : RawIncidence} (Tfull : T.IsFull) (Tpath : T.LinePathWellFormed)
    (Ttop : T.AtomsHaveTwoTopPorts) (Tbottom : T.AtomsHaveTwoBottomPorts)
    (X : T.CutComponent) (k o : T.Atom) (atomsErase : X.atoms.erase k = {o})
    (rest : Finset T.Atom) (fourK : T.degreeIn (Finset.univ \ rest) k = 4)
    (notDead : ∀ p : T.Port, T.portAtom p = k → ¬ X.dead (T.portEdge p))
    (deg3 : T.degreeIn ((Finset.univ \ rest).erase o) k = 3)
    (f : T.Port) (two : X.IsTwoAfterFixing k f)
    {P : RawIncidence} (Ppath : P.LinePathWellFormed) (Preg : P.IsRegular) (Pfull : P.IsFull)
    (ak ao : P.Atom) (eraseP : (Finset.univ : Finset P.Atom).erase ao = {ak})
    (PdegK : P.degreeIn {ak} ak = 3)
    (φ : P.Port → T.Port)
    (owner : ∀ r, P.portAtom r = ak → T.portAtom (φ r) = k)
    (kind : P.atomKind ak = T.atomKind k)
    (side : ∀ r, P.portSide r = T.portSide (φ r))
    (serial : ∀ r r', P.SerialPortsAt r r' → T.SerialPortsAt (φ r) (φ r'))
    (intact : ∀ r, P.portAtom r = ak →
      (P.SegmentIntact (Finset.univ.erase ao) (P.portEdge r) ↔
        o ∉ T.segmentAtoms (T.portEdge (φ r))))
    (fP : P.Port) (fPat : P.portAtom fP = ak) (fPφ : φ fP = f) :
    P.IsThirtyThreeAAfterFixing Finset.univ ao ak fP := by
  -- the remainder fixes exactly the ports whose segment carries `o`, at a C-atom or bottom
  have remFixed : ∀ p : T.Port, T.portAtom p = k →
      ((X.remainder (X.atoms.erase k)).portForm p = .nonemptyEnd .fixed ↔
        o ∈ T.segmentAtoms (T.portEdge p) ∧
          (T.atomKind (T.portAtom p) = .C ∨ T.portSide p = .bottom)) := by
    intro p atK
    rw [remainder_portForm_fixed_iff_of_full Tfull X _ p, atomsErase]
    constructor
    · rintro ⟨dead | ⟨a, aMem, aOn⟩, sideKind⟩
      · exact False.elim (notDead p atK dead)
      · rw [Finset.mem_singleton.mp aMem] at aOn
        exact ⟨aOn, sideKind⟩
    · rintro ⟨oOn, sideKind⟩
      exact ⟨Or.inr ⟨o, Finset.mem_singleton_self o, oOn⟩, sideKind⟩
  -- the same ports are fixed in the chronological state once `o` is cut
  have chronoFixed : ∀ p : T.Port, T.portAtom p = k →
      (T.portForm ((Finset.univ \ rest).erase o) p = .nonemptyEnd .fixed ↔
        o ∈ T.segmentAtoms (T.portEdge p) ∧
          (T.atomKind (T.portAtom p) = .C ∨ T.portSide p = .bottom)) := by
    intro p atK
    rw [portForm_fixed_iff_of_full Tfull _ p]
    have chronoIntact : T.SegmentIntact (Finset.univ \ rest) (T.portEdge p) :=
      segmentIntact_of_degreeIn_four Tpath Ttop Tbottom fourK atK
    constructor
    · rintro ⟨broken, sideKind⟩
      refine ⟨?_, sideKind⟩
      by_contra absent
      apply broken
      intro a aOn
      refine Finset.mem_erase.mpr ⟨?_, chronoIntact aOn⟩
      rintro rfl
      exact absent aOn
    · rintro ⟨oOn, sideKind⟩
      refine ⟨fun intactErase => ?_, sideKind⟩
      exact (Finset.mem_erase.mp (intactErase oOn)).1 rfl
  -- the port map reads the fixed ports of `P` after cutting `ao` as remainder-fixed ports
  have Pfixed : ∀ r : P.Port, P.portAtom r = ak →
      (P.portForm (Finset.univ.erase ao) r = .nonemptyEnd .fixed ↔
        (X.remainder (X.atoms.erase k)).portForm (φ r) = .nonemptyEnd .fixed) := by
    intro r atK
    rw [portForm_fixed_iff_of_full Pfull _ r, remFixed (φ r) (owner r atK), intact r atK,
      atK, kind, side r, owner r atK, not_not]
  have fixedPieceEq : P.fixedPiecePortsAt (Finset.univ.erase ao) {ak} ak =
      P.fixedPortsIn (Finset.univ.erase ao) ak :=
    P.fixedPiecePortsAt_eq Ppath Preg (Finset.mem_singleton_self ak)
  -- every port of `insert fP (fixed ports)` is read as a port of `X` fixed after fixing `f`
  have readFAF : ∀ r ∈ insert fP (P.fixedPiecePortsAt (Finset.univ.erase ao) {ak} ak),
      φ r ∈ T.portsAtAtom k ∧ X.FixedAfterFixing k f (φ r) := by
    intro r member
    rw [fixedPieceEq] at member
    rcases Finset.mem_insert.mp member with same | fixed
    · subst same
      refine ⟨(T.mem_portsAtAtom _ _).mpr (owner _ fPat), Or.inl fPφ⟩
    · obtain ⟨atK, fixedForm⟩ := (P.mem_fixedPortsIn _ _ _).mp fixed
      exact ⟨(T.mem_portsAtAtom _ _).mpr (owner r atK), Or.inr ((Pfixed r atK).mp fixedForm)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [P.pieceDegree_eq_degreeIn Ppath Preg (Finset.mem_singleton_self ak), eraseP]
    exact PdegK
  · intro fixedPiece
    have member : fP ∈ P.fixedPiecePortsAt (Finset.univ.erase ao) {ak} ak :=
      (P.mem_fixedPiecePortsAt _ _ _ _).mpr ⟨fPat, fixedPiece⟩
    rw [fixedPieceEq] at member
    have fFixed : (X.remainder (X.atoms.erase k)).portForm f = .nonemptyEnd .fixed := by
      rw [← fPφ]
      exact (Pfixed fP fPat).mp ((P.mem_fixedPortsIn _ _ _).mp member).2
    -- then the ports fixed after fixing `f` are the chronologically fixed ports: count three
    have filterEq : (T.portsAtAtom k).filter (fun p => ¬ X.FixedAfterFixing k f p) =
        T.nonFixedPortsIn ((Finset.univ \ rest).erase o) k := by
      ext p
      simp only [Finset.mem_filter, T.mem_portsAtAtom, T.mem_nonFixedPortsIn]
      refine and_congr_right fun atK => ?_
      have equivalent : X.FixedAfterFixing k f p ↔
          T.portForm ((Finset.univ \ rest).erase o) p = .nonemptyEnd .fixed := by
        rw [chronoFixed p atK, ← remFixed p atK]
        constructor
        · rintro (rfl | fixed)
          · exact fFixed
          · exact fixed
        · exact Or.inr
      rw [equivalent]
    have count := two.1
    rw [filterEq] at count
    have three : (T.nonFixedPortsIn ((Finset.univ \ rest).erase o) k).card = 3 := deg3
    omega
  · intro kindC
    have kindK : T.atomKind k = .C := kind.symm.trans kindC
    rcases two.2.1 kindK with allTop | allBottom
    · left
      intro r member
      obtain ⟨atK, faf⟩ := readFAF r member
      rw [side r]
      exact allTop (φ r) atK faf
    · right
      intro r member
      obtain ⟨atK, faf⟩ := readFAF r member
      rw [side r]
      exact allBottom (φ r) atK faf
  · intro kindO r rMember r' r'Member different serialR
    have kindK : T.atomKind k = .O := kind.symm.trans kindO
    obtain ⟨atK, faf⟩ := readFAF r rMember
    obtain ⟨atK', faf'⟩ := readFAF r' r'Member
    have serialT := serial r r' serialR
    have differentT : φ r ≠ φ r' := by
      intro same
      exact serialT.2.1 (by rw [same])
    exact two.2.2 kindK (φ r) atK faf (φ r') atK' faf' differentT serialT

end Afterfix


/-! ## The certificate of the fixed output of a `{44}` block of a free remainder -/

section Core

/-- **The regularity-free `{44}` certificate of the fixed output of a block.**
For a free remainder `R` of a full target with no two atoms joined by two
ov-segments, which reads seriality and visibility faithfully and has every
target port of its atoms, let `X = {n1, n2}` be a `{44}` run component whose
broken segments are those meeting `rest`, read in the chronological state
`univ \ rest` where its atoms have degree four, and whose atoms with `rest`
are the atoms of `R`. Then the fixed output of the cut of `R` by the
complement of the block carries the regularity-free `{44}` certificate, with
the two selected free ports of `X` read literally as its two free ports. -/
theorem fortyFour_certificate_of_remainderB
    {T : MoleculeData} (Twf : T.WellFormed) (Tfull : T.incidence.IsFull)
    (TnoTwo : T.incidence.NoTwoOvSegments)
    (R : FreeRemainder T) (serialFaithful : SerialFaithfulB R) (seesFaithful : SeesFaithfulB R)
    (complete : PortsComplete R)
    (X : T.incidence.CutComponent) (fortyFour : X.IsFortyFour)
    (n1 n2 : T.incidence.Atom) (different : n1 ≠ n2) (atomsX : X.atoms = {n1, n2})
    (e1 e7 : T.incidence.Port) (free1 : X.IsFreePort e1) (own1 : T.incidence.portAtom e1 = n1)
    (free7 : X.IsFreePort e7) (own7 : T.incidence.portAtom e7 = n2)
    (becomes : X.BecomesThirtyThreeA n1 n2 e1 e7)
    (rest : Finset T.incidence.Atom)
    (deadIff : ∀ e, X.dead e ↔ ∃ a ∈ rest, a ∈ T.incidence.segmentAtoms e)
    (disjoint : Disjoint X.atoms rest)
    (image : ∀ y, y ∈ X.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (four : ∀ a ∈ X.atoms, T.incidence.degreeIn (Finset.univ \ rest) a = 4)
    (selection : Finset R.data.incidence.Atom)
    (selEq : selection = Finset.univ.filter (fun a => R.atom a ∉ X.atoms))
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      R.wf.linePathWellFormed selection)) :
    ∃ shape : FortyFourShapeRFB (generalCutOutputData R.data R.wf selection false),
      R.port (generalCutOutputPortEquiv R.data R.wf selection false shape.first).val = e1 ∧
      R.port (generalCutOutputPortEquiv R.data R.wf selection false shape.last).val = e7 := by
  classical
  have Tpath := Twf.linePathWellFormed
  have Tacyclic := Twf.parentAcyclic
  have Ttop := Twf.atomsHaveTwoTopPorts
  have Tbottom := Twf.atomsHaveTwoBottomPorts
  have Treg : T.incidence.IsRegular := T.incidence.isRegular_of_isFull Tfull
  have n1X : n1 ∈ X.atoms := by rw [atomsX]; exact Finset.mem_insert_self _ _
  have n2X : n2 ∈ X.atoms := by
    rw [atomsX]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- the remainder atoms of the block
  obtain ⟨s, hs⟩ := (image n1).mp (Finset.mem_union_left _ n1X)
  obtain ⟨t, ht⟩ := (image n2).mp (Finset.mem_union_left _ n2X)
  have hst : s ≠ t := by
    rintro rfl
    exact different (hs.symm.trans ht)
  have selEq' : selection = ({s, t} : Finset R.data.incidence.Atom)ᶜ := by
    rw [selEq]
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, atomsX, ← hs, ← ht,
      R.atom.injective.eq_iff]
  subst selEq'
  -- no broken segment at the block's atoms
  have notDead : ∀ p : T.incidence.Port, T.incidence.portAtom p ∈ X.atoms →
      ¬ X.dead (T.incidence.portEdge p) := by
    intro p atX dead
    obtain ⟨a, aRest, aOn⟩ := (deadIff _).mp dead
    have intact := segmentIntact_of_degreeIn_four Tpath Ttop Tbottom (four _ atX)
      (p := p) rfl
    exact (Finset.mem_sdiff.mp (intact aOn)).2 aRest
  -- the bond of `X` and the degree three after cutting the partner
  obtain ⟨m, k, mk, atomsmk, ⟨bp, bq, bpAt, bqAt, -, -, bpSees, bqSees⟩, -, -⟩ := fortyFour
  have seesPartner : ∀ a b : T.incidence.Atom, a ∈ X.atoms → b ∈ X.atoms → a ≠ b →
      ∃ pa : T.incidence.Port, T.incidence.portAtom pa = a ∧ T.incidence.SeesAtom pa b := by
    intro a b aX bX ab
    rw [atomsmk, Finset.mem_insert, Finset.mem_singleton] at aX bX
    rcases aX with rfl | rfl
    · rcases bX with rfl | rfl
      · exact absurd rfl ab
      · exact ⟨bp, bpAt, bpSees⟩
    · rcases bX with rfl | rfl
      · exact ⟨bq, bqAt, bqSees⟩
      · exact absurd rfl ab
  have deg3 : ∀ a b : T.incidence.Atom, a ∈ X.atoms → b ∈ X.atoms → a ≠ b →
      T.incidence.degreeIn ((Finset.univ \ rest).erase b) a = 3 := by
    intro a b aX bX ab
    obtain ⟨pa, paAt, sees⟩ := seesPartner a b aX bX ab
    have aS : a ∈ Finset.univ \ rest :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp disjoint aX⟩
    exact degreeIn_erase_eq_three Tpath Tacyclic Treg TnoTwo Ttop Tbottom Tfull ab aS
      (four a aX) paAt sees
  -- the remainder degrees
  have disjoint' : Disjoint ({R.atom s, R.atom t} : Finset T.incidence.Atom) rest := by
    rw [hs, ht, ← atomsX]; exact disjoint
  have image' : ∀ z, z ∈ ({R.atom s, R.atom t} : Finset T.incidence.Atom) ∪ rest ↔
      z ∈ Set.range R.atom := by
    rw [hs, ht, ← atomsX]; exact image
  have disjoint'' : Disjoint ({R.atom t, R.atom s} : Finset T.incidence.Atom) rest := by
    rw [Finset.pair_comm]; exact disjoint'
  have image'' : ∀ z, z ∈ ({R.atom t, R.atom s} : Finset T.incidence.Atom) ∪ rest ↔
      z ∈ Set.range R.atom := by
    rw [Finset.pair_comm]; exact image'
  have pairMap := FreeRemainder.map_compl_pair R disjoint' image'
  have singleS := FreeRemainder.map_compl_single R hst disjoint' image'
  have singleT := FreeRemainder.map_compl_single R hst.symm disjoint'' image''
  have Rpath := R.wf.linePathWellFormed
  have Racyclic := R.wf.parentAcyclic
  have Rreg : R.data.incidence.IsRegular := R.data.incidence.isRegular_of_isFull R.full
  -- the fixed output and its two atoms
  let P := generalCutOutputData R.data R.wf ({s, t} : Finset R.data.incidence.Atom)ᶜ false
  let Pwf : P.WellFormed :=
    generalCutOutputData_wellFormed R.data R.wf ({s, t} : Finset R.data.incidence.Atom)ᶜ false
  let atomsP := generalCutOutputAtomEquiv R.data R.wf
    ({s, t} : Finset R.data.incidence.Atom)ᶜ false
  let portsP := generalCutOutputPortEquiv R.data R.wf
    ({s, t} : Finset R.data.incidence.Atom)ᶜ false
  let decode := fun a : P.incidence.Atom => (atomsP a).val
  have decodeInjective : Function.Injective decode :=
    fun _ _ h => atomsP.injective (Subtype.ext h)
  obtain ⟨aF, aFdec⟩ := fixedOutput_exists_decode R.data R.wf
    (Finset.mem_insert_self s ({t} : Finset R.data.incidence.Atom))
  obtain ⟨aG, aGdec⟩ := fixedOutput_exists_decode R.data R.wf
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self t) :
      t ∈ ({s, t} : Finset R.data.incidence.Atom))
  change decode aF = s at aFdec
  change decode aG = t at aGdec
  have aFG : aF ≠ aG := by
    intro same
    apply hst
    rw [← aFdec, ← aGdec, same]
  have Pexh : ∀ a : P.incidence.Atom, a = aF ∨ a = aG := by
    intro a
    have member := fixedOutput_decode_mem R.data R.wf a
    rw [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with h | h
    · exact Or.inl (decodeInjective (h.trans aFdec.symm))
    · exact Or.inr (decodeInjective (h.trans aGdec.symm))
  have wholePair : ({aF, aG} : Finset P.incidence.Atom) = Finset.univ := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact Pexh a
  have eraseG : (Finset.univ : Finset P.incidence.Atom).erase aG = {aF} := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    constructor
    · intro h
      rcases Pexh a with rfl | rfl
      · rfl
      · exact absurd rfl h
    · rintro rfl
      exact aFG
  have eraseF : (Finset.univ : Finset P.incidence.Atom).erase aF = {aG} := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    constructor
    · intro h
      rcases Pexh a with rfl | rfl
      · exact absurd rfl h
      · rfl
    · rintro rfl
      exact aFG.symm
  -- degrees in the fixed output
  have Pdeg4 : ∀ a : P.incidence.Atom, P.incidence.degreeIn Finset.univ a = 4 := by
    intro a
    rw [fixedOutput_degree_univ R.data R.wf Rreg a, FreeRemainder.degree_pair R pairMap]
    have member := fixedOutput_decode_mem R.data R.wf a
    rw [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with h | h
    · rw [h, hs]; exact four n1 n1X
    · rw [h, ht]; exact four n2 n2X
  have Pdeg1 : ∀ (a : P.incidence.Atom) (x y : R.data.incidence.Atom), decode a = x →
      decode a ≠ y → ({s, t} : Finset R.data.incidence.Atom) \ {y} = {x} →
      P.incidence.degreeIn {a} a = R.data.incidence.degreeIn {x} x := by
    intro a x y hx hy sdiffEq
    have key := RawIncidence.p1218_actual_fixed_degree_sdiff R.data R.wf Rreg {s, t} {y} a
      (by simpa only [Finset.mem_singleton] using hy)
    have state : (Finset.univ.filter (fun b : P.incidence.Atom => decode b ∉
        ({y} : Finset R.data.incidence.Atom))) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hb
        have member := fixedOutput_decode_mem R.data R.wf b
        change decode b ∈ ({s, t} : Finset R.data.incidence.Atom) at member
        have inSdiff : decode b ∈ ({s, t} : Finset R.data.incidence.Atom) \ {y} :=
          Finset.mem_sdiff.mpr ⟨member, by simpa only [Finset.mem_singleton] using hb⟩
        rw [sdiffEq, Finset.mem_singleton] at inSdiff
        exact decodeInjective (inSdiff.trans hx.symm)
      · rintro rfl
        exact hy
    change P.incidence.degreeIn (Finset.univ.filter (fun b : P.incidence.Atom => decode b ∉
      ({y} : Finset R.data.incidence.Atom))) a = _ at key
    rw [state, sdiffEq] at key
    exact key.trans (congrArg (fun z => R.data.incidence.degreeIn {x} z) hx)
  have sdiffS : ({s, t} : Finset R.data.incidence.Atom) \ {t} = {s} := by
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact h
      · exact absurd h hne
    · rintro rfl
      exact ⟨Or.inl rfl, hst⟩
  have sdiffT : ({s, t} : Finset R.data.incidence.Atom) \ {s} = {t} := by
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, hst.symm⟩
  have PdegF : P.incidence.degreeIn {aF} aF = 3 := by
    rw [Pdeg1 aF s t aFdec (by rw [aFdec]; exact hst) sdiffS,
      FreeRemainder.degree_single R singleS, hs, ht]
    exact deg3 n1 n2 n1X n2X different
  have PdegG : P.incidence.degreeIn {aG} aG = 3 := by
    rw [Pdeg1 aG t s aGdec (by rw [aGdec]; exact hst.symm) sdiffT,
      FreeRemainder.degree_single R singleT, hs, ht]
    exact deg3 n2 n1 n2X n1X (Ne.symm different)
  -- the structure of the fixed output
  have Ppath := Pwf.linePathWellFormed
  have Pacyclic := Pwf.parentAcyclic
  have Pfull : P.incidence.IsFull :=
    isolated_piece_isFullB R.data R.wf R.full ({s, t} : Finset R.data.incidence.Atom)ᶜ unaffected
  have Preg : P.incidence.IsRegular := P.incidence.isRegular_of_isFull Pfull
  -- a bond of the fixed output: the degree of `aF` drops once `aG` is cut
  have dErase : P.incidence.degreeIn ((Finset.univ : Finset P.incidence.Atom).erase aG) aF = 3 := by
    rw [eraseG]; exact PdegF
  have law := P.incidence.degreeIn_add_card_newlyFixedPortsAt Ppath Preg
    (Finset.erase_subset aG Finset.univ) (Finset.mem_erase.mpr ⟨aFG, Finset.mem_univ aF⟩)
  have newlyPositive :
      0 < (P.incidence.newlyFixedPortsAt Finset.univ (Finset.univ.erase aG) aF).card := by
    have four' := Pdeg4 aF
    omega
  obtain ⟨r, rNewly⟩ := Finset.card_pos.mp newlyPositive
  obtain ⟨-, -, gOn⟩ := P.incidence.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase rNewly
  have rAt : P.incidence.portAtom r = aF :=
    ((P.incidence.mem_newlyFixedPortsAt _ _ _ _).mp rNewly).1
  have seesG : ∃ r' : P.incidence.Port, P.incidence.portAtom r' = aF ∧
      P.incidence.SeesAtom r' aG := by
    have ne : aG ≠ P.incidence.portAtom r := by rw [rAt]; exact aFG.symm
    cases side : P.incidence.portSide r with
    | bottom =>
        rcases P.incidence.seesAtom_or_serial_of_bottom Ppath side gOn ne with sees |
          ⟨r', r'At, -, -, sees⟩
        · exact ⟨r, rAt, sees⟩
        · exact ⟨r', r'At.trans rAt, sees⟩
    | top =>
        rcases P.incidence.seesAtom_or_serial_of_top Ppath Pacyclic side gOn ne with sees |
          ⟨r', r'At, -, -, sees⟩
        · exact ⟨r, rAt, sees⟩
        · exact ⟨r', r'At.trans rAt, sees⟩
  obtain ⟨r', -, r'Sees⟩ := seesG
  let bond := P.incidence.portEdge r'
  have bondForm : P.incidence.edgeForm bond = .bond :=
    P.incidence.edgeForm_eq_bond_of_seesAtom Ppath r'Sees
  have pieceDeg : ∀ a : P.incidence.Atom,
      P.incidence.pieceDegree Finset.univ Finset.univ a = 4 := by
    intro a
    rw [P.incidence.pieceDegree_eq_degreeIn Ppath Preg (Finset.mem_univ a)]
    exact Pdeg4 a
  have direction := pair_parentVia P Pwf aF aG Pexh bond bondForm
  have bondBetween : P.incidence.PieceBondBetween Finset.univ Finset.univ aF aG := by
    rcases direction with forward | backward
    · exact whole_bond_of_parentVia bond aF aG forward
    · obtain ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩ :=
        whole_bond_of_parentVia bond aG aF backward
      exact ⟨q, p, qOwner, pOwner, qBond, pBond, qSees, pSees⟩
  have pieceShape : P.incidence.PieceIsFortyFour Finset.univ Finset.univ :=
    ⟨aF, aG, aFG, wholePair.symm, bondBetween, pieceDeg aF, pieceDeg aG⟩
  -- the bond is incident to both atoms; every edge meets one of them
  have bondAt : ∀ a : P.incidence.Atom, ∃ side, P.incidence.EdgeAtAtomOnSide a side bond := by
    intro a
    rcases direction with forward | backward
    · rcases Pexh a with rfl | rfl
      · exact ⟨.bottom, forward.2.1⟩
      · exact ⟨.top, forward.2.2⟩
    · rcases Pexh a with rfl | rfl
      · exact ⟨.top, backward.2.2⟩
      · exact ⟨.bottom, backward.2.1⟩
  have edgePort : ∀ e : P.incidence.Edge, ∃ port : P.incidence.Port, P.incidence.portEdge port = e := by
    intro e
    have nonempty := fixed_output_no_emptyB R.data R.wf ({s, t} : Finset R.data.incidence.Atom)ᶜ e
    cases form : P.incidence.edgeForm e with
    | bond =>
        have endpoints := Ppath.bondOrientation.parentVia_endpoints ⟨e, form⟩
        obtain ⟨port, -, -, portEdge⟩ := (P.incidence.edgeAtAtomOnSide_iff _ _ _).mp endpoints.2.1
        exact ⟨port, portEdge⟩
    | nonemptyEnd status =>
        have one := Ppath.nonemptyEndArity e status form
        obtain ⟨port, member⟩ := Finset.card_pos.mp (by omega : 0 < (P.incidence.portsOfEdge e).card)
        exact ⟨port, (P.incidence.mem_portsOfEdge _ _).mp member⟩
    | emptyEnd => exact absurd form nonempty
  have single : ∀ c : P.incidence.MoleculeComponent,
      c = P.incidence.moleculeComponentOfEdge bond := by
    intro c
    induction c using Quotient.inductionOn with
    | h e =>
        obtain ⟨port, portEdge⟩ := edgePort e
        obtain ⟨side, incident⟩ := bondAt (P.incidence.portAtom port)
        have adjacent : P.incidence.MoleculeEdgeAdjacent e bond :=
          ⟨P.incidence.portAtom port, P.incidence.portSide port, side,
            (P.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, portEdge⟩, incident⟩
        exact (P.incidence.moleculeComponentOfEdge_eq_iff e bond).mpr
          (Relation.EqvGen.rel _ _ adjacent)
  -- the literal output decoders
  obtain ⟨kinds, owners, -, sides, serials⟩ :=
    RawIncidence.p1218_actual_output_literal_decoders R.data R.wf
      ({s, t} : Finset R.data.incidence.Atom)ᶜ false
  let φ : P.incidence.Port → T.incidence.Port := fun q => R.port (portsP q).val
  have ownerφ : ∀ (q : P.incidence.Port) (a : P.incidence.Atom) (x : R.data.incidence.Atom),
      decode a = x → P.incidence.portAtom q = a → T.incidence.portAtom (φ q) = R.atom x := by
    intro q a x hx atA
    change T.incidence.portAtom (R.port (portsP q).val) = R.atom x
    rw [← R.portAtom, owners q, atA]
    exact congrArg R.atom hx
  -- the two selected ports, read in the remainder and in the fixed output
  have readPort : ∀ (e : T.incidence.Port) (x : R.data.incidence.Atom) (a : P.incidence.Atom),
      T.incidence.portAtom e = R.atom x → decode a = x → (x = s ∨ x = t) →
      ∃ q : P.incidence.Port, φ q = e ∧ P.incidence.portAtom q = a := by
    intro e x a eAt hx xst
    obtain ⟨Q, Qport⟩ := complete e x eAt
    have Qat : R.data.incidence.portAtom Q = x := by
      apply R.atom.injective
      rw [R.portAtom, Qport, eAt]
    have Qsel : decide (R.data.incidence.portAtom Q ∈ ({s, t} : Finset R.data.incidence.Atom)ᶜ) =
        false := by
      rw [Qat]
      rcases xst with rfl | rfl <;> simp
    refine ⟨portsP.symm ⟨Q, Qsel⟩, ?_, ?_⟩
    · change R.port (portsP (portsP.symm ⟨Q, Qsel⟩)).val = e
      rw [Equiv.apply_symm_apply]
      exact Qport
    · apply decodeInjective
      change (atomsP (P.incidence.portAtom (portsP.symm ⟨Q, Qsel⟩))).val = decode a
      rw [← owners, hx, Equiv.apply_symm_apply]
      exact Qat
  obtain ⟨first, firstφ, firstOwner⟩ := readPort e1 s aF (own1.trans hs.symm) aFdec (Or.inl rfl)
  obtain ⟨last, lastφ, lastOwner⟩ := readPort e7 t aG (own7.trans ht.symm) aGdec (Or.inr rfl)
  -- the selected ports are free ends of the fixed output
  have freeEdge : ∀ (q : P.incidence.Port) (e : T.incidence.Port) (a b : T.incidence.Atom),
      φ q = e → X.IsFreePort e → T.incidence.portAtom e = a → a ∈ X.atoms → b ∈ X.atoms →
      a ≠ b → (∀ c : P.incidence.Atom, c ≠ P.incidence.portAtom q →
        R.atom (decode c) = b) →
      P.incidence.edgeForm (P.incidence.portEdge q) = .nonemptyEnd .free := by
    intro q e a b qe eFree eAt aX bX ab otherAtom
    cases form : P.incidence.edgeForm (P.incidence.portEdge q) with
    | bond =>
        exfalso
        obtain ⟨c, cne, sees⟩ := exists_seesAtom_of_bond Ppath Pacyclic form
        have stateUniv : (Finset.univ.filter (fun c : P.incidence.Atom =>
            (atomsP c).val ∉ (∅ : Finset R.data.incidence.Atom))) = Finset.univ := by
          ext c
          simp
        have intactP : P.incidence.SegmentIntact (Finset.univ.filter (fun c : P.incidence.Atom =>
            (atomsP c).val ∉ (∅ : Finset R.data.incidence.Atom))) (P.incidence.portEdge q) := by
          rw [stateUniv]
          exact P.incidence.segmentIntact_univ _
        obtain ⟨-, seesR⟩ := RawIncidence.p1218_actual_fixed_live_seesAtom R.data R.wf Rreg
          {s, t} ∅ q c intactP sees
        have seesT := seesFaithful _ _ seesR
        change T.incidence.SeesAtom (φ q) (R.atom (decode c)) at seesT
        rw [qe, otherAtom c cne] at seesT
        have notDeadE := notDead e (by rw [eAt]; exact aX)
        have continues : X.Continues e := ⟨b, bX, by rw [eAt]; exact ab.symm, seesT⟩
        have bondForm := X.portForm_of_continues notDeadE continues
        rw [eFree.2] at bondForm
        cases bondForm
    | nonemptyEnd status =>
        cases status with
        | free => rfl
        | fixed => exact absurd form ((P.incidence.isFull_iff_no_fixedEnd.mp Pfull) _)
    | emptyEnd =>
        exfalso
        have zero := Ppath.emptyEndArity _ form
        have member : q ∈ P.incidence.portsOfEdge (P.incidence.portEdge q) :=
          (P.incidence.mem_portsOfEdge _ _).mpr rfl
        rw [Finset.card_eq_zero.mp zero] at member
        exact Finset.notMem_empty _ member
  have firstEdgeFree := freeEdge first e1 n1 n2 firstφ free1 own1 n1X n2X different (by
    intro c cne
    rcases Pexh c with rfl | rfl
    · exact absurd firstOwner.symm cne
    · rw [aGdec, ht])
  have lastEdgeFree := freeEdge last e7 n2 n1 lastφ free7 own7 n2X n1X (Ne.symm different) (by
    intro c cne
    rcases Pexh c with rfl | rfl
    · rw [aFdec, hs]
    · exact absurd lastOwner.symm cne)
  have firstFree : (P.incidence.pairPiece aF aG).IsFreePort first := by
    refine ⟨?_, (whole_pair_portForm Ppath Pacyclic Preg aF aG wholePair first).trans
      firstEdgeFree⟩
    change P.incidence.portAtom first ∈ ({aF, aG} : Finset P.incidence.Atom)
    rw [wholePair]
    exact Finset.mem_univ _
  have lastFree : (P.incidence.pairPiece aF aG).IsFreePort last := by
    refine ⟨?_, (whole_pair_portForm Ppath Pacyclic Preg aF aG wholePair last).trans
      lastEdgeFree⟩
    change P.incidence.portAtom last ∈ ({aF, aG} : Finset P.incidence.Atom)
    rw [wholePair]
    exact Finset.mem_univ _
  -- the afterfix reading
  have intactφ : ∀ (r : P.incidence.Port) (ao : P.incidence.Atom) (y : R.data.incidence.Atom)
      (o : T.incidence.Atom), decode ao = y → R.atom y = o →
      (P.incidence.SegmentIntact (Finset.univ.erase ao) (P.incidence.portEdge r) ↔
        o ∉ T.incidence.segmentAtoms (T.incidence.portEdge (φ r))) := by
    intro r ao y o hy ho
    have filterEq : (Finset.univ.filter (fun c : P.incidence.Atom =>
        (atomsP c).val ∈ (Finset.univ : Finset R.data.incidence.Atom).erase y)) =
        Finset.univ.erase ao := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro h same
        exact h (by rw [same]; exact hy)
      · intro h same
        exact h (decodeInjective (same.trans hy.symm))
    have step1 := RawIncidence.p1218_actual_output_state_segmentIntact R.data R.wf
      ({s, t} : Finset R.data.incidence.Atom)ᶜ (Finset.univ.erase y) false r
    change P.incidence.SegmentIntact (Finset.univ.filter (fun c : P.incidence.Atom =>
        (atomsP c).val ∈ (Finset.univ : Finset R.data.incidence.Atom).erase y))
        (P.incidence.portEdge r) ↔ _ at step1
    rw [filterEq] at step1
    rw [step1]
    have unaffectedClass : ¬ RawIncidence.OvSegment.AffectedSegmentPorts.OriginalClassAffected
        Rpath ({s, t} : Finset R.data.incidence.Atom)ᶜ
        (R.data.incidence.maximalOvSegmentOf (R.data.incidence.portEdge (portsP r).val)) :=
      fun affected => unaffected.false ⟨_, affected⟩
    unfold RawIncidence.SegmentIntact
    rw [ActualNestedConsumedMask.cut_segmentAtoms Rpath Racyclic _ (portsP r).val unaffectedClass]
    have step3 := R.intact_iff {y} (portsP r).val
    constructor
    · intro intactErase oOn
      have yOff : y ∉ R.data.incidence.segmentAtoms (R.data.incidence.portEdge (portsP r).val) :=
        fun member => (Finset.mem_erase.mp (intactErase member)).1 rfl
      have tIntact := step3.mp (Finset.subset_iff.mpr (fun a member => by
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, fun same => yOff ?_⟩
        rw [← same]
        exact member))
      have oMember := Finset.subset_iff.mp tIntact oOn
      rw [Finset.mem_sdiff] at oMember
      exact oMember.2 (Finset.mem_map.mpr ⟨y, Finset.mem_singleton_self y, ho⟩)
    · intro oOff
      have rIntact := step3.mpr (Finset.subset_iff.mpr (fun a member => by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun mapped => oOff ?_⟩
        obtain ⟨b, bMem, bEq⟩ := Finset.mem_map.mp mapped
        rw [Finset.mem_singleton] at bMem
        rw [← ho, ← bMem, bEq]
        exact member))
      intro a member
      have aMember := Finset.subset_iff.mp rIntact member
      rw [Finset.mem_sdiff, Finset.mem_singleton] at aMember
      exact Finset.mem_erase.mpr ⟨aMember.2, Finset.mem_univ _⟩
  have after : P.incidence.IsThirtyThreeAAfterFixing Finset.univ aF aG last ∨
      P.incidence.IsThirtyThreeAAfterFixing Finset.univ aG aF first := by
    have eraseX2 : X.atoms.erase n2 = {n1} := by
      rw [atomsX]
      ext a
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl
        exact ⟨different, Or.inl rfl⟩
    have eraseX1 : X.atoms.erase n1 = {n2} := by
      rw [atomsX]
      ext a
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · exact absurd rfl hne
        · rfl
      · rintro rfl
        exact ⟨Ne.symm different, Or.inr rfl⟩
    rcases becomes with two | two
    · left
      exact isThirtyThreeAAfterFixing_of_isTwoAfterFixing Tfull Tpath Ttop Tbottom X n2 n1
        eraseX2 rest (four n2 n2X)
        (fun p atK => notDead p (by rw [atK]; exact n2X))
        (deg3 n2 n1 n2X n1X (Ne.symm different)) e7 two Ppath Preg Pfull aG aF eraseF PdegG φ
        (fun q atK => (ownerφ q aG t aGdec atK).trans ht)
        ((kinds aG).trans (by rw [show (atomsP aG).val = t from aGdec, R.atomKind, ht]))
        (fun q => (sides q).trans (R.portSide _))
        (fun q q' serial => (serialFaithful _ _).mp ((serials q q').mp serial))
        (fun q _ => intactφ q aF s n1 aFdec hs) last lastOwner lastφ
    · right
      exact isThirtyThreeAAfterFixing_of_isTwoAfterFixing Tfull Tpath Ttop Tbottom X n1 n2
        eraseX1 rest (four n1 n1X)
        (fun p atK => notDead p (by rw [atK]; exact n1X))
        (deg3 n1 n2 n1X n2X different) e1 two Ppath Preg Pfull aF aG eraseG PdegF φ
        (fun q atK => (ownerφ q aF s aFdec atK).trans hs)
        ((kinds aF).trans (by rw [show (atomsP aF).val = s from aFdec, R.atomKind, hs]))
        (fun q => (sides q).trans (R.portSide _))
        (fun q q' serial => (serialFaithful _ _).mp ((serials q q').mp serial))
        (fun q _ => intactφ q aG t n2 aGdec ht) first firstOwner firstφ
  exact ⟨⟨pieceShape, aF, aG, aFG, wholePair, first, last, firstOwner, lastOwner, firstFree,
    lastFree, after, bond, bondForm, single⟩, firstφ, lastφ⟩

end Core

end

end Boltzmann.Estimates.Section92ActualFortyFourCertificateB
