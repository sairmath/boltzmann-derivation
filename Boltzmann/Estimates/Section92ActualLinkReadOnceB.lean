module

public import Boltzmann.Estimates.Section92ActualLinkDispatchB
public import Boltzmann.Molecule.Cutting.CutSequenceInvariants
public import Boltzmann.Molecule.Cutting.AtomPorts
public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# One source link is read at most once along the actual fold

Locked arXiv:2408.07818v3: Definition 8.3 and Remark 8.6(1) (printed pp.
68–69), Definition 8.16 (p. 73), Definition 9.4(3a), (3e) (pp. 83–84) and the
remark before (9.78) (p. 89): "in the initial link case corresponding to
Proposition 9.2 (3)–(4), we should extract the indicator function
`1_{e₁∼in e₂}` from `1_L^ε`". The extraction is legitimate only if no source
link is extracted twice; the canonical link assignment of
`Section92ActualLinkDispatchB` needs exactly this (`LinkReadOnceB`).

## What is proved

* `LaterMeetDeadB`: if a component listed before `X` meets a maximal
  ov-segment `σ` and `X` meets `σ` too, then `σ` is broken on `X` (Remark
  8.6(1): a cut breaks every segment it meets on its fixed side, and by
  Definition 8.16(1) the fixed side is listed after the free side). Proved for
  every legal cut of a sound molecule (`laterMeetDeadB_cutAt`), every legal
  branch from the whole molecule (`laterMeetDeadB_run`), hence on the run output
  of every leaf of every per-leaf core (`laterMeetDeadB_outputMolecule`).
* The witnesses of a link node force its component to be alive on one of the
  two segments of the link it reads. On a broken segment Definition 8.3(2b)
  leaves a fixed end at every atom (`exists_fixed_of_dead`: the end itself, or
  the fixed bottom end of the simple pair at an O-atom); a `{4}` has no fixed
  end and a `{3}` exactly one; the free end of an external witness of a `{3}`
  at an O-atom is not serial with the fixed end, and the two ends of an end
  pair are distinct and, at an O-atom, not serial
  (`not_dead_of_external_free`, `not_dead_or_not_dead_of_endPair`).
* `readsAtB_of_linkNode`, `eq_of_readsAtB`: a link node reading `l` is alive on
  a segment of `l` that it meets, and each segment of `l` is met by its
  component or an earlier one; two such components coincide.
* `linkReadOnceB`: **no source link is read at two link nodes**, on every leaf
  of every per-leaf core and for every selection; the block of a `{3}` or
  `{4}` component is unique and the plan has no repeated block
  (`nodup_refinePlanB`).
* `canonicalLinkAssignmentB_valid_of_core`: the canonical link assignment is
  valid with no hypothesis.

## Nonclaims

No integral, cost or transfer is touched; only the combinatorics of the
witnesses of Definition 9.4 on the actual run output. The case of an empty end
linked to another empty end (Definition 9.4(3f)) is not a link node and is not
treated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkReadOnceB

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open Section92ActualPrefixBlockReaderB Section92ActualEventDispatchB
open Section92ActualLinkAssignmentB Section92ActualLinkDispatchB

noncomputable section

/-! ## The invariant: an earlier meeting breaks every later meeting -/

section Invariant

variable {M : RawIncidence}

/-- A component meets the maximal ov-segment of `e`: one of its atoms lies on
it. -/
def MeetsSegB (X : M.CutComponent) (e : M.Edge) : Prop :=
  ∃ a ∈ X.atoms, a ∈ M.segmentAtoms e

theorem MeetsSegB.mono {X Y : M.CutComponent} {e : M.Edge} (meets : MeetsSegB X e)
    (sub : X.atoms ⊆ Y.atoms) : MeetsSegB Y e := by
  obtain ⟨a, ha, hae⟩ := meets
  exact ⟨a, sub ha, hae⟩

theorem MeetsSegB.congr {X : M.CutComponent} {e f : M.Edge} (meets : MeetsSegB X e)
    (same : M.SameMaximalOvSegment e f) : MeetsSegB X f := by
  obtain ⟨a, ha, hae⟩ := meets
  exact ⟨a, ha, (M.segmentAtoms_congr same) ▸ hae⟩

/-- A component meets the segment of every port at one of its atoms. -/
theorem meetsSegB_of_port {X : M.CutComponent} {p : M.Port} (hp : M.portAtom p ∈ X.atoms) :
    MeetsSegB X (M.portEdge p) :=
  ⟨M.portAtom p, hp, M.portAtom_mem_segmentAtoms p⟩

/-- **An earlier meeting breaks every later meeting** (Remark 8.6(1) and
Definition 8.16(1)): whenever a component listed before `X` meets the maximal
ov-segment of `e` and `X` meets it too, the segment is broken on `X`. -/
def LaterMeetDeadB (mol : M.CutMolecule) : Prop :=
  ∀ (k j : ℕ) (Y X : M.CutComponent), k < j → mol[k]? = some Y → mol[j]? = some X →
    ∀ e : M.Edge, MeetsSegB Y e → MeetsSegB X e → X.dead e

/-- A molecule with at most one component satisfies the invariant. -/
theorem laterMeetDeadB_optional (C : M.CutComponent) :
    LaterMeetDeadB (CutMolecule.optional C) := by
  intro k j Y X hkj hY hX
  by_cases empty : C.atoms = ∅
  · rw [CutMolecule.optional_of_eq C empty] at hY
    simp at hY
  · rw [CutMolecule.optional_of_ne C empty] at hX
    rcases j with _ | j
    · omega
    · simp at hX

/-- **A legal cut of a sound molecule keeps the invariant.** The piece keeps
the broken segments of the cut component, the remainder adds every segment
that the piece meets, and the piece is listed before the remainder. -/
theorem laterMeetDeadB_cutAt {mol : M.CutMolecule} (hsound : mol.Sound)
    (h : LaterMeetDeadB mol) {i : ℕ} {A : Finset M.Atom} (hlegal : mol.LegalCut i A) :
    LaterMeetDeadB (mol.cutAt i A) := by
  classical
  obtain ⟨C, hC, hAC⟩ := hlegal
  have hCne : C.atoms ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp (hsound.nonempty C (List.mem_of_getElem? hC))
  by_cases hproper : A ≠ ∅ ∧ C.atoms \ A ≠ ∅
  · obtain ⟨hA, hrest⟩ := hproper
    have hlt : ∀ {k : ℕ}, k < i → (mol.cutAt i A)[k]? = mol[k]? := fun hk =>
      mol.cutAt_getElem_of_lt hC A hk
    have pieceSub : (C.piece A).atoms ⊆ C.atoms := by
      rw [CutComponent.piece_atoms]
      exact hAC
    have remSub : (C.remainder A).atoms ⊆ C.atoms := by
      rw [CutComponent.remainder_atoms]
      exact Finset.sdiff_subset
    intro k j Y X hkj hY hX e hYe hXe
    rcases mol.cutAt_position_proper hC hA hrest hX with ⟨hji, hX'⟩ | ⟨hij, hXeq⟩ |
        ⟨hij, hXeq⟩ | ⟨hji, hX'⟩
    · have hY' : mol[k]? = some Y := by
        rw [← hlt (by omega)]
        exact hY
      exact h k j Y X hkj hY' hX' e hYe hXe
    · subst hXeq
      have hY' : mol[k]? = some Y := by
        rw [← hlt (by omega)]
        exact hY
      exact h k i Y C (by omega) hY' hC e hYe (hXe.mono pieceSub)
    · subst hXeq
      rcases mol.cutAt_position_proper hC hA hrest hY with ⟨hki, hY'⟩ | ⟨hik, hYeq⟩ |
          ⟨hik, _⟩ | ⟨hki, _⟩
      · exact Or.inl (h k i Y C hki hY' hC e hYe (hXe.mono remSub))
      · subst hYeq
        obtain ⟨a, ha, hae⟩ := hYe
        rw [CutComponent.piece_atoms] at ha
        exact Or.inr ⟨a, ha, hae⟩
      · omega
      · omega
    · rcases mol.cutAt_position_proper hC hA hrest hY with ⟨hki, hY'⟩ | ⟨hik, hYeq⟩ |
          ⟨hik, hYeq⟩ | ⟨hki, hY'⟩
      · exact h k (j - 1) Y X (by omega) hY' hX' e hYe hXe
      · subst hYeq
        exact h i (j - 1) C X (by omega) hC hX' e (hYe.mono pieceSub) hXe
      · subst hYeq
        exact h i (j - 1) C X (by omega) hC hX' e (hYe.mono remSub) hXe
      · exact h (k - 1) (j - 1) Y X (by omega) hY' hX' e hYe hXe
  · obtain ⟨P, hcut, hPatoms, hPdead⟩ : ∃ P : M.CutComponent,
        mol.cutAt i A = mol.take i ++ [P] ++ mol.drop (i + 1) ∧ P.atoms = C.atoms ∧
        ∀ e, C.dead e → P.dead e := by
      rcases mol.cutAt_eq_single_cases hC hCne hproper with ⟨hA, hcut⟩ | ⟨_, hrest, hcut⟩
      · exact ⟨C.remainder A, hcut, by rw [CutComponent.remainder_atoms, hA, Finset.sdiff_empty],
          fun e hd => Or.inl hd⟩
      · have hAeq : A = C.atoms := hAC.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hrest)
        exact ⟨C.piece A, hcut, by rw [CutComponent.piece_atoms, hAeq], fun _ hd => hd⟩
    have back : ∀ {j : ℕ} {X : M.CutComponent}, (mol.cutAt i A)[j]? = some X →
        ∃ X0 : M.CutComponent, mol[j]? = some X0 ∧ X.atoms = X0.atoms ∧
          ∀ e, X0.dead e → X.dead e := by
      intro j X hX
      rcases mol.cutAt_position_single hC hcut hX with ⟨hij, hXeq⟩ | ⟨_, hX'⟩
      · subst hXeq
        subst hij
        exact ⟨C, hC, hPatoms, hPdead⟩
      · exact ⟨X, hX', rfl, fun _ hd => hd⟩
    intro k j Y X hkj hY hX e hYe hXe
    obtain ⟨Y0, hY0, hYatoms, -⟩ := back hY
    obtain ⟨X0, hX0, hXatoms, hXdead⟩ := back hX
    exact hXdead e (h k j Y0 X0 hkj hY0 hX0 e (hYe.mono hYatoms.le) (hXe.mono hXatoms.le))

/-- **Every state along a legal branch from a sound molecule with the invariant
keeps it.** -/
theorem laterMeetDeadB_run {V : Type} :
    ∀ {t : OperationTree M V} (b : OperationTree.Branch t) (s : OperationTree.State M V),
      b.Legal s → CutMolecule.Sound s.molecule → LaterMeetDeadB s.molecule →
        LaterMeetDeadB (b.run s).molecule
  | _, OperationTree.Branch.leaf, _, _, _, h => h
  | OperationTree.cut _ _ _, OperationTree.Branch.cut b, _, hl, hs, h =>
      laterMeetDeadB_run b _ hl.2 (hs.cutAt hl.1) (laterMeetDeadB_cutAt hs h hl.1)
  | OperationTree.split _ _ _, OperationTree.Branch.split _ b, _, hl, hs, h =>
      laterMeetDeadB_run b _ hl.2 hs h

-- copy of `sound_optional_univ` in `Section92Eq954InputsB`
/-- The whole molecule as an optional component is sound. -/
theorem soundOptionalUnivB (data : MoleculeData) :
    CutMolecule.Sound
      (CutMolecule.optional (CutComponent.remainderOf data.incidence Finset.univ)) := by
  by_cases hne : (Finset.univ : Finset data.incidence.Atom).Nonempty
  · rw [CutMolecule.optional_of_ne _ (Finset.nonempty_iff_ne_empty.mp hne)]
    exact CutMolecule.sound_whole data.incidence hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [CutMolecule.optional_of_eq _ hne]
    exact ⟨fun i X h => by simp at h, fun i j _ C D hC _ => by simp at hC,
      fun X hX => by simp at hX⟩

end Invariant

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The run output of every leaf satisfies the invariant.** -/
theorem laterMeetDeadB_outputMolecule (output : PerLeafCore constants input)
    (leaf : Leaf output.word) : LaterMeetDeadB (outputMolecule output.word leaf) :=
  laterMeetDeadB_run leaf.2 _ (output.legal leaf) (soundOptionalUnivB _)
    (laterMeetDeadB_optional _)

end Output

/-! ## The witnesses force a living segment -/

section Witness

variable {M : RawIncidence}

/-- The fixed ends and the non-fixed ports of an atom are its four ports. -/
theorem card_fixedPortsAt_add_degree (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (X : M.CutComponent) (a : M.Atom) :
    (X.fixedPortsAt a).card + X.degree a = 4 := by
  classical
  have split : (X.fixedPortsAt a).card + (X.nonFixedPortsAt a).card =
      (M.portsAtAtom a).card := by
    unfold CutComponent.fixedPortsAt CutComponent.nonFixedPortsAt
    convert Finset.card_filter_add_card_filter_not (s := M.portsAtAtom a)
      (fun p => X.portForm p = .nonemptyEnd .fixed)
  rw [M.card_portsAtAtom_eq_four htop hbottom a] at split
  unfold CutComponent.degree
  exact split

theorem mem_fixedPortsAt {X : M.CutComponent} {a : M.Atom} {p : M.Port}
    (hp : M.portAtom p = a) (hpf : X.portForm p = .nonemptyEnd .fixed) :
    p ∈ X.fixedPortsAt a := by
  classical
  unfold CutComponent.fixedPortsAt
  exact Finset.mem_filter.mpr ⟨(M.mem_portsAtAtom a p).mpr hp, hpf⟩

/-- At an atom of degree at least three a component carries at most one fixed
end. -/
theorem fixed_eq_of_three_le_degree (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (X : M.CutComponent) {a : M.Atom} (hdeg : 3 ≤ X.degree a)
    {p q : M.Port} (hp : M.portAtom p = a) (hq : M.portAtom q = a)
    (hpf : X.portForm p = .nonemptyEnd .fixed) (hqf : X.portForm q = .nonemptyEnd .fixed) :
    p = q := by
  have total := card_fixedPortsAt_add_degree htop hbottom X a
  have one : (X.fixedPortsAt a).card ≤ 1 := by omega
  exact Finset.card_le_one.mp one p (mem_fixedPortsAt hp hpf) q (mem_fixedPortsAt hq hqf)

/-- At an atom of degree four a component carries no fixed end. -/
theorem not_fixed_of_degree_four (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (X : M.CutComponent) {a : M.Atom} (hdeg : X.degree a = 4)
    {p : M.Port} (hp : M.portAtom p = a) : X.portForm p ≠ .nonemptyEnd .fixed := by
  intro hpf
  have total := card_fixedPortsAt_add_degree htop hbottom X a
  have zero : (X.fixedPortsAt a).card = 0 := by omega
  have member := mem_fixedPortsAt hp hpf
  rw [Finset.card_eq_zero] at zero
  rw [zero] at member
  exact Finset.notMem_empty p member

/-- **On a broken segment every atom carries a fixed end of the segment**
(Definition 8.3(2b)): a port of a broken segment is itself fixed, or it is the
free top end of the simple pair at an O-atom, whose serial bottom end is fixed. -/
theorem exists_fixed_of_dead (hpath : M.LinePathWellFormed) (X : M.CutComponent) {p : M.Port}
    (hdead : X.dead (M.portEdge p)) :
    ∃ q : M.Port, M.portAtom q = M.portAtom p ∧
      M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) ∧
      X.portForm q = .nonemptyEnd .fixed ∧
      (X.portForm p ≠ .nonemptyEnd .fixed →
        M.atomKind (M.portAtom p) = .O ∧ M.SerialPortsAt p q) := by
  have hform : X.portForm p = brokenForm M p := X.portForm_of_dead hdead
  by_cases hfixed : X.portForm p = .nonemptyEnd .fixed
  · exact ⟨p, rfl, M.sameMaximalOvSegment_refl _, hfixed, fun h => absurd hfixed h⟩
  · have hO : M.atomKind (M.portAtom p) = .O := by
      cases hk : M.atomKind (M.portAtom p) with
      | C =>
          exfalso
          apply hfixed
          rw [hform]
          unfold brokenForm
          rw [ite_eq_left hk]
      | O => rfl
    have htopSide : M.portSide p = .top := by
      cases hs : M.portSide p with
      | bottom =>
          exfalso
          apply hfixed
          rw [hform]
          unfold brokenForm
          rw [ite_eq_right (by rw [hO]; decide), ite_eq_left hs]
      | top => rfl
    have hserial : M.SerialPortsAt p (M.serialPartner hpath p) :=
      M.serialPortsAt_serialPartner hpath p
    have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge (M.serialPartner hpath p)) :=
      M.sameMaximalOvSegment_of_serialPortsAt hO hserial
    have hqdead : X.dead (M.portEdge (M.serialPartner hpath p)) := X.dead_congr hsame hdead
    have hqatom : M.portAtom (M.serialPartner hpath p) = M.portAtom p := hserial.1.symm
    have hqbottom : M.portSide (M.serialPartner hpath p) = .bottom := by
      cases hs : M.portSide (M.serialPartner hpath p) with
      | bottom => rfl
      | top => exact absurd (htopSide.trans hs.symm) hserial.2.1
    refine ⟨M.serialPartner hpath p, hqatom, hsame, ?_, fun _ => ⟨hO, hserial⟩⟩
    rw [X.portForm_of_dead hqdead]
    unfold brokenForm
    rw [ite_eq_right (by rw [hqatom, hO]; decide), ite_eq_left hqbottom]

/-- **The free end of an external witness lies on a living segment**: for a
`{4}` (no fixed end), or for a `{3}` whose free end is not serial with its
fixed end at an O-atom. -/
theorem not_dead_of_external_free (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (X : M.CutComponent) {a : M.Atom} {e : M.Port}
    (he : M.portAtom e = a) (hfree : X.portForm e = .nonemptyEnd .free)
    (shape : X.degree a = 4 ∨ (3 ≤ X.degree a ∧ ∃ e1 : M.Port, M.portAtom e1 = a ∧
      X.portForm e1 = .nonemptyEnd .fixed ∧ (M.atomKind a = .O → ¬ M.SerialPortsAt e e1))) :
    ¬ X.dead (M.portEdge e) := by
  intro hdead
  obtain ⟨q, hqa, -, hqf, hfreeCase⟩ := exists_fixed_of_dead hpath X hdead
  have hne : X.portForm e ≠ .nonemptyEnd .fixed := by
    rw [hfree]
    intro h
    cases h
  obtain ⟨hO, hserial⟩ := hfreeCase hne
  rcases shape with four | ⟨three, e1, he1a, he1f, nonserial⟩
  · exact not_fixed_of_degree_four htop hbottom X four (hqa.trans he) hqf
  · have same : q = e1 :=
      fixed_eq_of_three_le_degree htop hbottom X three (hqa.trans he) he1a hqf he1f
    subst same
    exact nonserial (he ▸ hO) hserial

/-- **An end pair lies on a living segment**: at an atom of degree at least
three, the two ends of an end pair are not both on broken segments (two
broken segments would give two fixed ends, unless they are one segment, and
two distinct ports of one segment at one atom are serial at an O-atom and
impossible at a C-atom). -/
theorem not_dead_or_not_dead_of_endPair (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (X : M.CutComponent) {a : M.Atom}
    (hdeg : 3 ≤ X.degree a) {ei ej : M.Port} (pair : X.EndPairAt a ei ej) :
    ¬ X.dead (M.portEdge ei) ∨ ¬ X.dead (M.portEdge ej) := by
  by_contra both
  rw [not_or, not_not, not_not] at both
  obtain ⟨hia, hja, hne, -, -, nonserial⟩ := pair
  obtain ⟨qi, hqia, hsi, hqif, -⟩ := exists_fixed_of_dead hpath X both.1
  obtain ⟨qj, hqja, hsj, hqjf, -⟩ := exists_fixed_of_dead hpath X both.2
  have hq : qi = qj := fixed_eq_of_three_le_degree htop hbottom X hdeg (hqia.trans hia)
    (hqja.trans hja) hqif hqjf
  subst hq
  have hsame : M.SameMaximalOvSegment (M.portEdge ei) (M.portEdge ej) :=
    hsi.trans (M.sameMaximalOvSegment_symm hsj)
  have hline := M.lineOfEdge_eq_of_sameMaximalOvSegment hsame
  have hatom : M.portAtom ei = M.portAtom ej := hia.trans hja.symm
  by_cases hside : M.portSide ei = M.portSide ej
  · exact hne (M.port_eq_of_same_atom_side_line hpath hacyclic hatom hside hline)
  · have hserial : M.SerialPortsAt ei ej := ⟨hatom, hside, hline⟩
    cases hk : M.atomKind a with
    | O => exact nonserial hk hserial
    | C =>
        have hCi : M.atomKind (M.portAtom ei) = .C := by rw [hia]; exact hk
        have hCj : M.atomKind (M.portAtom ej) = .C := by rw [hja]; exact hk
        cases hs : M.portSide ei with
        | bottom =>
            have hjs : M.portSide ej = .top := by
              cases hs' : M.portSide ej with
              | bottom => exact absurd (hs.trans hs'.symm) hside
              | top => rfl
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom hCi hs hjs hsame
        | top =>
            have hjs : M.portSide ej = .bottom := by
              cases hs' : M.portSide ej with
              | bottom => rfl
              | top => exact absurd (hs.trans hs'.symm) hside
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom.symm hCj hjs hs
              (M.sameMaximalOvSegment_symm hsame)

end Witness

/-! ## Readers of one link -/

section Readers

variable {M : RawIncidence}

/-- **A reader of a link at the component index `i`** (`σ₁`, `σ₂`: two edges
on the two segments of the link): the component at `i` is alive on one of the
two segments and meets it, and each of the two segments is met by the
component at `i` or by an earlier one. -/
def ReadsAtB (mol : M.CutMolecule) (i : ℕ) (σ₁ σ₂ : M.Edge) : Prop :=
  (∃ X, mol[i]? = some X ∧ ((¬ X.dead σ₁ ∧ MeetsSegB X σ₁) ∨ (¬ X.dead σ₂ ∧ MeetsSegB X σ₂))) ∧
    (∃ k ≤ i, ∃ Y, mol[k]? = some Y ∧ MeetsSegB Y σ₁) ∧
    (∃ k ≤ i, ∃ Y, mol[k]? = some Y ∧ MeetsSegB Y σ₂)

/-- **Two readers of one link are the same component**: the later one would be
alive on a segment met by the earlier one or by a component before it. -/
theorem eq_of_readsAtB {mol : M.CutMolecule} (h : LaterMeetDeadB mol) {i j : ℕ}
    {σ₁ σ₂ : M.Edge} (hi : ReadsAtB mol i σ₁ σ₂) (hj : ReadsAtB mol j σ₁ σ₂) : i = j := by
  have key : ∀ {i j : ℕ}, i < j → ReadsAtB mol i σ₁ σ₂ → ReadsAtB mol j σ₁ σ₂ → False := by
    intro i j hij hi hj
    obtain ⟨⟨X, hX, alive⟩, -, -⟩ := hj
    obtain ⟨-, ⟨k₁, hk₁, Y₁, hY₁, m₁⟩, ⟨k₂, hk₂, Y₂, hY₂, m₂⟩⟩ := hi
    rcases alive with ⟨notDead, meets⟩ | ⟨notDead, meets⟩
    · exact notDead (h k₁ j Y₁ X (by omega) hY₁ hX σ₁ m₁ meets)
    · exact notDead (h k₂ j Y₂ X (by omega) hY₂ hX σ₂ m₂ meets)
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (key hij hi hj).elim
  · exact hij
  · exact (key hij hj hi).elim

/-- A component of a single atom of degree at least three refines into at most
one block. -/
theorem refineComponentB_eq_of_single {s : Bool} {k : ℕ} {X : M.CutComponent} {a : M.Atom}
    (hatoms : X.atoms = {a}) {B B' : BlockB M} (hB : B ∈ refineComponentB s k X)
    (hB' : B' ∈ refineComponentB s k X) : B = B' := by
  unfold refineComponentB at hB hB'
  split_ifs at hB hB' with two three iso pairA pairB
  · rw [List.mem_singleton] at hB hB'
    rw [hB, hB']
  · rw [List.mem_singleton] at hB hB'
    rw [hB, hB']
  · rw [List.mem_singleton] at hB hB'
    rw [hB, hB']
  · exfalso
    obtain ⟨-, m, n, hmn, hpair, -⟩ := pairA
    have card := Finset.card_pair hmn
    rw [← hpair, hatoms, Finset.card_singleton] at card
    omega
  · rw [List.mem_singleton] at hB hB'
    rw [hB, hB']
  · simp at hB

/-- The refined blocks of one component are pairwise distinct. -/
theorem nodup_refineComponentB (s : Bool) (k : ℕ) (X : M.CutComponent) :
    (refineComponentB s k X).Nodup := by
  unfold refineComponentB
  split_ifs
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton]
    intro same
    have tags := congrArg BlockB.tag same
    simp at tags
  · exact List.nodup_singleton _
  · exact List.nodup_nil

/-- **The plan has no repeated block**: the blocks of one component are
distinct and blocks of different components carry different sources. -/
theorem nodup_refinePlanFromB (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule), (refinePlanFromB select i mol).Nodup
  | _, [] => List.nodup_nil
  | i, X :: rest => by
      simp only [refinePlanFromB]
      refine List.Nodup.append (nodup_refineComponentB _ _ _)
        (nodup_refinePlanFromB select (i + 1) rest) ?_
      intro B hB hB'
      have here := refineComponentB_source hB
      obtain ⟨j, Y, -, hY⟩ := mem_refinePlanFromB select (i + 1) rest B hB'
      have later := refineComponentB_source hY
      omega

theorem nodup_refinePlanB (select : ℕ → Bool) (mol : M.CutMolecule) :
    (refinePlanB select mol).Nodup :=
  nodup_refinePlanFromB select 0 mol

/-- Equal entries of a list without repetition sit at equal positions. -/
theorem eq_of_getElem?_eq_of_nodup {α : Type*} {l : List α} (nodup : l.Nodup) {n m : ℕ}
    {x : α} (hn : l[n]? = some x) (hm : l[m]? = some x) : n = m := by
  have below : ∀ {k : ℕ}, l[k]? = some x → k < l.length := fun hk =>
    (List.getElem?_eq_some_iff.mp hk).1
  rcases Nat.lt_trichotomy n m with hnm | hnm | hnm
  · exact absurd (hn.trans hm.symm) (List.nodup_iff_getElem?_ne_getElem?.mp nodup n m hnm
      (below hm))
  · exact hnm
  · exact absurd (hm.trans hn.symm) (List.nodup_iff_getElem?_ne_getElem?.mp nodup m n hnm
      (below hn))

end Readers

/-! ## No source link is read twice -/

section ReadOnce

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The target edge of the first end of a source link. -/
abbrev linkEdgeOneB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (l : source.molecule.data.incidence.Link) : (output.word.target leaf.1).incidence.Edge :=
  (output.word.trace leaf.1).edgeMap (linkFirstB source.molecule.data l).1

/-- The target edge of the second end of a source link. -/
abbrev linkEdgeTwoB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (l : source.molecule.data.incidence.Link) : (output.word.target leaf.1).incidence.Edge :=
  (output.word.trace leaf.1).edgeMap (linkSecondB source.molecule.data l).1

/-- **The component of a link node is a `{3}` or a `{4}`**, and a `{3}` exactly
when the block is a `{3}` block. -/
theorem linkNode_shapeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {B : BlockB (output.word.target leaf.1).incidence}
    (member : B ∈ refinePlanB select (outputMolecule output.word leaf))
    (node : LinkNodeB output leaf B) {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X) :
    (B.tag = .three ∧ X.IsThree) ∨ (B.tag = .isolated ∧ X.IsFour) := by
  obtain ⟨X0, lookup0, inX0⟩ := mem_refinePlanB select _ B member
  rw [lookup] at lookup0
  obtain rfl := Option.some.inj lookup0
  rcases node with ⟨three, -, notPair, -⟩ | ⟨isolated, ⟨X1, lookup1, four⟩, -⟩
  · left
    refine ⟨three, ?_⟩
    rcases (refineComponentB_three inX0 three).2 with ⟨isThree, -⟩ | ⟨pair, -⟩
    · exact isThree
    · exact (notPair ⟨X, lookup, pair⟩).elim
  · right
    rw [lookup] at lookup1
    obtain rfl := Option.some.inj lookup1
    exact ⟨isolated, four⟩

/-- The degree of the atom of a single-atom `{3}` or `{4}` component. -/
theorem degree_of_shapeB {M : RawIncidence} {X : M.CutComponent} {a : M.Atom}
    (hatoms : X.atoms = {a}) :
    (X.IsThree → X.degree a = 3) ∧ (X.IsFour → X.degree a = 4) := by
  constructor
  · rintro ⟨n, hn, hdeg⟩
    rw [hatoms, Finset.singleton_inj] at hn
    rw [hn]
    exact hdeg
  · rintro ⟨n, hn, hdeg⟩
    rw [hatoms, Finset.singleton_inj] at hn
    rw [hn]
    exact hdeg

/-- An earlier live port meets its segment in a component listed before. -/
theorem exists_earlier_meets {M : RawIncidence} {mol : M.CutMolecule} {i : ℕ} {n' : M.Atom}
    {e' : M.Port} (earlier : RawIncidence.GoodnessContext.EarlierLivePort (mol.take i) n' e') :
    ∃ k < i, ∃ Y, mol[k]? = some Y ∧ MeetsSegB Y (M.portEdge e') := by
  obtain ⟨Y, hY, hn', he', -⟩ := earlier
  obtain ⟨k, hk, hkY⟩ := List.mem_take_iff_getElem.mp hY
  refine ⟨k, (Nat.lt_min.mp hk).1, Y, ?_, ⟨n', hn', he' ▸ M.portAtom_mem_segmentAtoms e'⟩⟩
  rw [List.getElem?_eq_some_iff]
  exact ⟨(Nat.lt_min.mp hk).2, hkY⟩

/-- From a reading of `l` by two edges, a statement on the segment of one edge
transfers to one of the two link edges. -/
theorem readsAtB_of_reads (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {l : source.molecule.data.incidence.Link}
    {E₁ E₂ : (output.word.target leaf.1).incidence.Edge}
    (reads : LinkReadsB output leaf l E₁ E₂) (i : ℕ)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (alive : (¬ X.dead E₁ ∧ MeetsSegB X E₁) ∨ (¬ X.dead E₂ ∧ MeetsSegB X E₂))
    (one : ∃ k ≤ i, ∃ Y, (outputMolecule output.word leaf)[k]? = some Y ∧ MeetsSegB Y E₁)
    (two : ∃ k ≤ i, ∃ Y, (outputMolecule output.word leaf)[k]? = some Y ∧ MeetsSegB Y E₂) :
    ReadsAtB (outputMolecule output.word leaf) i (linkEdgeOneB output leaf l)
      (linkEdgeTwoB output leaf l) := by
  have transfer : ∀ {E σ : (output.word.target leaf.1).incidence.Edge}
      {Z : (output.word.target leaf.1).incidence.CutComponent},
      (output.word.target leaf.1).incidence.SameMaximalOvSegment E σ →
        (¬ Z.dead E ∧ MeetsSegB Z E) → (¬ Z.dead σ ∧ MeetsSegB Z σ) := by
    intro E σ Z same ⟨notDead, meets⟩
    exact ⟨fun dead => notDead (Z.dead_congr
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm same) dead),
      meets.congr same⟩
  have meetsTransfer : ∀ {E σ : (output.word.target leaf.1).incidence.Edge},
      (output.word.target leaf.1).incidence.SameMaximalOvSegment E σ →
        (∃ k ≤ i, ∃ Y, (outputMolecule output.word leaf)[k]? = some Y ∧ MeetsSegB Y E) →
        (∃ k ≤ i, ∃ Y, (outputMolecule output.word leaf)[k]? = some Y ∧ MeetsSegB Y σ) := by
    intro E σ same ⟨k, hk, Y, hY, meets⟩
    exact ⟨k, hk, Y, hY, meets.congr same⟩
  rcases reads with ⟨first, second⟩ | ⟨first, second⟩
  · refine ⟨⟨X, lookup, ?_⟩, meetsTransfer first one, meetsTransfer second two⟩
    rcases alive with a₁ | a₂
    · exact Or.inl (transfer first a₁)
    · exact Or.inr (transfer second a₂)
  · refine ⟨⟨X, lookup, ?_⟩, meetsTransfer second two, meetsTransfer first one⟩
    rcases alive with a₁ | a₂
    · exact Or.inr (transfer first a₁)
    · exact Or.inl (transfer second a₂)

/-- **A link node reading `l` is a reader of `l` at its component index.** -/
theorem readsAtB_of_linkNode (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {n : ℕ} {B : BlockB (output.word.target leaf.1).incidence}
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (node : LinkNodeB output leaf B) {l : source.molecule.data.incidence.Link}
    (witness : LinkWitnessReadsB output leaf B l) :
    ReadsAtB (outputMolecule output.word leaf) B.source (linkEdgeOneB output leaf l)
      (linkEdgeTwoB output leaf l) := by
  have wf := (output.word.trace leaf.1).target_wellFormed
  have hpath := wf.linePathWellFormed
  have hacyclic := wf.parentAcyclic
  have htop := wf.atomsHaveTwoTopPorts
  have hbottom := wf.atomsHaveTwoBottomPorts
  have member : B ∈ refinePlanB select (outputMolecule output.word leaf) :=
    List.mem_reverse.mp (List.mem_of_getElem? block)
  obtain ⟨e, e', ports, reads⟩ := witness
  rcases ports with ⟨X, lookup, a, hatoms, pair⟩ | ⟨three, X, lookup, a, hatoms, e1, fixed1, atom1,
      earlier, free, atomE, nonserial⟩ | ⟨isolated, X, lookup, a, hatoms, earlier, free, atomE⟩
  · -- an end pair: alive on one of the two segments, both met by the component
    have shape := linkNode_shapeB output leaf select member node lookup
    have degrees := degree_of_shapeB hatoms
    have hdeg : 3 ≤ X.degree a := by
      rcases shape with ⟨-, isThree⟩ | ⟨-, isFour⟩
      · rw [degrees.1 isThree]
      · rw [degrees.2 isFour]
        omega
    have hea : (output.word.target leaf.1).incidence.portAtom e ∈ X.atoms := by
      rw [pair.1, hatoms]
      exact Finset.mem_singleton_self a
    have he'a : (output.word.target leaf.1).incidence.portAtom e' ∈ X.atoms := by
      rw [pair.2.1, hatoms]
      exact Finset.mem_singleton_self a
    have alive := not_dead_or_not_dead_of_endPair hpath hacyclic htop hbottom X hdeg pair
    refine readsAtB_of_reads output leaf reads B.source lookup ?_
      ⟨B.source, le_rfl, X, lookup, meetsSegB_of_port hea⟩
      ⟨B.source, le_rfl, X, lookup, meetsSegB_of_port he'a⟩
    rcases alive with a₁ | a₂
    · exact Or.inl ⟨a₁, meetsSegB_of_port hea⟩
    · exact Or.inr ⟨a₂, meetsSegB_of_port he'a⟩
  · -- the external pair of a `{3}`
    have shape := linkNode_shapeB output leaf select member node lookup
    have isThree : X.IsThree := by
      rcases shape with ⟨-, isThree⟩ | ⟨isolated, -⟩
      · exact isThree
      · rw [three] at isolated
        cases isolated
    have hdeg := (degree_of_shapeB hatoms).1 isThree
    have hea : (output.word.target leaf.1).incidence.portAtom e ∈ X.atoms := free.1
    have alive := not_dead_of_external_free hpath htop hbottom X atomE free.2
      (Or.inr ⟨by omega, e1, atom1, fixed1.2, nonserial⟩)
    obtain ⟨n', earlierPort⟩ := earlier
    obtain ⟨k, hk, Y, hY, meetsY⟩ := exists_earlier_meets earlierPort
    exact readsAtB_of_reads output leaf reads B.source lookup
      (Or.inl ⟨alive, meetsSegB_of_port hea⟩)
      ⟨B.source, le_rfl, X, lookup, meetsSegB_of_port hea⟩ ⟨k, hk.le, Y, hY, meetsY⟩
  · -- the external pair of a `{4}`
    have shape := linkNode_shapeB output leaf select member node lookup
    have isFour : X.IsFour := by
      rcases shape with ⟨three, -⟩ | ⟨-, isFour⟩
      · rw [isolated] at three
        cases three
      · exact isFour
    have hdeg := (degree_of_shapeB hatoms).2 isFour
    have hea : (output.word.target leaf.1).incidence.portAtom e ∈ X.atoms := free.1
    have alive := not_dead_of_external_free hpath htop hbottom X atomE free.2 (Or.inl hdeg)
    obtain ⟨n', earlierPort⟩ := earlier
    obtain ⟨k, hk, Y, hY, meetsY⟩ := exists_earlier_meets earlierPort
    exact readsAtB_of_reads output leaf reads B.source lookup
      (Or.inl ⟨alive, meetsSegB_of_port hea⟩)
      ⟨B.source, le_rfl, X, lookup, meetsSegB_of_port hea⟩ ⟨k, hk.le, Y, hY, meetsY⟩

/-- **No source link is read at two link nodes** (`LinkReadOnceB`), on every
leaf of every per-leaf core and for every selection. -/
theorem linkReadOnceB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : LinkReadOnceB output leaf select := by
  intro n m B B' l hB hB' node node' reads reads'
  have same : B.source = B'.source := eq_of_readsAtB (laterMeetDeadB_outputMolecule output leaf)
    (readsAtB_of_linkNode output leaf select hB node reads)
    (readsAtB_of_linkNode output leaf select hB' node' reads')
  have member : B ∈ refinePlanB select (outputMolecule output.word leaf) :=
    List.mem_reverse.mp (List.mem_of_getElem? hB)
  have member' : B' ∈ refinePlanB select (outputMolecule output.word leaf) :=
    List.mem_reverse.mp (List.mem_of_getElem? hB')
  obtain ⟨X, lookup, inX⟩ := mem_refinePlanB select _ B member
  obtain ⟨X', lookup', inX'⟩ := mem_refinePlanB select _ B' member'
  rw [← same, lookup] at lookup'
  obtain rfl := Option.some.inj lookup'
  rw [← same] at inX'
  -- the component of a link node is a single atom
  have single : ∃ a, X.atoms = {a} := by
    rcases linkNode_shapeB output leaf select member node lookup with ⟨-, ⟨a, ha, -⟩⟩ |
        ⟨-, ⟨a, ha, -⟩⟩
    · exact ⟨a, ha⟩
    · exact ⟨a, ha⟩
  obtain ⟨a, hatoms⟩ := single
  have equal : B = B' := refineComponentB_eq_of_single hatoms inX inX'
  subst equal
  exact eq_of_getElem?_eq_of_nodup (List.nodup_reverse.mpr (nodup_refinePlanB select _)) hB hB'

/-- **The canonical link assignment is valid**, with no hypothesis. -/
theorem canonicalLinkAssignmentB_valid_of_core (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) :
    LinkAssignmentValidB output leaf select (canonicalLinkAssignmentB output leaf select) :=
  canonicalLinkAssignmentB_valid output leaf select (linkReadOnceB output leaf select)

end ReadOnce

end

end Boltzmann.Estimates.Section92ActualLinkReadOnceB
