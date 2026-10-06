module

public import Boltzmann.Molecule.Section14FixedTopSpineFlat
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputVisibility
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# The sided spine of a recorded complete cutting (node B4)

Locked arXiv:2408.07818v3, Definition 8.3, Definition 8.11, Definition 8.16 and
Section 14.3 Point 5 (printed pp. 68--74, 176--177).

A complete cutting `tally` of a fixed-top molecule (started at `univ`) whose
every step carries the peel certificate `Section14FixedTopPeelStep` gives an
atom order (each step's piece in its certificate order) in which every atom
peels after the earlier ones. Peeling in reverse produces a sided spine on an
actual cut tree:

* `RawIncidence.edgeForm_eq_bond_iff_seesAtom`: a port carries a bond exactly
  when it sees another atom;
* `section14FixedTopPeelAt_freeOutput`: the certificate passes to a free output
  through the literal decoders (visibility is preserved,
  `p1218_actual_free_output_seesAtom_iff`);
* `spineOfList`: the sided spine of an atom list carrying the certificate, with
  `sidedSpineAtoms_spineOfList` (its peel order is the list) and
  `baseSmall_spineOfList`;
* `tallyAtoms`, `sidedSpine_of_tally`: the run is taken EXPLICITLY (the steps and
  certificate of the caller's tally), with `sidedSpineAtoms_sidedSpine_of_tally`
  and `baseSmall_sidedSpine_of_tally`.

No law and no estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

/-! ## Bonds and visibility -/

/-- A port carries a bond exactly when it sees another atom along its maximal
ov-segment. -/
theorem RawIncidence.edgeForm_eq_bond_iff_seesAtom {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (p : M.Port) :
    M.edgeForm (M.portEdge p) = .bond ↔ ∃ b : M.Atom, b ≠ M.portAtom p ∧ M.SeesAtom p b := by
  constructor
  · intro bond
    obtain ⟨q, edge, side⟩ := M.exists_other_port_of_bond path bond
    exact ⟨M.portAtom q, M.portAtom_ne_of_bond_ports acyclic bond edge side,
      M.seesAtom_of_bond_ports edge side⟩
  · rintro ⟨b, _, sees⟩
    exact M.edgeForm_eq_bond_of_seesAtom path sees

/-- In a molecule whose atoms other than `a` form `E`, a port of `a` sees `E`
exactly when it carries a bond. -/
theorem RawIncidence.section14SeesCut_univ_erase_iff {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (p : M.Port) :
    M.Section14SeesCut (Finset.univ.erase (M.portAtom p)) p ↔
      M.edgeForm (M.portEdge p) = .bond := by
  rw [M.edgeForm_eq_bond_iff_seesAtom path acyclic]
  constructor
  · rintro ⟨b, _, different, sees⟩
    exact ⟨b, different, sees⟩
  · rintro ⟨b, different, sees⟩
    exact ⟨b, Finset.mem_erase.mpr ⟨different, Finset.mem_univ b⟩, different, sees⟩

namespace Section14FixedTopCutStepLaw

open MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed

noncomputable section

/-! ## The certificate in the current molecule -/

/-- The certificate with all other atoms cut gives the peel condition of a
sided spine at the site. -/
theorem childless_of_peelAt {data : MoleculeData} (wf : data.WellFormed) {site : data.incidence.Atom}
    (bottoms : ∀ p : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.portSide p = .bottom →
        ¬ data.incidence.Section14SeesCut (Finset.univ.erase site) p) :
    Childless data site := by
  intro p atSite bond
  cases side : data.incidence.portSide p with
  | top => rfl
  | bottom =>
      exfalso
      apply bottoms p atSite side
      rw [← atSite]
      exact (data.incidence.section14SeesCut_univ_erase_iff wf.linePathWellFormed wf.parentAcyclic
        p).mpr bond

theorem parentless_of_peelAt {data : MoleculeData} (wf : data.WellFormed)
    {site : data.incidence.Atom}
    (tops : ∀ p : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.portSide p = .top →
        ¬ data.incidence.Section14SeesCut (Finset.univ.erase site) p) :
    Parentless data site := by
  intro p atSite bond
  cases side : data.incidence.portSide p with
  | bottom => rfl
  | top =>
      exfalso
      apply tops p atSite side
      rw [← atSite]
      exact (data.incidence.section14SeesCut_univ_erase_iff wf.linePathWellFormed wf.parentAcyclic
        p).mpr bond

/-- The O-site case of the certificate gives an O-site peel at a site with a
bottom bond. -/
theorem oSitePeel_of_peelAt {data : MoleculeData} (wf : data.WellFormed)
    {site : data.incidence.Atom} (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.Section14SeesCut (Finset.univ.erase site) q →
        data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (notChildless : ¬ Childless data site) : OSitePeel data site := by
  refine ⟨kind, ?_, fun p q atSite serial side bond => pins p q atSite serial side ?_⟩
  · by_contra none
    apply notChildless
    intro port atSite bond
    cases side : data.incidence.portSide port with
    | top => rfl
    | bottom => exact absurd ⟨port, atSite, side, bond⟩ none
  · have sameAtom : data.incidence.portAtom q = site := serial.1.symm.trans atSite
    rw [← sameAtom]
    exact (data.incidence.section14SeesCut_univ_erase_iff wf.linePathWellFormed wf.parentAcyclic
      q).mpr bond

/-! ## The certificate through a free output -/

section FreeOutput

variable (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)

local notation "F" => generalCutOutputData data wf A true
local notation "atoms" => generalCutOutputAtomEquiv data wf A true
local notation "ports" => generalCutOutputPortEquiv data wf A true

/-- Visibility of a set of free-output atoms reads the decoded set. -/
theorem section14SeesCut_freeOutput_iff (E : Finset (F).incidence.Atom) (p : (F).incidence.Port) :
    (F).incidence.Section14SeesCut E p ↔
      data.incidence.Section14SeesCut (E.image fun atom => ((atoms) atom).val) ((ports) p).val := by
  obtain ⟨_, owner, _, _, _⟩ := RawIncidence.p1218_actual_output_literal_decoders data wf A true
  have sees := RawIncidence.p1218_actual_free_output_seesAtom_iff data wf A
  constructor
  · rintro ⟨b, member, different, seen⟩
    refine ⟨((atoms) b).val, Finset.mem_image_of_mem _ member, ?_, (sees p b).mp seen⟩
    rw [owner]
    intro same
    exact different ((atoms).injective (Subtype.ext same))
  · rintro ⟨b, member, different, seen⟩
    obtain ⟨b', member', rfl⟩ := Finset.mem_image.mp member
    refine ⟨b', member', ?_, (sees p b').mpr seen⟩
    intro same
    apply different
    rw [owner, same]

/-- A free-output port carries a fixed end exactly when its decoded port does. -/
theorem freeOutput_fixed_iff (p : (F).incidence.Port) :
    (F).incidence.edgeForm ((F).incidence.portEdge p) = .nonemptyEnd .fixed ↔
      data.incidence.edgeForm (data.incidence.portEdge ((ports) p).val) = .nonemptyEnd .fixed := by
  have fixed := RawIncidence.p1218_actual_free_output_fixed_sdiff_iff data wf A ∅
    (Finset.empty_subset A) p
  have univF : (Finset.univ.filter fun a : (F).incidence.Atom => ((atoms) a).val ∉
      (∅ : Finset data.incidence.Atom)) = Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true, and_self]
  rw [univF, Finset.sdiff_empty, RawIncidence.portForm_univ, RawIncidence.portForm_univ] at fixed
  exact fixed

/-- **The certificate passes to a free output.** -/
theorem section14FixedTopPeelAt_freeOutput (E : Finset (F).incidence.Atom) (a : (F).incidence.Atom)
    (certificate : data.incidence.Section14FixedTopPeelAt
      (E.image fun atom => ((atoms) atom).val) ((atoms) a).val) :
    (F).incidence.Section14FixedTopPeelAt E a := by
  obtain ⟨kind, owner, _, sideMap, serialMap⟩ :=
    RawIncidence.p1218_actual_output_literal_decoders data wf A true
  have atA {p : (F).incidence.Port} (atSite : (F).incidence.portAtom p = a) :
      data.incidence.portAtom ((ports) p).val = ((atoms) a).val := by
    rw [owner, atSite]
  rcases certificate with bottoms | ⟨tops, noFixed⟩ | ⟨kindO, pins⟩
  · left
    intro p atSite side sees
    rw [section14SeesCut_freeOutput_iff] at sees
    exact bottoms _ (atA atSite) ((sideMap p).symm.trans side) sees
  · right
    left
    refine ⟨fun p atSite side sees => ?_, fun p atSite fixed => ?_⟩
    · rw [section14SeesCut_freeOutput_iff] at sees
      exact tops _ (atA atSite) ((sideMap p).symm.trans side) sees
    · exact noFixed _ (atA atSite) ((freeOutput_fixed_iff data wf A p).mp fixed)
  · right
    right
    refine ⟨(kind a).trans kindO, fun p q atSite serial side sees fixed => ?_⟩
    rw [section14SeesCut_freeOutput_iff] at sees
    exact pins _ _ (atA atSite) ((serialMap p q).mp serial) ((sideMap q).symm.trans side) sees
      ((freeOutput_fixed_iff data wf A p).mp fixed)

end FreeOutput

/-! ## The sided spine of an ordered atom list -/

/-- The atoms of the free output after peeling the last atom, in the same
order. -/
def restAtomEquiv {n : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (e : Fin (n + 2) ≃ data.incidence.Atom) :
    Fin (n + 1) ≃ (generalCutOutputData data wf (Finset.univ.erase (e (Fin.last (n + 1)))) true).incidence.Atom :=
  Equiv.ofBijective
    (fun i => (generalCutOutputAtomEquiv data wf (Finset.univ.erase (e (Fin.last (n + 1)))) true).symm
      ⟨e i.castSucc, decide_eq_true (Finset.mem_erase.mpr
        ⟨e.injective.ne (Fin.castSucc_lt_last i).ne, Finset.mem_univ _⟩)⟩)
    ⟨fun i j same => by
        have read := congrArg (fun x => ((generalCutOutputAtomEquiv data wf
          (Finset.univ.erase (e (Fin.last (n + 1)))) true) x).val) same
        simp only [Equiv.apply_symm_apply] at read
        exact Fin.castSucc_injective _ (e.injective read),
      fun atom => by
        let b := generalCutOutputAtomEquiv data wf (Finset.univ.erase (e (Fin.last (n + 1)))) true atom
        have member : b.val ∈ Finset.univ.erase (e (Fin.last (n + 1))) := of_decide_eq_true b.property
        have notLast : e.symm b.val ≠ Fin.last (n + 1) := by
          intro equal
          exact (Finset.mem_erase.mp member).1 ((e.apply_symm_apply _).symm.trans (congrArg e equal))
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr notLast
        refine ⟨i, ?_⟩
        apply (generalCutOutputAtomEquiv data wf (Finset.univ.erase (e (Fin.last (n + 1)))) true).injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        change e i.castSucc = b.val
        rw [hi, Equiv.apply_symm_apply]⟩

theorem restAtomEquiv_val {n : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (e : Fin (n + 2) ≃ data.incidence.Atom) (i : Fin (n + 1)) :
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase (e (Fin.last (n + 1)))) true
      (restAtomEquiv data wf e i)).val = e i.castSucc := by
  simp only [restAtomEquiv, Equiv.ofBijective_apply, Equiv.apply_symm_apply]

/-- The atoms before the last one are all the other atoms. -/
theorem image_lt_last {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (e : Fin (n + 1) ≃ α) :
    (Finset.univ.filter fun j : Fin (n + 1) => j < Fin.last n).image e =
      Finset.univ.erase (e (Fin.last n)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    and_true]
  constructor
  · rintro ⟨j, lt, rfl⟩
    exact e.injective.ne lt.ne
  · intro different
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    apply lt_of_le_of_ne (Fin.le_last _)
    intro equal
    exact different ((e.apply_symm_apply _).symm.trans (congrArg e equal))

/-- The earlier atoms of the free output decode to the earlier atoms. -/
theorem image_restAtomEquiv {n : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (e : Fin (n + 2) ≃ data.incidence.Atom) (i : Fin (n + 1)) :
    ((Finset.univ.filter fun j : Fin (n + 1) => j < i).image (restAtomEquiv data wf e)).image
        (fun atom => (generalCutOutputAtomEquiv data wf (Finset.univ.erase (e (Fin.last (n + 1)))) true
          atom).val) =
      (Finset.univ.filter fun j : Fin (n + 2) => j < i.castSucc).image e := by
  rw [Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    restAtomEquiv_val]
  constructor
  · rintro ⟨j, lt, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr lt, rfl⟩
  · rintro ⟨j, lt, rfl⟩
    have notLast : j ≠ Fin.last (n + 1) := (lt_of_lt_of_le lt (Fin.le_last _)).ne
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr notLast
    exact ⟨k, Fin.castSucc_lt_castSucc_iff.mp lt, rfl⟩

/-- The certificate of an ordered atom list. -/
def OrderedPeelCertificate {n : ℕ} (data : MoleculeData) (e : Fin n ≃ data.incidence.Atom) : Prop :=
  ∀ i : Fin n, data.incidence.Section14FixedTopPeelAt
    ((Finset.univ.filter fun j : Fin n => j < i).image e) (e i)

theorem restCertificate {n : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (e : Fin (n + 2) ≃ data.incidence.Atom) (certificate : OrderedPeelCertificate data e) :
    OrderedPeelCertificate
      (generalCutOutputData data wf (Finset.univ.erase (e (Fin.last (n + 1)))) true)
      (restAtomEquiv data wf e) := by
  intro i
  apply section14FixedTopPeelAt_freeOutput data wf
  rw [image_restAtomEquiv, restAtomEquiv_val]
  exact certificate i.castSucc

theorem lastCertificate {n : ℕ} (data : MoleculeData) (e : Fin (n + 2) ≃ data.incidence.Atom)
    (certificate : OrderedPeelCertificate data e) :
    data.incidence.Section14FixedTopPeelAt (Finset.univ.erase (e (Fin.last (n + 1))))
      (e (Fin.last (n + 1))) := by
  have last := certificate (Fin.last (n + 1))
  have equal : (Finset.univ.filter fun j : Fin (n + 2) => j < Fin.last (n + 1)).image e =
      Finset.univ.erase (e (Fin.last (n + 1))) := image_lt_last e
  convert last using 2
  exact equal.symm

/-- **One peel**, dispatched by the certificate with all other atoms cut: a
childless site is a top peel, a parentless site without fixed end a bottom
peel, and otherwise the certificate makes it an O-site peel. -/
def peelSpine {data : MoleculeData} (wf : data.WellFormed) (site : data.incidence.Atom)
    (peel : data.incidence.Section14FixedTopPeelAt (Finset.univ.erase site) site)
    (free : CutTree (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
    (next : SidedSpine free) :
    SidedSpine (CutTree.cut (data := data) (wellFormed := wf) (Finset.univ.erase site) free
      (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))) :=
  if childless : Childless data site then .peelTop site childless free next
  else if bottom : Parentless data site ∧ NoFixedAt data site then
    .peelBottom site bottom.1 bottom.2 free next
  else .peelO site (by
      rcases peel with bottoms | ⟨tops, noFixed⟩ | ⟨kind, pins⟩
      · exact absurd (childless_of_peelAt wf bottoms) childless
      · exact absurd ⟨parentless_of_peelAt wf tops, noFixed⟩ bottom
      · exact oSitePeel_of_peelAt wf kind pins childless) free next

/-- **The sided spine of an ordered atom list carrying the certificate**: the
last atom is peeled first, and the free output continues with the remaining
atoms in the same order. -/
def spineOfEquiv : (n : ℕ) → (data : MoleculeData) → (wf : data.WellFormed) →
    (e : Fin n ≃ data.incidence.Atom) → OrderedPeelCertificate data e →
    Σ tree : CutTree data wf, SidedSpine tree
  | 0, data, w, _, _ => ⟨.leaf data w, .leaf data w⟩
  | 1, data, w, _, _ => ⟨.leaf data w, .leaf data w⟩
  | n + 2, data, w, e, certificate =>
      let sub := spineOfEquiv (n + 1)
        (generalCutOutputData data w (Finset.univ.erase (e (Fin.last (n + 1)))) true)
        (generalCutOutputData_wellFormed data w (Finset.univ.erase (e (Fin.last (n + 1)))) true)
        (restAtomEquiv data w e) (restCertificate data w e certificate)
      ⟨_, peelSpine w (e (Fin.last (n + 1))) (lastCertificate data e certificate) sub.1 sub.2⟩

theorem sidedSpineAtoms_peelSpine {data : MoleculeData} (wf : data.WellFormed) (site : data.incidence.Atom)
    (peel : data.incidence.Section14FixedTopPeelAt (Finset.univ.erase site) site)
    (free : CutTree (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
    (next : SidedSpine free) :
    sidedSpineAtoms (peelSpine wf site peel free next) =
      (sidedSpineAtoms next).map (fun atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++ [site] := by
  unfold peelSpine
  split_ifs <;> rfl

theorem baseSmall_peelSpine {data : MoleculeData} (wf : data.WellFormed) (site : data.incidence.Atom)
    (peel : data.incidence.Section14FixedTopPeelAt (Finset.univ.erase site) site)
    (free : CutTree (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
    (next : SidedSpine free) (small : next.BaseSmall) :
    (peelSpine wf site peel free next).BaseSmall := by
  unfold peelSpine
  split_ifs <;> exact small

/-- The peel order of the constructed spine is the given order. -/
theorem sidedSpineAtoms_spineOfEquiv : ∀ (n : ℕ) (data : MoleculeData) (wf : data.WellFormed)
    (e : Fin n ≃ data.incidence.Atom) (certificate : OrderedPeelCertificate data e),
    sidedSpineAtoms (spineOfEquiv n data wf e certificate).2 = List.ofFn e
  | 0, data, w, e, _ => by
      change (Finset.univ : Finset data.incidence.Atom).toList = List.ofFn e
      have empty : (Finset.univ : Finset data.incidence.Atom) = ∅ := by
        ext x
        exact absurd (e.symm x).isLt (Nat.not_lt_zero _)
      rw [empty, Finset.toList_empty, List.ofFn_zero]
  | 1, data, w, e, _ => by
      change (Finset.univ : Finset data.incidence.Atom).toList = List.ofFn e
      have single : (Finset.univ : Finset data.incidence.Atom) = {e 0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact (e.apply_symm_apply x).symm.trans (congrArg e (Subsingleton.elim (e.symm x) 0))
      rw [single, Finset.toList_singleton, List.ofFn_succ, List.ofFn_zero]
  | n + 2, data, w, e, certificate => by
      change sidedSpineAtoms (peelSpine w (e (Fin.last (n + 1))) (lastCertificate data e certificate)
        (spineOfEquiv (n + 1) _ _ (restAtomEquiv data w e) (restCertificate data w e certificate)).1
        (spineOfEquiv (n + 1) _ _ (restAtomEquiv data w e) (restCertificate data w e certificate)).2) = _
      rw [sidedSpineAtoms_peelSpine, sidedSpineAtoms_spineOfEquiv (n + 1), List.map_ofFn,
        List.ofFn_succ' e, List.concat_eq_append]
      congr 1
      congr 1
      funext i
      exact restAtomEquiv_val data w e i

/-- The innermost free molecule of the constructed spine has at most one atom. -/
theorem baseSmall_spineOfEquiv : ∀ (n : ℕ) (data : MoleculeData) (wf : data.WellFormed)
    (e : Fin n ≃ data.incidence.Atom) (certificate : OrderedPeelCertificate data e),
    (spineOfEquiv n data wf e certificate).2.BaseSmall
  | 0, data, w, e, _ => by
      change data.incidence.atomCount ≤ 1
      have card := Fintype.card_congr e
      have count : Fintype.card data.incidence.Atom = data.incidence.atomCount := Identity.card
      rw [Fintype.card_fin] at card
      omega
  | 1, data, w, e, _ => by
      change data.incidence.atomCount ≤ 1
      have card := Fintype.card_congr e
      have count : Fintype.card data.incidence.Atom = data.incidence.atomCount := Identity.card
      rw [Fintype.card_fin] at card
      omega
  | n + 2, data, w, e, certificate =>
      baseSmall_peelSpine w (e (Fin.last (n + 1))) (lastCertificate data e certificate) _ _
        (baseSmall_spineOfEquiv (n + 1) _ _ (restAtomEquiv data w e) (restCertificate data w e certificate))

/-! ## The atom order of a recorded complete cutting -/

/-- **The peel order of one recorded step**: a certified pair in its
certificate order (`first`, then `second`), any other piece as its literal list
(a singleton `{a}` gives `[a]`). -/
def stepAtoms (M : RawIncidence) (S A : Finset M.Atom) : List M.Atom :=
  if h : ∃ first second : M.Atom, first ≠ second ∧ A = {first, second} ∧
      M.Section14FixedTopPeelAt (Finset.univ \ S) first ∧
      M.Section14FixedTopPeelAt (insert first (Finset.univ \ S)) second then
    [Classical.choose h, Classical.choose (Classical.choose_spec h)]
  else A.toList

/-- A certified step lists its piece without repetition, every atom peeling
after the atoms cut before the step and the earlier atoms of the step. -/
theorem stepAtoms_spec (M : RawIncidence) {S A : Finset M.Atom}
    (certificate : M.Section14FixedTopPeelStep S A) :
    (stepAtoms M S A).Nodup ∧ (stepAtoms M S A).toFinset = A ∧
      ∀ (k : ℕ) (hk : k < (stepAtoms M S A).length),
        M.Section14FixedTopPeelAt ((Finset.univ \ S) ∪ ((stepAtoms M S A).take k).toFinset)
          ((stepAtoms M S A)[k]) := by
  unfold stepAtoms
  split_ifs with h
  · obtain ⟨different, pair, first, second⟩ := Classical.choose_spec (Classical.choose_spec h)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true] using different
    · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      exact pair.symm
    · intro k hk
      match k, hk with
      | 0, _ =>
          simpa only [List.take_zero, List.toFinset_nil, Finset.union_empty,
            List.getElem_cons_zero] using first
      | 1, _ =>
          have equal : (Finset.univ \ S) ∪
              ([Classical.choose h, Classical.choose (Classical.choose_spec h)].take 1).toFinset =
              insert (Classical.choose h) (Finset.univ \ S) := by
            ext x
            simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
            tauto
          rw [equal]
          exact second
  · rcases certificate with ⟨a, single, cert⟩ | pairCertificate
    · subst single
      rw [Finset.toList_singleton]
      refine ⟨List.nodup_singleton a, by simp only [List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq], ?_⟩
      intro k hk
      match k, hk with
      | 0, _ =>
          simpa only [List.take_zero, List.toFinset_nil, Finset.union_empty,
            List.getElem_cons_zero] using cert
    · exact absurd pairCertificate h

/-- **The peel order of a recorded cutting**: the steps' orders, concatenated. -/
def tallyAtoms (M : RawIncidence) (steps : List (Finset M.Atom × Finset M.Atom)) : List M.Atom :=
  steps.flatMap fun sa => stepAtoms M sa.1 sa.2

/-- The peel order of a certified chain of steps from `T`: no repetition, only
atoms of `T`, every atom of `T` removed by the steps, and the certificate at
every position (with the atoms outside `T` already cut). -/
theorem tallyAtoms_spec (M : RawIncidence) : ∀ (steps : List (Finset M.Atom × Finset M.Atom))
    (T : Finset M.Atom),
    steps.IsChain (fun s t => t.1 = s.1 \ s.2) → (∀ sa ∈ steps.head?, sa.1 = T) →
    (∀ sa ∈ steps, sa.2 ⊆ sa.1) → (∀ sa ∈ steps, M.Section14FixedTopPeelStep sa.1 sa.2) →
    (tallyAtoms M steps).Nodup ∧ (∀ x ∈ tallyAtoms M steps, x ∈ T) ∧
      (∀ x ∈ T, x ∉ M.proposition1217Remaining T steps → x ∈ tallyAtoms M steps) ∧
      ∀ (i : ℕ) (hi : i < (tallyAtoms M steps).length),
        M.Section14FixedTopPeelAt ((Finset.univ \ T) ∪ ((tallyAtoms M steps).take i).toFinset)
          ((tallyAtoms M steps)[i])
  | [], T, _, _, _, _ => by
      refine ⟨List.nodup_nil, fun x member => absurd member (List.not_mem_nil), fun x member gone =>
        absurd member gone, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | sa :: rest, T, chain, head, subset, certificate => by
      have start : sa.1 = T := head sa (by simp only [List.head?_cons, Option.mem_def])
      have split := List.isChain_cons.mp chain
      have tail := tallyAtoms_spec M rest (sa.1 \ sa.2) split.2
        (fun sb member => split.1 sb member)
        (fun sb member => subset sb (List.mem_cons_of_mem _ member))
        (fun sb member => certificate sb (List.mem_cons_of_mem _ member))
      obtain ⟨tailNodup, tailInside, tailComplete, tailCertificate⟩ := tail
      obtain ⟨stepNodup, stepFinset, stepCertificate⟩ :=
        stepAtoms_spec M (certificate sa List.mem_cons_self)
      have unfold : tallyAtoms M (sa :: rest) = stepAtoms M sa.1 sa.2 ++ tallyAtoms M rest := by
        simp only [tallyAtoms, List.flatMap_cons]
      have inPiece : ∀ x ∈ stepAtoms M sa.1 sa.2, x ∈ sa.2 := fun x member => by
        rw [← stepFinset]
        exact List.mem_toFinset.mpr member
      rw [unfold]
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply List.nodup_append.mpr
        refine ⟨stepNodup, tailNodup, fun x first y second same => ?_⟩
        subst same
        exact (Finset.mem_sdiff.mp (tailInside x second)).2 (inPiece x first)
      · intro x member
        rcases List.mem_append.mp member with first | second
        · rw [← start]
          exact subset sa List.mem_cons_self (inPiece x first)
        · rw [← start]
          exact (Finset.mem_sdiff.mp (tailInside x second)).1
      · intro x member gone
        by_cases piece : x ∈ sa.2
        · apply List.mem_append_left
          rw [← List.mem_toFinset, stepFinset]
          exact piece
        · apply List.mem_append_right
          apply tailComplete x (Finset.mem_sdiff.mpr ⟨start ▸ member, piece⟩)
          intro remaining
          apply gone
          change x ∈ (sa :: rest).foldl (fun S sb => S \ sb.2) T
          rw [List.foldl_cons, ← start]
          exact remaining
      · intro i hi
        by_cases early : i < (stepAtoms M sa.1 sa.2).length
        · rw [List.take_append_of_le_length early.le, List.getElem_append_left early, ← start]
          exact stepCertificate i early
        · have late : (stepAtoms M sa.1 sa.2).length ≤ i := Nat.le_of_not_lt early
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le late
          have bound : j < (tallyAtoms M rest).length := by
            rw [List.length_append] at hi
            omega
          rw [List.take_append, List.take_of_length_le (by omega),
            List.getElem_append_right late]
          simp only [Nat.add_sub_cancel_left]
          have tailAt := tailCertificate j bound
          have equal : (Finset.univ \ T) ∪ (stepAtoms M sa.1 sa.2 ++
              (tallyAtoms M rest).take j).toFinset =
              (Finset.univ \ (sa.1 \ sa.2)) ∪ ((tallyAtoms M rest).take j).toFinset := by
            have memStep : ∀ y, y ∈ stepAtoms M sa.1 sa.2 ↔ y ∈ sa.2 := fun y => by
              rw [← List.mem_toFinset, stepFinset]
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
              List.toFinset_append, List.mem_toFinset, memStep, ← start]
            tauto
          rw [equal]
          exact tailAt

/-- The earlier positions of a listed order are its prefix. -/
theorem image_get_lt {α : Type*} [DecidableEq α] (l : List α) (i : Fin l.length) :
    (Finset.univ.filter fun j : Fin l.length => j < i).image l.get = (l.take i).toFinset := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_take_iff_getElem, List.get_eq_getElem]
  constructor
  · rintro ⟨j, lt, rfl⟩
    exact ⟨j.val, lt_min (Fin.lt_def.mp lt) j.isLt, rfl⟩
  · rintro ⟨j, bound, rfl⟩
    exact ⟨⟨j, (lt_min_iff.mp bound).2⟩, Fin.lt_def.mpr (lt_min_iff.mp bound).1, rfl⟩

section Tally

variable {data : MoleculeData} (tally : data.incidence.proposition1217Tally)
  (start : tally.start = Finset.univ)
  (peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2)

include start peel in
/-- The peel order of a certified complete cutting started at `univ`: no
repetition, every atom, the certificate at every position. -/
theorem tallyAtoms_complete_spec :
    (tallyAtoms data.incidence tally.steps).Nodup ∧
      (∀ x, x ∈ tallyAtoms data.incidence tally.steps) ∧
      ∀ (i : ℕ) (hi : i < (tallyAtoms data.incidence tally.steps).length),
        data.incidence.Section14FixedTopPeelAt
          (((tallyAtoms data.incidence tally.steps).take i).toFinset)
          ((tallyAtoms data.incidence tally.steps)[i]) := by
  obtain ⟨nodup, _, complete, certificate⟩ := tallyAtoms_spec data.incidence tally.steps Finset.univ
    tally.chain (fun sa member => (tally.head sa member).trans start) tally.piece_subset peel
  refine ⟨nodup, fun x => complete x (Finset.mem_univ x) ?_, fun i hi => ?_⟩
  · have empty := tally.complete
    rw [start] at empty
    rw [empty]
    exact Finset.notMem_empty x
  · have at_i := certificate i hi
    rwa [Finset.sdiff_self, Finset.empty_union] at at_i

/-- The order of a certified complete cutting as an equivalence. -/
def tallyEquiv : Fin (tallyAtoms data.incidence tally.steps).length ≃ data.incidence.Atom :=
  List.Nodup.getEquivOfForallMemList _ (tallyAtoms_complete_spec tally start peel).1
    (tallyAtoms_complete_spec tally start peel).2.1

theorem tallyEquiv_certificate : OrderedPeelCertificate data (tallyEquiv tally start peel) := by
  intro i
  have certificate := (tallyAtoms_complete_spec tally start peel).2.2 i i.isLt
  have positions := image_get_lt (tallyAtoms data.incidence tally.steps) i
  change data.incidence.Section14FixedTopPeelAt
    ((Finset.univ.filter fun j => j < i).image (tallyAtoms data.incidence tally.steps).get)
    ((tallyAtoms data.incidence tally.steps).get i)
  rw [positions]
  exact certificate

/-- **The sided spine of a certified complete cutting** (Section 14.3 Point 5,
re-associated): the run is taken EXPLICITLY, as the caller's `tally` with its
start `univ` and its step certificates; no run is chosen inside. -/
def sidedSpine_of_tally (wf : data.WellFormed) : Σ tree : CutTree data wf, SidedSpine tree :=
  spineOfEquiv _ data wf (tallyEquiv tally start peel) (tallyEquiv_certificate tally start peel)

/-- The peel order of the spine is the tally's order: the steps in order, each
step's piece in its certificate order. -/
theorem sidedSpineAtoms_sidedSpine_of_tally (wf : data.WellFormed) :
    sidedSpineAtoms (sidedSpine_of_tally tally start peel wf).2 = tallyAtoms data.incidence tally.steps := by
  unfold sidedSpine_of_tally
  rw [sidedSpineAtoms_spineOfEquiv]
  exact List.ofFn_get _

/-- The innermost free molecule of the spine has at most one atom. -/
theorem baseSmall_sidedSpine_of_tally (wf : data.WellFormed) :
    (sidedSpine_of_tally tally start peel wf).2.BaseSmall :=
  baseSmall_spineOfEquiv _ _ _ _ _

end Tally

end

end Section14FixedTopCutStepLaw

end Boltzmann.Molecule
