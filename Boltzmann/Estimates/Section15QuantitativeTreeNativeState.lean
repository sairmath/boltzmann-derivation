module

public import Boltzmann.Molecule.Cutting.Section15NativeCutOrder
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph
public import Boltzmann.Molecule.Cutting.ToyCutLayerPortBounds
public import Boltzmann.Molecule.Cutting.ToyCutOperationReader
public import Boltzmann.Molecule.Cutting.ToyCutOperationCarriers
public import Boltzmann.Molecule.Cutting.ToyFreePieceForms
public import Boltzmann.Molecule.Cutting.Prop122Three

/-!
# Section 15 trees: native cut outputs are piece states of their source

Source: arXiv:2408.07818v3, Definition 8.3 and Remark 8.6 (printed pages
68--70), Definition 8.16 (printed page 74), and Proposition 15.1 (printed page
177), whose cutting sequence acts on a molecule of C-atoms only.

Proposition 15.1 is formalized by native binary cut trees
(`Section15NativeCutTree`): every node is an actual standalone cut
(`toyCutOutput`) of the current output, the free side first.  This module
reads every node of such a tree on its native source `N` (a well-formed
C-molecule) as a piece state `(S, B)` of Definition 8.3: `B` is the set of
source atoms of the node, `S ⊇ B` the source atoms not yet cut away on the
fixed side.  `NativeRealizes N d S B O` records that the output `O`

* decodes its atoms and ports injectively onto `B` and the ports of `B`,
  preserving incidence, sides, kinds, layers and the sharing of edges;
* carries at every port exactly the piece form `N.piecePortForm S B` of the
  decoded source port (the form of Definition 8.3 on the source itself);
* reads, through its reader, the phase of the decoded port's source edge and
  the time of the decoded source atom.

The root realizes `(univ, univ)`; a native cut of `A` turns a realization of
`(S, B)` into realizations of `(S, A')` (free side) and `(S \ A', B \ A')`
(fixed side), `A'` the decoded `A`.  `realizedLeaves` carries the
realizations to the leaves, in the leaf order of the tree.

The basic fact used is the piece form of Definition 8.3 in a C-molecule, read
on the ports of one edge (`cMolecule_piecePortForm`).

Nonclaims: no legacy component, word, classification or count is touched
here; nothing about Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## Ports and piece forms in a C-molecule -/

section CMolecule

variable {M : RawIncidence}

/-- Of three ports of one edge two coincide: an edge has at most one port on
each side. -/
theorem ports_of_edge_eq (hpath : M.LinePathWellFormed) {p q r : M.Port}
    (hq : M.portEdge q = M.portEdge p) (hr : M.portEdge r = M.portEdge p) :
    q = p ∨ r = p ∨ q = r := by
  cases hps : M.portSide p <;> cases hqs : M.portSide q <;> cases hrs : M.portSide r
  all_goals first
    | exact Or.inl (M.eq_of_portEdge_eq_of_portSide_eq hpath hq (hqs.trans hps.symm))
    | exact Or.inr (Or.inl (M.eq_of_portEdge_eq_of_portSide_eq hpath hr (hrs.trans hps.symm)))
    | exact Or.inr (Or.inr (M.eq_of_portEdge_eq_of_portSide_eq hpath (hq.trans hr.symm)
        (hqs.trans hrs.symm)))

/-- In a C-molecule a port sees exactly the atoms of the other ports of its
edge; they sit on the opposite side. -/
theorem cMolecule_seesAtom_iff (hC : M.IsCMolecule) (p : M.Port) (t : M.Atom) :
    M.SeesAtom p t ↔
      ∃ r : M.Port, M.portEdge r = M.portEdge p ∧ M.portSide r ≠ M.portSide p ∧
        M.portAtom r = t := by
  constructor
  · rintro (⟨hside, low, hlow, hchain⟩ | ⟨hside, high, hhigh, hchain⟩)
    · have hEq := M.toy_oSerialChain_eq hC hchain
      subst hEq
      obtain ⟨r, hra, hrs, hre⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hlow
      refine ⟨r, hre, ?_, hra⟩
      rw [hrs, hside]
      exact fun h => Side.noConfusion h
    · have hEq := M.toy_oSerialChain_eq hC hchain
      subst hEq
      obtain ⟨r, hra, hrs, hre⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hhigh
      refine ⟨r, hre, ?_, hra⟩
      rw [hrs, hside]
      exact fun h => Side.noConfusion h
  · rintro ⟨r, hre, hrs, hra⟩
    cases hps : M.portSide p with
    | bottom =>
        have hrtop : M.portSide r = .top := by
          cases hr : M.portSide r with
          | top => rfl
          | bottom => exact absurd (hr.trans hps.symm) hrs
        exact Or.inl ⟨hps, M.portEdge p,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hra, hrtop, hre⟩, Relation.ReflTransGen.refl⟩
    | top =>
        have hrbottom : M.portSide r = .bottom := by
          cases hr : M.portSide r with
          | bottom => rfl
          | top => exact absurd (hr.trans hps.symm) hrs
        exact Or.inr ⟨hps, M.portEdge p,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hra, hrbottom, hre⟩, Relation.ReflTransGen.refl⟩

/-- **Definition 8.3 in a C-molecule, read on the ports of one edge**, for any
incidence whose edges carry at most two ports.  A port of an atom of `B`
carries a fixed end when some port of its edge has left `S`, the original form
when every port of its edge lies in `B`, and a free end otherwise. -/
theorem cMolecule_piecePortForm_of_ports (hC : M.IsCMolecule)
    (hports : ∀ {p q r : M.Port}, M.portEdge q = M.portEdge p → M.portEdge r = M.portEdge p →
      q = p ∨ r = p ∨ q = r)
    (S B : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ B) :
    M.piecePortForm S B p =
      if ∃ r : M.Port, M.portEdge r = M.portEdge p ∧ M.portAtom r ∉ S then .nonemptyEnd .fixed
      else if ∀ r : M.Port, M.portEdge r = M.portEdge p → M.portAtom r ∈ B then
        M.edgeForm (M.portEdge p)
      else .nonemptyEnd .free := by
  have intact : ∀ X : Finset M.Atom, M.SegmentIntact X (M.portEdge p) ↔
      ∀ r : M.Port, M.portEdge r = M.portEdge p → M.portAtom r ∈ X :=
    fun X => M.toy_segmentIntact_iff_ports hC X (M.portEdge p)
  by_cases hS : ∃ r : M.Port, M.portEdge r = M.portEdge p ∧ M.portAtom r ∉ S
  · rw [ite_eq_left hS]
    have hbroken : ¬ M.SegmentIntact S (M.portEdge p) := by
      rw [intact]
      obtain ⟨r, hr, hrS⟩ := hS
      exact fun h => hrS (h r hr)
    rw [M.piecePortForm_of_broken hbroken, M.portForm_of_broken_cAtom hbroken (hC _)]
  · rw [ite_eq_right hS]
    have hintS : M.SegmentIntact S (M.portEdge p) := by
      rw [intact]
      intro r hr
      by_contra hrS
      exact hS ⟨r, hr, hrS⟩
    by_cases hB : ∀ r : M.Port, M.portEdge r = M.portEdge p → M.portAtom r ∈ B
    · rw [ite_eq_left hB, M.piecePortForm_of_inside hintS ((intact B).mpr hB)]
    · rw [ite_eq_right hB]
      have hnot : ¬ M.SegmentIntact B (M.portEdge p) := fun h => hB ((intact B).mp h)
      apply M.piecePortForm_eq_free hintS hnot
      rintro ⟨t, htB, _, hsees⟩
      obtain ⟨r, hr, hrs, rfl⟩ := (cMolecule_seesAtom_iff hC p _).mp hsees
      apply hB
      intro r' hr'
      rcases hports hr hr' with h | h | h
      · exact absurd (h ▸ rfl) hrs
      · exact h ▸ hp
      · exact h ▸ htB

/-- **Definition 8.3 in a C-molecule, read on the ports of one edge.** -/
theorem cMolecule_piecePortForm (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S B : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ B) :
    M.piecePortForm S B p =
      if ∃ r : M.Port, M.portEdge r = M.portEdge p ∧ M.portAtom r ∉ S then .nonemptyEnd .fixed
      else if ∀ r : M.Port, M.portEdge r = M.portEdge p → M.portAtom r ∈ B then
        M.edgeForm (M.portEdge p)
      else .nonemptyEnd .free :=
  cMolecule_piecePortForm_of_ports hC (fun hq hr => ports_of_edge_eq hpath hq hr) S B hp

end CMolecule

/-! ## Native outputs realizing piece states -/

/-- **A native output realizes the piece state `(S, B)` of its source `N`.**
Atoms and ports decode injectively onto `B` and the ports of `B`; decoding
preserves incidence, sides, kinds, layer values and the sharing of edges;
every port carries the piece form `N.piecePortForm S B` of its decoded port;
and the reader copies the decoded edge phase and atom time. -/
structure NativeRealizes (N : MoleculeData) (d : ℕ) (S B : Finset N.incidence.Atom)
    (O : ToyCutReadOutput N.incidence d) where
  wellFormed : O.1.WellFormed
  subset : B ⊆ S
  atomOf : O.1.incidence.Atom → N.incidence.Atom
  atomOf_injective : Function.Injective atomOf
  atomOf_mem : ∀ a, atomOf a ∈ B
  atomOf_surjOn : ∀ x ∈ B, ∃ a, atomOf a = x
  portOf : O.1.incidence.Port → N.incidence.Port
  portOf_injective : Function.Injective portOf
  portOf_surjOn : ∀ p : N.incidence.Port, N.incidence.portAtom p ∈ B → ∃ q, portOf q = p
  portAtom_eq : ∀ q, atomOf (O.1.incidence.portAtom q) = N.incidence.portAtom (portOf q)
  portSide_eq : ∀ q, O.1.incidence.portSide q = N.incidence.portSide (portOf q)
  portEdge_eq_iff : ∀ q q', O.1.incidence.portEdge q = O.1.incidence.portEdge q' ↔
    N.incidence.portEdge (portOf q) = N.incidence.portEdge (portOf q')
  atomKind_eq : ∀ a, O.1.incidence.atomKind a = N.incidence.atomKind (atomOf a)
  atomLayer_eq : ∀ a, (O.1.layers.atomLayer a).1 = (N.layers.atomLayer (atomOf a)).1
  form_eq : ∀ q, O.1.incidence.edgeForm (O.1.incidence.portEdge q) =
    N.incidence.piecePortForm S B (portOf q)
  phase_eq : ∀ z q, (O.2 z).1 (O.1.incidence.portEdge q) = z.1 (N.incidence.portEdge (portOf q))
  time_eq : ∀ z a, (O.2 z).2 a = z.2 (atomOf a)

namespace NativeRealizes

/-- The source itself, with the identity reader, realizes `(univ, univ)`. -/
def root (N : MoleculeData) (wf : N.WellFormed) (d : ℕ) :
    NativeRealizes N d Finset.univ Finset.univ ⟨N, id⟩ where
  wellFormed := wf
  subset := Finset.Subset.refl _
  atomOf := id
  atomOf_injective := Function.injective_id
  atomOf_mem _ := Finset.mem_univ _
  atomOf_surjOn x _ := ⟨x, rfl⟩
  portOf := id
  portOf_injective := Function.injective_id
  portOf_surjOn p _ := ⟨p, rfl⟩
  portAtom_eq _ := rfl
  portSide_eq _ := rfl
  portEdge_eq_iff _ _ := Iff.rfl
  atomKind_eq _ := rfl
  atomLayer_eq _ := rfl
  form_eq _ := (N.incidence.piecePortForm_of_inside (N.incidence.segmentIntact_univ _)
    (N.incidence.segmentIntact_univ _)).symm
  phase_eq _ _ := rfl
  time_eq _ _ := rfl

variable {N : MoleculeData} {d : ℕ} {S B : Finset N.incidence.Atom}
  {O : ToyCutReadOutput N.incidence d} (R : NativeRealizes N d S B O)

theorem portOf_mem (q : O.1.incidence.Port) : N.incidence.portAtom (R.portOf q) ∈ B := by
  rw [← R.portAtom_eq]
  exact R.atomOf_mem _

/-- The ports sharing an output edge are exactly the decoded ports of `B`
sharing the source edge. -/
theorem exists_port_iff (q : O.1.incidence.Port) (P : N.incidence.Atom → Prop) :
    (∃ r, O.1.incidence.portEdge r = O.1.incidence.portEdge q ∧
        P (R.atomOf (O.1.incidence.portAtom r))) ↔
      ∃ r : N.incidence.Port, N.incidence.portEdge r = N.incidence.portEdge (R.portOf q) ∧
        N.incidence.portAtom r ∈ B ∧ P (N.incidence.portAtom r) := by
  constructor
  · rintro ⟨r, hr, hP⟩
    refine ⟨R.portOf r, (R.portEdge_eq_iff r q).mp hr, R.portOf_mem r, ?_⟩
    rwa [← R.portAtom_eq]
  · rintro ⟨r, hr, hrB, hP⟩
    obtain ⟨r', rfl⟩ := R.portOf_surjOn r hrB
    exact ⟨r', (R.portEdge_eq_iff r' q).mpr hr, by rwa [R.portAtom_eq]⟩

/-- The source atoms of a set of output atoms. -/
def decodeSet (A : Finset O.1.incidence.Atom) : Finset N.incidence.Atom :=
  A.image R.atomOf

theorem mem_decodeSet_iff (A : Finset O.1.incidence.Atom) (a : O.1.incidence.Atom) :
    R.atomOf a ∈ R.decodeSet A ↔ a ∈ A := by
  unfold decodeSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [R.atomOf_injective hba] at hb
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem decodeSet_subset (A : Finset O.1.incidence.Atom) : R.decodeSet A ⊆ B := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact R.atomOf_mem a

/-- A port of a decoded atom is the decoding of a port of that atom. -/
theorem exists_portOf_of_mem (p : N.incidence.Port) (hp : N.incidence.portAtom p ∈ B) :
    ∃ q, R.portOf q = p ∧ R.atomOf (O.1.incidence.portAtom q) = N.incidence.portAtom p := by
  obtain ⟨q, rfl⟩ := R.portOf_surjOn p hp
  exact ⟨q, rfl, R.portAtom_eq q⟩

/-- **The free side of a native cut** of `A` realizes `(S, A')`. -/
def cutFree (hN : N.WellFormed) (hC : N.IsCMolecule) (wf : O.1.WellFormed)
    (A : Finset O.1.incidence.Atom) :
    NativeRealizes N d S (R.decodeSet A)
      ⟨O.1.toyCutOutput wf A true, O.1.toyCutOutputReader wf A true d ∘ O.2⟩ where
  wellFormed := O.1.toyCutOutput_wellFormed wf A true
  subset := (R.decodeSet_subset A).trans R.subset
  atomOf a := R.atomOf (O.1.toyCutOutputAtoms wf A true a).1
  atomOf_injective := R.atomOf_injective.comp
    (Subtype.val_injective.comp (O.1.toyCutOutputAtoms wf A true).injective)
  atomOf_mem a := (R.mem_decodeSet_iff A _).mpr
    (of_decide_eq_true (O.1.toyCutOutputAtoms wf A true a).2)
  atomOf_surjOn x hx := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨(O.1.toyCutOutputAtoms wf A true).symm ⟨a, decide_eq_true ha⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
  portOf q := R.portOf (O.1.toyCutOutputPorts wf A true q).1
  portOf_injective := R.portOf_injective.comp
    (Subtype.val_injective.comp (O.1.toyCutOutputPorts wf A true).injective)
  portOf_surjOn p hp := by
    obtain ⟨q, hq, hqa⟩ := R.exists_portOf_of_mem p (R.decodeSet_subset A hp)
    have hqA : O.1.incidence.portAtom q ∈ A := by
      rw [← R.mem_decodeSet_iff A, hqa]
      exact hp
    refine ⟨(O.1.toyCutOutputPorts wf A true).symm ⟨q, decide_eq_true hqA⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hq
  portAtom_eq q := by
    have h := (O.1.toyCutOutput_port_incidence wf A true q).1
    change R.atomOf (O.1.toyCutOutputAtoms wf A true
      ((O.1.toyCutOutput wf A true).incidence.portAtom q)).1 = _
    rw [h, R.portAtom_eq]
  portSide_eq q := by
    rw [(O.1.toyCutOutput_port_incidence wf A true q).2.1, R.portSide_eq]
  portEdge_eq_iff q q' :=
    (O.1.toyCutOutput_portEdge_eq_iff wf A true q q').trans (R.portEdge_eq_iff _ _)
  atomKind_eq a := R.atomKind_eq (O.1.toyCutOutputAtoms wf A true a).1
  atomLayer_eq a := by
    rw [MoleculeData.toyCutOutput_atomLayer]
    exact R.atomLayer_eq _
  form_eq q := by
    let q₀ := (O.1.toyCutOutputPorts wf A true q).1
    have hq₀A : O.1.incidence.portAtom q₀ ∈ A :=
      of_decide_eq_true (O.1.toyCutOutputPorts wf A true q).2
    have hpA : N.incidence.portAtom (R.portOf q₀) ∈ R.decodeSet A := by
      rw [← R.portAtom_eq]
      exact (R.mem_decodeSet_iff A _).mpr hq₀A
    have hpB : N.incidence.portAtom (R.portOf q₀) ∈ B := R.decodeSet_subset A hpA
    change (O.1.toyCutOutput wf A true).incidence.edgeForm
        ((O.1.toyCutOutput wf A true).incidence.portEdge q) =
      N.incidence.piecePortForm S (R.decodeSet A) (R.portOf q₀)
    rw [O.1.toyCutOutput_port_edgeForm wf A true q, R.form_eq q₀,
      cMolecule_piecePortForm hN.linePathWellFormed hC S B hpB,
      cMolecule_piecePortForm hN.linePathWellFormed hC S (R.decodeSet A) hpA]
    simp only [ite_true]
    -- the crossing condition, read on the source ports of the edge
    have hcross : O.1.incidence.ToyCutCrosses A (O.1.incidence.portEdge q₀) ↔
        ∃ r : N.incidence.Port, N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) ∧
          N.incidence.portAtom r ∈ B ∧ N.incidence.portAtom r ∉ R.decodeSet A := by
      have h := R.exists_port_iff q₀ (fun x => x ∉ R.decodeSet A)
      constructor
      · rintro ⟨_, r, hr, hrA⟩
        exact h.mp ⟨r, hr, (R.mem_decodeSet_iff A _).not.mpr hrA⟩
      · intro hex
        obtain ⟨r, hr, hrA⟩ := h.mpr hex
        exact ⟨⟨q₀, rfl, hq₀A⟩, r, hr, (R.mem_decodeSet_iff A _).not.mp hrA⟩
    by_cases hc : O.1.incidence.ToyCutCrosses A (O.1.incidence.portEdge q₀)
    · rw [ite_eq_left hc]
      obtain ⟨r, hr, hrB, hrA⟩ := hcross.mp hc
      have hnotS : ¬ ∃ r' : N.incidence.Port,
          N.incidence.portEdge r' = N.incidence.portEdge (R.portOf q₀) ∧
            N.incidence.portAtom r' ∉ S := by
        rintro ⟨r', hr', hr'S⟩
        rcases ports_of_edge_eq hN.linePathWellFormed hr hr' with h | h | h
        · exact hrA (h ▸ hpA)
        · exact hr'S (h ▸ R.subset hpB)
        · exact hr'S (h ▸ R.subset hrB)
      have hnotA : ¬ ∀ r' : N.incidence.Port,
          N.incidence.portEdge r' = N.incidence.portEdge (R.portOf q₀) →
            N.incidence.portAtom r' ∈ R.decodeSet A := fun hall => hrA (hall r hr)
      rw [ite_eq_right hnotS, ite_eq_right hnotA]
    · rw [ite_eq_right hc]
      have hiff : (∀ r : N.incidence.Port,
            N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) →
              N.incidence.portAtom r ∈ B) ↔
          ∀ r : N.incidence.Port,
            N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) →
              N.incidence.portAtom r ∈ R.decodeSet A := by
        constructor
        · intro hall r hr
          by_contra hrA
          exact hc (hcross.mpr ⟨r, hr, hall r hr, hrA⟩)
        · intro hall r hr
          exact R.decodeSet_subset A (hall r hr)
      simp only [hiff]
  phase_eq z q := by
    change (O.1.toyCutOutputReader wf A true d (O.2 z)).1
        ((O.1.toyCutOutput wf A true).incidence.portEdge q) = _
    rw [(O.1.toyCutOutputReader_port wf A true d (O.2 z) q).1, R.phase_eq]
  time_eq z a := R.time_eq z (O.1.toyCutOutputAtoms wf A true a).1

/-- **The fixed side of a native cut** of `A` realizes `(S \ A', B \ A')`. -/
def cutFixed (hN : N.WellFormed) (hC : N.IsCMolecule) (wf : O.1.WellFormed)
    (A : Finset O.1.incidence.Atom) :
    NativeRealizes N d (S \ R.decodeSet A) (B \ R.decodeSet A)
      ⟨O.1.toyCutOutput wf A false, O.1.toyCutOutputReader wf A false d ∘ O.2⟩ where
  wellFormed := O.1.toyCutOutput_wellFormed wf A false
  subset := Finset.sdiff_subset_sdiff R.subset (Finset.Subset.refl _)
  atomOf a := R.atomOf (O.1.toyCutOutputAtoms wf A false a).1
  atomOf_injective := R.atomOf_injective.comp
    (Subtype.val_injective.comp (O.1.toyCutOutputAtoms wf A false).injective)
  atomOf_mem a := Finset.mem_sdiff.mpr ⟨R.atomOf_mem _, (R.mem_decodeSet_iff A _).not.mpr
    (of_decide_eq_false (O.1.toyCutOutputAtoms wf A false a).2)⟩
  atomOf_surjOn x hx := by
    obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨a, rfl⟩ := R.atomOf_surjOn x hxB
    have haA : a ∉ A := (R.mem_decodeSet_iff A a).not.mp hxA
    refine ⟨(O.1.toyCutOutputAtoms wf A false).symm ⟨a, decide_eq_false haA⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
  portOf q := R.portOf (O.1.toyCutOutputPorts wf A false q).1
  portOf_injective := R.portOf_injective.comp
    (Subtype.val_injective.comp (O.1.toyCutOutputPorts wf A false).injective)
  portOf_surjOn p hp := by
    obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨q, hq, hqa⟩ := R.exists_portOf_of_mem p hpB
    have hqA : O.1.incidence.portAtom q ∉ A := by
      rw [← R.mem_decodeSet_iff A, hqa]
      exact hpA
    refine ⟨(O.1.toyCutOutputPorts wf A false).symm ⟨q, decide_eq_false hqA⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hq
  portAtom_eq q := by
    have h := (O.1.toyCutOutput_port_incidence wf A false q).1
    change R.atomOf (O.1.toyCutOutputAtoms wf A false
      ((O.1.toyCutOutput wf A false).incidence.portAtom q)).1 = _
    rw [h, R.portAtom_eq]
  portSide_eq q := by
    rw [(O.1.toyCutOutput_port_incidence wf A false q).2.1, R.portSide_eq]
  portEdge_eq_iff q q' :=
    (O.1.toyCutOutput_portEdge_eq_iff wf A false q q').trans (R.portEdge_eq_iff _ _)
  atomKind_eq a := R.atomKind_eq (O.1.toyCutOutputAtoms wf A false a).1
  atomLayer_eq a := by
    rw [MoleculeData.toyCutOutput_atomLayer]
    exact R.atomLayer_eq _
  form_eq q := by
    let q₀ := (O.1.toyCutOutputPorts wf A false q).1
    have hq₀A : O.1.incidence.portAtom q₀ ∉ A :=
      of_decide_eq_false (O.1.toyCutOutputPorts wf A false q).2
    have hpB : N.incidence.portAtom (R.portOf q₀) ∈ B := R.portOf_mem q₀
    have hpA : N.incidence.portAtom (R.portOf q₀) ∉ R.decodeSet A := by
      rw [← R.portAtom_eq]
      exact (R.mem_decodeSet_iff A _).not.mpr hq₀A
    have hpBA : N.incidence.portAtom (R.portOf q₀) ∈ B \ R.decodeSet A :=
      Finset.mem_sdiff.mpr ⟨hpB, hpA⟩
    change (O.1.toyCutOutput wf A false).incidence.edgeForm
        ((O.1.toyCutOutput wf A false).incidence.portEdge q) =
      N.incidence.piecePortForm (S \ R.decodeSet A) (B \ R.decodeSet A) (R.portOf q₀)
    rw [O.1.toyCutOutput_port_edgeForm wf A false q, R.form_eq q₀,
      cMolecule_piecePortForm hN.linePathWellFormed hC S B hpB,
      cMolecule_piecePortForm hN.linePathWellFormed hC (S \ R.decodeSet A)
        (B \ R.decodeSet A) hpBA]
    simp only [Bool.false_eq_true, ite_false]
    have hcross : O.1.incidence.ToyCutCrosses A (O.1.incidence.portEdge q₀) ↔
        ∃ r : N.incidence.Port, N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) ∧
          N.incidence.portAtom r ∈ R.decodeSet A := by
      have h := R.exists_port_iff q₀ (fun x => x ∈ R.decodeSet A)
      constructor
      · rintro ⟨⟨r, hr, hrA⟩, _⟩
        obtain ⟨r', hr', _, hr'A⟩ := h.mp ⟨r, hr, (R.mem_decodeSet_iff A _).mpr hrA⟩
        exact ⟨r', hr', hr'A⟩
      · rintro ⟨r, hr, hrA⟩
        obtain ⟨r', hr', hr'A⟩ := h.mpr ⟨r, hr, R.decodeSet_subset A hrA, hrA⟩
        exact ⟨⟨r', hr', (R.mem_decodeSet_iff A _).mp hr'A⟩, q₀, rfl, hq₀A⟩
    by_cases hc : O.1.incidence.ToyCutCrosses A (O.1.incidence.portEdge q₀)
    · rw [ite_eq_left hc]
      obtain ⟨r, hr, hrA⟩ := hcross.mp hc
      have hout : ∃ r' : N.incidence.Port,
          N.incidence.portEdge r' = N.incidence.portEdge (R.portOf q₀) ∧
            N.incidence.portAtom r' ∉ S \ R.decodeSet A :=
        ⟨r, hr, fun hrS => (Finset.mem_sdiff.mp hrS).2 hrA⟩
      rw [ite_eq_left hout]
    · rw [ite_eq_right hc]
      have hnone : ∀ r : N.incidence.Port,
          N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) →
            N.incidence.portAtom r ∉ R.decodeSet A :=
        fun r hr hrA => hc (hcross.mpr ⟨r, hr, hrA⟩)
      have houtS : (∃ r : N.incidence.Port,
            N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) ∧
              N.incidence.portAtom r ∉ S) ↔
          ∃ r : N.incidence.Port,
            N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) ∧
              N.incidence.portAtom r ∉ S \ R.decodeSet A := by
        constructor
        · rintro ⟨r, hr, hrS⟩
          exact ⟨r, hr, fun h => hrS (Finset.mem_sdiff.mp h).1⟩
        · rintro ⟨r, hr, hrS⟩
          refine ⟨r, hr, fun h => hrS (Finset.mem_sdiff.mpr ⟨h, hnone r hr⟩)⟩
      have hallB : (∀ r : N.incidence.Port,
            N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) →
              N.incidence.portAtom r ∈ B) ↔
          ∀ r : N.incidence.Port,
            N.incidence.portEdge r = N.incidence.portEdge (R.portOf q₀) →
              N.incidence.portAtom r ∈ B \ R.decodeSet A := by
        constructor
        · intro hall r hr
          exact Finset.mem_sdiff.mpr ⟨hall r hr, hnone r hr⟩
        · intro hall r hr
          exact (Finset.mem_sdiff.mp (hall r hr)).1
      simp only [houtS, hallB]
  phase_eq z q := by
    change (O.1.toyCutOutputReader wf A false d (O.2 z)).1
        ((O.1.toyCutOutput wf A false).incidence.portEdge q) = _
    rw [(O.1.toyCutOutputReader_port wf A false d (O.2 z) q).1, R.phase_eq]
  time_eq z a := R.time_eq z (O.1.toyCutOutputAtoms wf A false a).1

end NativeRealizes

/-! ## The leaves of a native cut tree -/

/-- A native output together with the piece state it realizes. -/
structure RealizedOutput (N : MoleculeData) (d : ℕ) where
  output : ToyCutReadOutput N.incidence d
  S : Finset N.incidence.Atom
  B : Finset N.incidence.Atom
  realizes : NativeRealizes N d S B output

variable {N : MoleculeData} {d : ℕ}

/-- **The realized leaves of a native cut tree**, in the tree's leaf order. -/
def realizedLeaves (hN : N.WellFormed) (hC : N.IsCMolecule) :
    {O : ToyCutReadOutput N.incidence d} → Section15NativeCutTree N.incidence d O →
      {S B : Finset N.incidence.Atom} → NativeRealizes N d S B O → List (RealizedOutput N d)
  | _, .leaf O, S, B, R => [⟨O, S, B, R⟩]
  | _, .cut hwf A free fixed, _, _, R =>
      realizedLeaves hN hC free (R.cutFree hN hC hwf A) ++
        realizedLeaves hN hC fixed (R.cutFixed hN hC hwf A)

/-- The outputs of the realized leaves are the tree's leaves. -/
theorem realizedLeaves_output (hN : N.WellFormed) (hC : N.IsCMolecule) :
    {O : ToyCutReadOutput N.incidence d} → (tree : Section15NativeCutTree N.incidence d O) →
      {S B : Finset N.incidence.Atom} → (R : NativeRealizes N d S B O) →
        (realizedLeaves hN hC tree R).map RealizedOutput.output = tree.leaves
  | _, .leaf _, _, _, _ => rfl
  | _, .cut hwf A free fixed, _, _, R => by
      rw [realizedLeaves, List.map_append, realizedLeaves_output hN hC free,
        realizedLeaves_output hN hC fixed]
      rfl

end
end Boltzmann.Estimates.Section15QuantitativeTree
