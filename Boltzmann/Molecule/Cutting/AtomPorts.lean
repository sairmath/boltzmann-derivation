module

public import Boltzmann.Molecule.Cutting.Up

/-!
# The four ports of an atom in a cut state

Paper Definition 3.1 gives every atom four ports, grouped into two serial pairs
by particle line, and Definition 8.1(2) counts the non-fixed ones.  Remark 8.7
reasons about degree-2 and degree-3 atoms through exactly this anatomy:

> "any simple pair formed by fixed end at O-atom and the serial free end is
> completely unrelated to the rest of the molecule (and this O-atom gets
> detached from both its neighbors).  Some simple consequences of this will be
> used frequently below: (i) any O-atom of deg 2 must not be adjacent to any
> other atom, and cutting it does not affect the rest of the molecule; (ii) for
> any O-atom `n` of deg 3, it can be connected to other atoms along one
> ov-segment."

This module records the anatomy: degree plus number of fixed ends is four, every
port has a unique serial partner, and in a regular state a fixed end at an
O-atom has a free serial partner.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Fixed ports in a state -/

/-- The ports of an atom carrying a fixed end in the given cut state. -/
noncomputable def fixedPortsIn (M : RawIncidence) (S : Finset M.Atom)
    (a : M.Atom) : Finset M.Port := by
  classical
  exact (M.portsAtAtom a).filter fun p => M.portForm S p = .nonemptyEnd .fixed

theorem mem_fixedPortsIn (M : RawIncidence) (S : Finset M.Atom) (a : M.Atom)
    (p : M.Port) :
    p ∈ M.fixedPortsIn S a ↔
      M.portAtom p = a ∧ M.portForm S p = .nonemptyEnd .fixed := by
  classical
  simp [fixedPortsIn]

/-- Every atom carries exactly four ports. -/
theorem card_portsAtAtom_eq_four (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (a : M.Atom) : (M.portsAtAtom a).card = 4 := by
  classical
  have hunion : M.portsAtAtom a = M.topPortsAt a ∪ M.bottomPortsAt a :=
    (M.topPortsAt_union_bottomPortsAt a).symm
  rw [hunion,
    Finset.card_union_of_disjoint (M.disjoint_topPortsAt_bottomPortsAt a),
    M.card_topPortsAt htop a, M.card_bottomPortsAt hbottom a]

/-- Degree and number of fixed ends add up to four at every atom. -/
theorem degreeIn_add_card_fixedPortsIn (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (S : Finset M.Atom) (a : M.Atom) :
    M.degreeIn S a + (M.fixedPortsIn S a).card = 4 := by
  classical
  have hsplit :
      (M.fixedPortsIn S a).card + (M.nonFixedPortsIn S a).card =
        (M.portsAtAtom a).card := by
    unfold fixedPortsIn nonFixedPortsIn
    exact Finset.card_filter_add_card_filter_not (s := M.portsAtAtom a)
      (fun p => M.portForm S p = .nonemptyEnd .fixed)
  have hcard := M.card_portsAtAtom_eq_four htop hbottom a
  unfold degreeIn
  omega

/-! ## Serial partners -/

/-- Every port has a serial partner at its atom. -/
theorem exists_serialPartner (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (p : M.Port) : ∃ q : M.Port, M.SerialPortsAt p q := by
  classical
  cases hside : M.portSide p with
  | bottom =>
      have hinc : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
      obtain ⟨u, hu⟩ := M.exists_serialAt_upper hpath hinc
      obtain ⟨q, hqatom, hqside, hqedge⟩ :=
        M.exists_port_of_edgeAtAtomOnSide hu.2.1
      refine ⟨q, hqatom.symm, ?_, ?_⟩
      · rw [hside, hqside]; exact fun hEq => Side.noConfusion hEq
      · rw [hqedge]; exact hu.2.2
  | top =>
      have hinc : M.EdgeAtAtomOnSide (M.portAtom p) .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
      obtain ⟨l, hl⟩ := M.exists_serialAt_lower hpath hinc
      obtain ⟨q, hqatom, hqside, hqedge⟩ :=
        M.exists_port_of_edgeAtAtomOnSide hl.1
      refine ⟨q, hqatom.symm, ?_, ?_⟩
      · rw [hside, hqside]; exact fun hEq => Side.noConfusion hEq
      · rw [hqedge]; exact hl.2.2.symm

/-- The serial partner of a port is unique. -/
theorem serialPartner_unique (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {p q q' : M.Port}
    (hq : M.SerialPortsAt p q) (hq' : M.SerialPortsAt p q') : q = q' := by
  classical
  have hatom : M.portAtom q = M.portAtom q' := hq.1.symm.trans hq'.1
  have hside : M.portSide q = M.portSide q' := by
    cases hp : M.portSide p with
    | bottom =>
        have h1 : M.portSide q = .top := by
          cases hsq : M.portSide q with
          | bottom => exact absurd (hp.trans hsq.symm) hq.2.1
          | top => rfl
        have h2 : M.portSide q' = .top := by
          cases hsq : M.portSide q' with
          | bottom => exact absurd (hp.trans hsq.symm) hq'.2.1
          | top => rfl
        rw [h1, h2]
    | top =>
        have h1 : M.portSide q = .bottom := by
          cases hsq : M.portSide q with
          | bottom => rfl
          | top => exact absurd (hp.trans hsq.symm) hq.2.1
        have h2 : M.portSide q' = .bottom := by
          cases hsq : M.portSide q' with
          | bottom => rfl
          | top => exact absurd (hp.trans hsq.symm) hq'.2.1
        rw [h1, h2]
  have hline : M.lineOfEdge (M.portEdge q) = M.lineOfEdge (M.portEdge q') :=
    hq.2.2.symm.trans hq'.2.2
  exact M.port_eq_of_same_atom_side_line hpath hacyclic hatom hside hline

theorem serialPortsAt_symm (M : RawIncidence) {p q : M.Port}
    (h : M.SerialPortsAt p q) : M.SerialPortsAt q p :=
  ⟨h.1.symm, fun hEq => h.2.1 hEq.symm, h.2.2.symm⟩

/-- The serial partner of a port. -/
noncomputable def serialPartner (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (p : M.Port) : M.Port :=
  (M.exists_serialPartner hpath p).choose

theorem serialPortsAt_serialPartner (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (p : M.Port) :
    M.SerialPortsAt p (M.serialPartner hpath p) :=
  (M.exists_serialPartner hpath p).choose_spec

theorem serialPartner_injective (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {p q : M.Port} (h : M.serialPartner hpath p = M.serialPartner hpath q) :
    p = q := by
  have hp := M.serialPortsAt_serialPartner hpath p
  have hq := M.serialPortsAt_serialPartner hpath q
  rw [h] at hp
  exact M.serialPartner_unique hpath hacyclic (M.serialPortsAt_symm hp)
    (M.serialPortsAt_symm hq)

/-- In a regular state, the serial partner of a fixed end at an O-atom is
free. -/
theorem portForm_serialPartner_ne_fixed (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) {S : Finset M.Atom} {p : M.Port}
    (hmem : M.portAtom p ∈ S) (hO : M.atomKind (M.portAtom p) = .O)
    (hfix : M.portForm S p = .nonemptyEnd .fixed) :
    M.portForm S (M.serialPartner hpath p) ≠ .nonemptyEnd .fixed := by
  obtain ⟨q, hqserial, hqfree⟩ := M.isRegularIn hpath hreg S p hmem hO hfix
  have hEq : M.serialPartner hpath p = q :=
    M.serialPartner_unique hpath hacyclic
      (M.serialPortsAt_serialPartner hpath p) hqserial
  rw [hEq, hqfree]
  intro h
  exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)

/-! ## Remark 8.7 at a degree-2 O-atom -/

/-- In a regular state, the non-fixed ports of a degree-2 O-atom are exactly the
serial partners of its two fixed ports.  Consequently the serial partner of a
non-fixed port at such an atom is a fixed port. -/
theorem serialPartner_fixed_of_degreeIn_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ S) (hO : M.atomKind a = .O) (hdeg : M.degreeIn S a = 2)
    {r : M.Port} (hratom : M.portAtom r = a)
    (hrfree : M.portForm S r ≠ .nonemptyEnd .fixed) :
    ∃ q : M.Port, M.SerialPortsAt r q ∧
      M.portForm S q = .nonemptyEnd .fixed := by
  classical
  -- the two fixed ports, and their free serial partners
  have hcard : (M.fixedPortsIn S a).card = 2 := by
    have := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
    omega
  obtain ⟨p₁, p₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard
  have hmem₁ : p₁ ∈ M.fixedPortsIn S a := by rw [hpair]; simp
  have hmem₂ : p₂ ∈ M.fixedPortsIn S a := by rw [hpair]; simp
  rw [mem_fixedPortsIn] at hmem₁ hmem₂
  obtain ⟨q₁, hq₁serial, hq₁free⟩ :=
    M.isRegularIn hpath hreg S p₁ (hmem₁.1 ▸ ha) (hmem₁.1 ▸ hO) hmem₁.2
  obtain ⟨q₂, hq₂serial, hq₂free⟩ :=
    M.isRegularIn hpath hreg S p₂ (hmem₂.1 ▸ ha) (hmem₂.1 ▸ hO) hmem₂.2
  have hqne : q₁ ≠ q₂ := by
    intro hEq
    subst hEq
    exact hne (M.serialPartner_unique hpath hacyclic
      (M.serialPortsAt_symm hq₁serial) (M.serialPortsAt_symm hq₂serial))
  have hq₁nonfix : q₁ ∈ M.nonFixedPortsIn S a := by
    rw [mem_nonFixedPortsIn]
    refine ⟨hq₁serial.1.symm.trans hmem₁.1, ?_⟩
    rw [hq₁free]
    intro hEq
    exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hEq)
  have hq₂nonfix : q₂ ∈ M.nonFixedPortsIn S a := by
    rw [mem_nonFixedPortsIn]
    refine ⟨hq₂serial.1.symm.trans hmem₂.1, ?_⟩
    rw [hq₂free]
    intro hEq
    exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hEq)
  have hrnonfix : r ∈ M.nonFixedPortsIn S a :=
    (M.mem_nonFixedPortsIn S a r).mpr ⟨hratom, hrfree⟩
  -- the degree-2 atom has exactly the two ports `q₁`, `q₂` non-fixed
  have hsub : ({q₁, q₂} : Finset M.Port) ⊆ M.nonFixedPortsIn S a := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hq₁nonfix
    · rw [Finset.mem_singleton] at hx'
      exact hx' ▸ hq₂nonfix
  have hcard₂ : ({q₁, q₂} : Finset M.Port).card = 2 := by
    rw [Finset.card_pair hqne]
  have hdeg' : (M.nonFixedPortsIn S a).card = 2 := hdeg
  have heq : ({q₁, q₂} : Finset M.Port) = M.nonFixedPortsIn S a := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard₂, hdeg']
  rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hrnonfix
  rcases hrnonfix with rfl | rfl
  · exact ⟨p₁, M.serialPortsAt_symm hq₁serial, hmem₁.2⟩
  · exact ⟨p₂, M.serialPortsAt_symm hq₂serial, hmem₂.2⟩

end RawIncidence

end Boltzmann.Molecule
