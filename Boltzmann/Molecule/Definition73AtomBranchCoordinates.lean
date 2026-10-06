module

public import Boltzmann.Molecule.DeletedClusterGraphComponents

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: atom-local branch coordinates on literal ports

The two phase inputs and two phase outputs at an atom must be attached to the
actual port carriers of the molecule.  This module constructs the exact
local combinatorial coordinate package needed for that attachment using only
the pre-cutting molecule layer.  Every bottom port has a unique top port at
the same atom and on the same particle line, and conversely.  These facts give
an equivalence between the literal bottom- and top-port subtypes.

A `Definition73AtomBranchPresentation` then flattens a `BottomPortPair` into
four raw ports: two bottom ports and their two corresponding top ports.  The
package records membership, serial pairing, distinctness, and pointwise
exhaustivity on both sides.  Any two packages at one atom agree either
directly or after one simultaneous swap of both serial pairs.

This file has no dependency on the later cutting layer.  It is deliberately
atom-local: it does not choose a common swap for all atoms, attach phase values
to the ports, prove choice independence of any measure, assemble the global
`Delta_n`, or claim equation (7.15).
-/

namespace Boltzmann.Molecule

namespace RawIncidence

noncomputable section

variable {M : RawIncidence}

/-! ## The exact local serial-pair relation -/

/-- A bottom and top raw port form one Definition 7.3 branch at an atom when
they are literal members of the corresponding side fibers and their incident
edges have the same literal particle-line owner. -/
def Definition73SerialPairAt (M : RawIncidence) (atom : M.Atom)
    (bottom top : M.Port) : Prop :=
  bottom ∈ M.bottomPortsAt atom ∧
    top ∈ M.topPortsAt atom ∧
    M.lineOfEdge (M.portEdge bottom) = M.lineOfEdge (M.portEdge top)

/-! ## Unique literal partners on the opposite side -/

/-- A bottom port has a unique top port at the same atom and with the same
literal particle-line owner.  Existence comes from its edge-level serial
upper; uniqueness compares serial passages and then their top-side port
witnesses. -/
theorem existsUnique_definition73TopPort_of_bottomPort
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {bottom : M.Port}
    (hbottom : bottom ∈ M.bottomPortsAt atom) :
    ∃! top : M.Port, M.Definition73SerialPairAt atom bottom top := by
  rcases hpath.exists_serialAt_portEdge hbottom with ⟨upper, hserial⟩
  rcases (M.edgeAtAtomOnSide_iff atom .top upper).mp hserial.2.1 with
    ⟨top, htopAtom, htopSide, htopEdge⟩
  have htop : top ∈ M.topPortsAt atom :=
    (M.mem_topPortsAt atom top).mpr ⟨htopAtom, htopSide⟩
  refine ⟨top, ⟨hbottom, htop, ?_⟩, ?_⟩
  · simpa only [htopEdge] using hserial.2.2
  · intro candidate hcandidate
    have hcandidateTop : candidate ∈ M.topPortsAt atom := hcandidate.2.1
    have hcandidateIncidence :
        M.EdgeAtAtomOnSide atom .top (M.portEdge candidate) := by
      rw [M.edgeAtAtomOnSide_iff]
      exact ⟨candidate,
        (M.mem_topPortsAt atom candidate).mp hcandidateTop |>.1,
        (M.mem_topPortsAt atom candidate).mp hcandidateTop |>.2, rfl⟩
    rcases hpath.exists_serialAt_of_top_incidence hcandidateIncidence with
      ⟨candidateLower, hcandidateSerial⟩
    have hcandidateLowerLine :
        M.lineOfEdge candidateLower = M.lineOfEdge (M.portEdge bottom) :=
      hcandidateSerial.2.2.trans hcandidate.2.2.symm
    have hedges := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge (M.portEdge bottom)) rfl hcandidateLowerLine
      hserial hcandidateSerial
    exact hpath.eq_port_of_same_edge_on_side
      (hedges.2.symm.trans htopEdge.symm)
      ((M.mem_topPortsAt atom candidate).mp hcandidateTop).2 htopSide

/-- A top port has a unique bottom port at the same atom and with the same
literal particle-line owner.  This is the symmetric edge-level construction,
using the certified predecessor of the top incidence. -/
theorem existsUnique_definition73BottomPort_of_topPort
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {top : M.Port}
    (htop : top ∈ M.topPortsAt atom) :
    ∃! bottom : M.Port, M.Definition73SerialPairAt atom bottom top := by
  have htopIncidence : M.EdgeAtAtomOnSide atom .top (M.portEdge top) := by
    rw [M.edgeAtAtomOnSide_iff]
    exact ⟨top, (M.mem_topPortsAt atom top).mp htop |>.1,
      (M.mem_topPortsAt atom top).mp htop |>.2, rfl⟩
  rcases hpath.exists_serialAt_of_top_incidence htopIncidence with
    ⟨lower, hserial⟩
  rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp hserial.1 with
    ⟨bottom, hbottomAtom, hbottomSide, hbottomEdge⟩
  have hbottom : bottom ∈ M.bottomPortsAt atom :=
    (M.mem_bottomPortsAt atom bottom).mpr ⟨hbottomAtom, hbottomSide⟩
  refine ⟨bottom, ⟨hbottom, htop, ?_⟩, ?_⟩
  · simpa only [hbottomEdge] using hserial.2.2
  · intro candidate hcandidate
    rcases hpath.exists_serialAt_portEdge hcandidate.1 with
      ⟨candidateUpper, hcandidateSerial⟩
    have hedges := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge (M.portEdge top)) hserial.2.2
      hcandidate.2.2 hserial hcandidateSerial
    exact hpath.eq_port_of_same_edge_on_side
      (hedges.1.symm.trans hbottomEdge.symm)
      ((M.mem_bottomPortsAt atom candidate).mp hcandidate.1).2 hbottomSide

/-! ## Chosen local partners and their exact inverse equivalence -/

/-- Literal bottom ports at an atom, with no renaming of the raw port
carrier. -/
abbrev Definition73BottomPortAt (M : RawIncidence) (atom : M.Atom) :=
  {port : M.Port // port ∈ M.bottomPortsAt atom}

/-- Literal top ports at an atom, with no renaming of the raw port carrier. -/
abbrev Definition73TopPortAt (M : RawIncidence) (atom : M.Atom) :=
  {port : M.Port // port ∈ M.topPortsAt atom}

/-- The unique literal top partner of a bottom port. -/
def definition73TopPartner (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (bottom : M.Definition73BottomPortAt atom) :
    M.Definition73TopPortAt atom :=
  ⟨(M.existsUnique_definition73TopPort_of_bottomPort hpath bottom.2).choose,
    (M.existsUnique_definition73TopPort_of_bottomPort hpath
      bottom.2).choose_spec.1.2.1⟩

/-- The chosen top partner forms the exact local serial pair with its bottom
port. -/
theorem definition73SerialPairAt_topPartner (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (bottom : M.Definition73BottomPortAt atom) :
    M.Definition73SerialPairAt atom bottom.1
      (M.definition73TopPartner hpath bottom).1 :=
  (M.existsUnique_definition73TopPort_of_bottomPort hpath
    bottom.2).choose_spec.1

/-- The unique literal bottom partner of a top port. -/
def definition73BottomPartner (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (top : M.Definition73TopPortAt atom) :
    M.Definition73BottomPortAt atom :=
  ⟨(M.existsUnique_definition73BottomPort_of_topPort hpath top.2).choose,
    (M.existsUnique_definition73BottomPort_of_topPort hpath
      top.2).choose_spec.1.1⟩

/-- The chosen bottom partner forms the exact local serial pair with its top
port. -/
theorem definition73SerialPairAt_bottomPartner (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (top : M.Definition73TopPortAt atom) :
    M.Definition73SerialPairAt atom
      (M.definition73BottomPartner hpath top).1 top.1 :=
  (M.existsUnique_definition73BottomPort_of_topPort hpath top.2).choose_spec.1

/-- Pairing bottom-to-top and then top-to-bottom recovers the same literal
bottom port. -/
theorem definition73BottomPartner_topPartner (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (bottom : M.Definition73BottomPortAt atom) :
    M.definition73BottomPartner hpath
      (M.definition73TopPartner hpath bottom) = bottom := by
  apply Subtype.ext
  exact (M.existsUnique_definition73BottomPort_of_topPort hpath
    (M.definition73TopPartner hpath bottom).2).unique
      (M.definition73SerialPairAt_bottomPartner hpath
        (M.definition73TopPartner hpath bottom))
      (M.definition73SerialPairAt_topPartner hpath bottom)

/-- Pairing top-to-bottom and then bottom-to-top recovers the same literal top
port. -/
theorem definition73TopPartner_bottomPartner (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (top : M.Definition73TopPortAt atom) :
    M.definition73TopPartner hpath
      (M.definition73BottomPartner hpath top) = top := by
  apply Subtype.ext
  exact (M.existsUnique_definition73TopPort_of_bottomPort hpath
    (M.definition73BottomPartner hpath top).2).unique
      (M.definition73SerialPairAt_topPartner hpath
        (M.definition73BottomPartner hpath top))
      (M.definition73SerialPairAt_bottomPartner hpath top)

/-- Exact equivalence between the two literal side fibers, induced by the
unique edge-level serial passage through the atom. -/
def definition73BottomPortEquivTopPort (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (atom : M.Atom) :
    M.Definition73BottomPortAt atom ≃ M.Definition73TopPortAt atom where
  toFun := M.definition73TopPartner hpath
  invFun := M.definition73BottomPartner hpath
  left_inv := M.definition73BottomPartner_topPartner hpath
  right_inv := M.definition73TopPartner_bottomPartner hpath

@[simp]
theorem definition73BottomPortEquivTopPort_apply
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (atom : M.Atom)
    (bottom : M.Definition73BottomPortAt atom) :
    M.definition73BottomPortEquivTopPort hpath atom bottom =
      M.definition73TopPartner hpath bottom := rfl

@[simp]
theorem definition73BottomPortEquivTopPort_symm_apply
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (atom : M.Atom)
    (top : M.Definition73TopPortAt atom) :
    (M.definition73BottomPortEquivTopPort hpath atom).symm top =
      M.definition73BottomPartner hpath top := rfl

/-! ## Flat four-port presentation of the two atom branches -/

/-- A flat presentation of the two literal serial branches through one atom.

The four coordinates are raw ports.  Membership fields retain their exact
bottom/top fibers, the serial fields retain the intrinsic line pairing, and
the exhaustivity fields say pointwise that no literal port is omitted.
-/
structure Definition73AtomBranchPresentation
    (M : RawIncidence) (atom : M.Atom) where
  bottomFirst : M.Port
  bottomSecond : M.Port
  topFirst : M.Port
  topSecond : M.Port
  bottomFirst_mem : bottomFirst ∈ M.bottomPortsAt atom
  bottomSecond_mem : bottomSecond ∈ M.bottomPortsAt atom
  topFirst_mem : topFirst ∈ M.topPortsAt atom
  topSecond_mem : topSecond ∈ M.topPortsAt atom
  bottomFirst_ne_second : bottomFirst ≠ bottomSecond
  topFirst_ne_second : topFirst ≠ topSecond
  first_serial : M.Definition73SerialPairAt atom bottomFirst topFirst
  second_serial : M.Definition73SerialPairAt atom bottomSecond topSecond
  bottom_exhaustive : ∀ port : M.Port,
    port ∈ M.bottomPortsAt atom →
      port = bottomFirst ∨ port = bottomSecond
  top_exhaustive : ∀ port : M.Port,
    port ∈ M.topPortsAt atom →
      port = topFirst ∨ port = topSecond

namespace Definition73AtomBranchPresentation

/-- The bottom membership and pointwise exhaustivity fields recover the exact
literal bottom-port finset. -/
theorem bottomPortsAt_eq_pair {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.bottomPortsAt atom =
      {presentation.bottomFirst, presentation.bottomSecond} := by
  ext port
  constructor
  · intro hport
    rcases presentation.bottom_exhaustive port hport with h | h
    · simp [h]
    · simp [h]
  · intro hport
    simp only [Finset.mem_insert, Finset.mem_singleton] at hport
    rcases hport with rfl | rfl
    · exact presentation.bottomFirst_mem
    · exact presentation.bottomSecond_mem

/-- The top membership and pointwise exhaustivity fields recover the exact
literal top-port finset. -/
theorem topPortsAt_eq_pair {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.topPortsAt atom =
      {presentation.topFirst, presentation.topSecond} := by
  ext port
  constructor
  · intro hport
    rcases presentation.top_exhaustive port hport with h | h
    · simp [h]
    · simp [h]
  · intro hport
    simp only [Finset.mem_insert, Finset.mem_singleton] at hport
    rcases hport with rfl | rfl
    · exact presentation.topFirst_mem
    · exact presentation.topSecond_mem

/-- A `BottomPortPair` gives a flat four-port branch presentation by taking
the exact local top partner of each displayed bottom port.  Top exhaustivity
is proved by pairing an arbitrary top port back down and using the inverse
laws; it is not inferred from cardinality two. -/
def ofBottomPortPair {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} (pair : M.BottomPortPair atom) :
    M.Definition73AtomBranchPresentation atom := by
  let firstBottom : M.Definition73BottomPortAt atom :=
    ⟨pair.first, pair.first_mem⟩
  let secondBottom : M.Definition73BottomPortAt atom :=
    ⟨pair.second, pair.second_mem⟩
  let firstTop := M.definition73TopPartner hpath firstBottom
  let secondTop := M.definition73TopPartner hpath secondBottom
  refine
    { bottomFirst := pair.first
      bottomSecond := pair.second
      topFirst := firstTop.1
      topSecond := secondTop.1
      bottomFirst_mem := pair.first_mem
      bottomSecond_mem := pair.second_mem
      topFirst_mem := firstTop.2
      topSecond_mem := secondTop.2
      bottomFirst_ne_second := pair.first_ne_second
      topFirst_ne_second := ?_
      first_serial := M.definition73SerialPairAt_topPartner hpath firstBottom
      second_serial := M.definition73SerialPairAt_topPartner hpath secondBottom
      bottom_exhaustive := fun port hport =>
        pair.eq_first_or_eq_second hport
      top_exhaustive := ?_ }
  · intro hEq
    exact pair.lineOfPortEdge_ne hpath
      ((M.definition73SerialPairAt_topPartner hpath firstBottom).2.2.trans
        ((congrArg (fun port => M.lineOfEdge (M.portEdge port)) hEq).trans
          (M.definition73SerialPairAt_topPartner hpath secondBottom).2.2.symm))
  · intro port hport
    let top : M.Definition73TopPortAt atom := ⟨port, hport⟩
    let bottom := M.definition73BottomPartner hpath top
    rcases pair.eq_first_or_eq_second bottom.2 with hfirst | hsecond
    · left
      have hbottom : bottom = firstBottom := Subtype.ext hfirst
      calc
        port = top.1 := rfl
        _ = (M.definition73TopPartner hpath bottom).1 :=
          congrArg Subtype.val
            (M.definition73TopPartner_bottomPartner hpath top).symm
        _ = firstTop.1 := congrArg Subtype.val
          (congrArg (M.definition73TopPartner hpath) hbottom)
    · right
      have hbottom : bottom = secondBottom := Subtype.ext hsecond
      calc
        port = top.1 := rfl
        _ = (M.definition73TopPartner hpath bottom).1 :=
          congrArg Subtype.val
            (M.definition73TopPartner_bottomPartner hpath top).symm
        _ = secondTop.1 := congrArg Subtype.val
          (congrArg (M.definition73TopPartner hpath) hbottom)

/-- A certified line path has a flat presentation at every atom.  Bottom
valence is used only to obtain the literal `BottomPortPair`; all top-side
claims are proved through edge-level serial passages. -/
theorem nonempty (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    Nonempty (M.Definition73AtomBranchPresentation atom) := by
  exact ⟨ofBottomPortPair hpath (M.bottomPortPair hbottom atom)⟩

/-! ## Exact direct-or-simultaneous-swap comparison -/

/-- Two presentations use exactly the same ordering of the two serial
branches. -/
def Direct {M : RawIncidence} {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom) : Prop :=
  first.bottomFirst = second.bottomFirst ∧
    first.bottomSecond = second.bottomSecond ∧
    first.topFirst = second.topFirst ∧
    first.topSecond = second.topSecond

/-- Two presentations differ by the single simultaneous swap of both the
bottom and corresponding top branch coordinates. -/
def SimultaneouslySwapped {M : RawIncidence} {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom) : Prop :=
  first.bottomFirst = second.bottomSecond ∧
    first.bottomSecond = second.bottomFirst ∧
    first.topFirst = second.topSecond ∧
    first.topSecond = second.topFirst

/-- At one fixed atom, any two flat branch presentations are either direct or
simultaneously swapped.  The top-coordinate comparison follows from the
recorded local serial-pair witnesses and their `∃!` uniqueness; it is not a
separate permutation choice. -/
theorem direct_or_simultaneouslySwapped {M : RawIncidence}
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom) :
    Direct first second ∨ SimultaneouslySwapped first second := by
  rcases second.bottom_exhaustive first.bottomFirst
      first.bottomFirst_mem with hfirst | hfirst
  · have hsecond : first.bottomSecond = second.bottomSecond := by
      rcases second.bottom_exhaustive first.bottomSecond
          first.bottomSecond_mem with hbad | hsecond
      · exact False.elim
          (first.bottomFirst_ne_second (hfirst.trans hbad.symm))
      · exact hsecond
    have huniqueFirst :=
      M.existsUnique_definition73TopPort_of_bottomPort hpath
        first.bottomFirst_mem
    have hsecondFirstSerial :
        M.Definition73SerialPairAt atom first.bottomFirst second.topFirst := by
      rw [hfirst]
      exact second.first_serial
    have htopFirst : first.topFirst = second.topFirst :=
      huniqueFirst.unique first.first_serial hsecondFirstSerial
    have huniqueSecond :=
      M.existsUnique_definition73TopPort_of_bottomPort hpath
        first.bottomSecond_mem
    have hsecondSecondSerial :
        M.Definition73SerialPairAt atom first.bottomSecond second.topSecond := by
      rw [hsecond]
      exact second.second_serial
    have htopSecond : first.topSecond = second.topSecond :=
      huniqueSecond.unique first.second_serial hsecondSecondSerial
    exact Or.inl ⟨hfirst, hsecond, htopFirst, htopSecond⟩
  · have hsecond : first.bottomSecond = second.bottomFirst := by
      rcases second.bottom_exhaustive first.bottomSecond
          first.bottomSecond_mem with hsecond | hbad
      · exact hsecond
      · exact False.elim
          (first.bottomFirst_ne_second (hfirst.trans hbad.symm))
    have huniqueFirst :=
      M.existsUnique_definition73TopPort_of_bottomPort hpath
        first.bottomFirst_mem
    have hsecondSecondSerial :
        M.Definition73SerialPairAt atom first.bottomFirst second.topSecond := by
      rw [hfirst]
      exact second.second_serial
    have htopFirst : first.topFirst = second.topSecond :=
      huniqueFirst.unique first.first_serial hsecondSecondSerial
    have huniqueSecond :=
      M.existsUnique_definition73TopPort_of_bottomPort hpath
        first.bottomSecond_mem
    have hsecondFirstSerial :
        M.Definition73SerialPairAt atom first.bottomSecond second.topFirst := by
      rw [hsecond]
      exact second.first_serial
    have htopSecond : first.topSecond = second.topFirst :=
      huniqueSecond.unique first.second_serial hsecondFirstSerial
    exact Or.inr ⟨hfirst, hsecond, htopFirst, htopSecond⟩

end Definition73AtomBranchPresentation

end

end RawIncidence

end Boltzmann.Molecule
