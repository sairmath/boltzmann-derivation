module

public import Boltzmann.Molecule.Cutting.ToyCutExecutionReaders
public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessPrefixReader
public import Boltzmann.Molecule.Cutting.Section15ExportWeakCellSeparation
public import Boltzmann.Molecule.Cutting.CutComponent
public import Boltzmann.Molecule.Cutting.Prop122Three
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# Section 15 DOWN exports: decoding read outputs into the original source

Locked arXiv:2408.07818v3: Definition 15.9(2)–(4) and Proposition 15.10(2)
(printed pp. 184–185: after Definition 15.9(2) the set `A` "contains no weakly
degenerate atoms or atom pairs", so "all {33B} molecules are good"); the lower
gaps (9.23) of Proposition 9.3(2) (printed pp. 78–82).

The Section 9.2 per-leaf chain reads, on every `{33B}` component, the full
(9.23) `SeparatedAt`: the clock gap of the two atoms and the velocity gap of
every two distinct edges at each of them. Proposition 15.1 keeps only the
one-pair Definition 9.4(3c). This module supplies the tool that carries the
full form to the actual read outputs of the MAINTR core.

* `Section15ExportDecoding M d B O`: a read output `O` (an actual molecule with
  its reader from the original variables of `M`) decoded into `M`: an injective
  atom map into `B`, an injective port map preserving the atom of each port,
  and the reader copying the phase of the decoded port's edge and the time of
  the decoded atom. No piece form is recorded.
* `cut`, `execution`, `macroExecution`: one actual standalone cut keeps a decoding (the
  free side lands in any set containing the decoded cut atoms); so do all
  outputs of `toyCutExecutionReaders` and of `toyCutMacroExecutionReaders`.
* `section15ExportStateDecoding`: the actual current MAINTR state with its
  weak reader is decoded into its surviving set `S`, and its state selection of
  `X` is decoded into `X`.
* `velocity_gap`: if the decoded atoms are unmarked atoms of the base `A`, then
  on the weak cell every two distinct edges at every atom of `O` have the
  velocity gap `ε ^ υ` at the read point.
* `section15ExportStrongB_of_decoding`: with the clock gap of the one-pair good
  `{33B}` clause, every `{33B}` read output decoded into the unmarked base has
  the full `SeparatedAt` at every point of the support.

Nonclaims: no output is constructed here, and nothing about a word, a leaf or
Proposition 15.1 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

open MixedFixedRootComposition.ThirtyThreeB

/-! ## The strong `{33B}` property of a read output -/

/-- **The full (9.23) gaps of a `{33B}` read output on one source support**: if
the output is a `{33B}` molecule, its two atoms are separated at the read image
of every point of the support. -/
def Section15ExportStrongB (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (O : ToyCutReadOutput M d) : Prop :=
  O.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
    ∀ x y, (Finset.univ : Finset O.1.incidence.Atom) = {x, y} →
      ∀ z ∈ support, SeparatedAt O.1.incidence d epsilon x y (O.2 z)

/-- The strong property passes to a smaller support. -/
theorem Section15ExportStrongB.mono {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support support' : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {O : ToyCutReadOutput M d} (strong : M.Section15ExportStrongB d epsilon support O)
    (smaller : support' ⊆ support) : M.Section15ExportStrongB d epsilon support' O :=
  fun shape x y carrier z hz => strong shape x y carrier z (smaller hz)

/-- An output that is not a `{33B}` molecule is strong. -/
theorem section15ExportStrongB_of_not {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {O : ToyCutReadOutput M d}
    (notB : ¬ O.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    M.Section15ExportStrongB d epsilon support O :=
  fun shape => (notB shape).elim

/-! ## Decodings -/

/-- **A read output decoded into its original source** `M`, its atoms landing
in `B`. -/
structure Section15ExportDecoding (M : RawIncidence) (d : ℕ) (B : Finset M.Atom)
    (O : ToyCutReadOutput M d) where
  atomOf : O.1.incidence.Atom → M.Atom
  atomOf_injective : Function.Injective atomOf
  atomOf_mem : ∀ a, atomOf a ∈ B
  portOf : O.1.incidence.Port → M.Port
  portOf_injective : Function.Injective portOf
  portAtom_eq : ∀ q, M.portAtom (portOf q) = atomOf (O.1.incidence.portAtom q)
  phase_eq : ∀ z q, (O.2 z).1 (O.1.incidence.portEdge q) = z.1 (M.portEdge (portOf q))
  time_eq : ∀ z a, (O.2 z).2 a = z.2 (atomOf a)

namespace Section15ExportDecoding

variable {M : RawIncidence} {d : ℕ} {B : Finset M.Atom} {O : ToyCutReadOutput M d}

/-- A decoding into `B` is a decoding into any larger set. -/
def mono (D : M.Section15ExportDecoding d B O) {B' : Finset M.Atom} (larger : B ⊆ B') :
    M.Section15ExportDecoding d B' O where
  atomOf := D.atomOf
  atomOf_injective := D.atomOf_injective
  atomOf_mem a := larger (D.atomOf_mem a)
  portOf := D.portOf
  portOf_injective := D.portOf_injective
  portAtom_eq := D.portAtom_eq
  phase_eq := D.phase_eq
  time_eq := D.time_eq

/-- **One actual standalone cut keeps a decoding**: the output of the side
`side` of the cut of `A` is decoded through the cut's atom and port equivalences;
its atoms land in any `B'` containing the decoded atoms of that side. -/
def cut (D : M.Section15ExportDecoding d B O) (wf : O.1.WellFormed)
    (A : Finset O.1.incidence.Atom) (side : Bool) (B' : Finset M.Atom)
    (inside : ∀ a, decide (a ∈ A) = side → D.atomOf a ∈ B') :
    M.Section15ExportDecoding d B'
      ⟨O.1.toyCutOutput wf A side, O.1.toyCutOutputReader wf A side d ∘ O.2⟩ where
  atomOf a := D.atomOf (O.1.toyCutOutputAtoms wf A side a).1
  atomOf_injective := D.atomOf_injective.comp
    (Subtype.val_injective.comp (O.1.toyCutOutputAtoms wf A side).injective)
  atomOf_mem a := inside _ (O.1.toyCutOutputAtoms wf A side a).2
  portOf q := D.portOf (O.1.toyCutOutputPorts wf A side q).1
  portOf_injective := D.portOf_injective.comp
    (Subtype.val_injective.comp (O.1.toyCutOutputPorts wf A side).injective)
  portAtom_eq q := by
    rw [D.portAtom_eq, ← (O.1.toyCutOutput_port_incidence wf A side q).1]
  phase_eq z q := by
    change (O.1.toyCutOutputReader wf A side d (O.2 z)).1
        ((O.1.toyCutOutput wf A side).incidence.portEdge q) = _
    rw [(O.1.toyCutOutputReader_port wf A side d (O.2 z) q).1, D.phase_eq]
  time_eq z a := D.time_eq z (O.1.toyCutOutputAtoms wf A side a).1

/-- The same-set form of `cut`. -/
def cutSame (D : M.Section15ExportDecoding d B O) (wf : O.1.WellFormed)
    (A : Finset O.1.incidence.Atom) (side : Bool) :
    M.Section15ExportDecoding d B
      ⟨O.1.toyCutOutput wf A side, O.1.toyCutOutputReader wf A side d ∘ O.2⟩ :=
  D.cut wf A side B fun a _ => D.atomOf_mem a

/-- **Every output of an actual residual-cut execution, and its final
remainder, keep a decoding into the same set.** -/
theorem execution (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom))
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (D : M.Section15ExportDecoding d B ⟨data, reader⟩) :
    (∀ out ∈ (data.toyCutExecutionReaders hdata pieces M d reader).1,
      Nonempty (M.Section15ExportDecoding d B out)) ∧
      Nonempty (M.Section15ExportDecoding d B
        (data.toyCutExecutionReaders hdata pieces M d reader).2) := by
  cases pieces with
  | nil =>
      simp only [MoleculeData.toyCutExecutionReaders]
      exact ⟨fun _ member => absurd member (List.not_mem_nil), ⟨D⟩⟩
  | cons A rest =>
      have later := execution (data.toyCutOutput hdata A false)
        (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A))
        (data.toyCutOutputReader hdata A false d ∘ reader) (D.cutSame hdata A false)
      rw [MoleculeData.toyCutExecutionReaders]
      refine ⟨?_, later.2⟩
      intro out member
      rcases List.mem_cons.mp member with first | member
      · subst first
        exact ⟨D.cutSame hdata A true⟩
      · exact later.1 out member
termination_by pieces.length
decreasing_by simp

/-- **Every output of an actual macro execution keeps a decoding into any set
containing the decoded macro atoms.** -/
theorem macroExecution (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom))
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (D : M.Section15ExportDecoding d B ⟨data, reader⟩) (B' : Finset M.Atom)
    (inside : ∀ a ∈ A, D.atomOf a ∈ B') :
    ∀ out ∈ (data.toyCutMacroExecutionReaders hdata A internalCuts M d reader).1,
      Nonempty (M.Section15ExportDecoding d B' out) := by
  have free := D.cut hdata A true B' fun a selected => inside a (of_decide_eq_true selected)
  have inner := execution (data.toyCutOutput hdata A true)
    (data.toyCutOutput_wellFormed hdata A true)
    (internalCuts.map (data.toyCutFreeSelection hdata A))
    (data.toyCutOutputReader hdata A true d ∘ reader) free
  intro out member
  rw [MoleculeData.toyCutMacroExecutionReaders] at member
  dsimp only at member
  rcases List.mem_append.mp member with earlier | last
  · exact inner.1 out earlier
  · rw [List.mem_singleton.mp last]
    exact inner.2

end Section15ExportDecoding

/-! ## The actual current MAINTR state -/

section State

variable {M : RawIncidence} {layers : LayerData M} {d : ℕ} {S : Finset M.Atom}
  {data : MoleculeData}
  {stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence}

/-- **The actual current MAINTR state is decoded into its surviving set**,
through the state map and the original identities of the free piece, with the
phases and times of the weak reader. -/
def section15ExportStateDecoding (reader : M.Section15MaintrWeakReader layers d S data stateMap)
    (wf : data.WellFormed) : M.Section15ExportDecoding d S ⟨data, reader.read⟩ where
  atomOf a := (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).1
  atomOf_injective a b equal :=
    stateMap.atoms.symm.injective ((M.toyFreeAtomEquiv S).injective (Subtype.ext equal))
  atomOf_mem a := (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).2
  portOf q := (M.toyFreePortEquiv S (stateMap.ports.symm q)).1
  portOf_injective p q equal :=
    stateMap.ports.symm.injective ((M.toyFreePortEquiv S).injective (Subtype.ext equal))
  portAtom_eq q := by
    show M.portAtom (M.toyFreePortEquiv S (stateMap.ports.symm q)).1 =
      (M.toyFreeAtomEquiv S (stateMap.atoms.symm (data.incidence.portAtom q))).1
    obtain ⟨p, rfl⟩ := stateMap.ports.surjective q
    rw [Equiv.symm_apply_apply, stateMap.portAtom, Equiv.symm_apply_apply]
    exact (M.toyFreePiece_portAtom S p).symm
  phase_eq z q := by
    show (reader.read z).1 (data.incidence.portEdge q) =
      z.1 (M.portEdge (M.toyFreePortEquiv S (stateMap.ports.symm q)).1)
    obtain ⟨p, rfl⟩ := stateMap.ports.surjective q
    rw [Equiv.symm_apply_apply]
    exact (reader.port p z).1
  time_eq z a := by
    show (reader.read z).2 a = z.2 (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).1
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (show 0 < (data.incidence.topPortsAt a).card by
        rw [wf.atomsHaveTwoTopPorts]
        decide)
    have atom : data.incidence.portAtom q = a := ((data.incidence.mem_topPortsAt _ _).mp hq).1
    obtain ⟨p, rfl⟩ := stateMap.ports.surjective q
    subst atom
    rw [(reader.port p z).2, stateMap.portAtom, Equiv.symm_apply_apply]
    exact congrArg z.2 (M.toyFreePiece_portAtom S p).symm

/-- The state selection of `X` is decoded into `X`. -/
theorem section15ExportStateDecoding_selection
    (reader : M.Section15MaintrWeakReader layers d S data stateMap) (wf : data.WellFormed)
    (X : Finset M.Atom) :
    ∀ a ∈ M.toyCutStateSelection S stateMap X,
      (section15ExportStateDecoding reader wf).atomOf a ∈ X :=
  fun a member => (M.mem_toyCutStateSelection S stateMap X a).mp member

/-- **Every actual macro output of a state selection of `X` is decoded into
`X`.** -/
theorem section15ExportState_macro_decoding
    (reader : M.Section15MaintrWeakReader layers d S data stateMap) (wf : data.WellFormed)
    (X : Finset M.Atom) (internalCuts : List (Finset data.incidence.Atom)) :
    ∀ out ∈ (data.toyCutMacroExecutionReaders wf (M.toyCutStateSelection S stateMap X)
        internalCuts M d reader.read).1,
      Nonempty (M.Section15ExportDecoding d X out) :=
  Section15ExportDecoding.macroExecution data wf _ internalCuts reader.read
    (section15ExportStateDecoding reader wf) X
    (section15ExportStateDecoding_selection reader wf X)

end State

/-! ## The velocity and clock gaps -/

/-- Distinct ports of one atom have distinct edges in a path-well-formed,
acyclic incidence. -/
theorem section15Export_portEdge_ne_of_ne {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {p q : M.Port} (hpq : p ≠ q)
    (hatom : M.portAtom p = M.portAtom q) : M.portEdge p ≠ M.portEdge q := by
  intro hedge
  by_cases hside : M.portSide p = M.portSide q
  · exact hpq (M.eq_of_portEdge_eq_of_portSide_eq hpath hedge hside)
  · cases hform : M.edgeForm (M.portEdge p) with
    | bond =>
        exact M.portAtom_ne_of_bond_ports hacyclic hform hedge.symm (Ne.symm hside) hatom.symm
    | nonemptyEnd status =>
        exact hpq (M.nonemptyEnd_unique_port hpath hform rfl hedge.symm)
    | emptyEnd =>
        exact M.edgeForm_portEdge_ne_emptyEnd hpath p hform

/-- **The velocity gaps of a decoded output.** If its decoded atoms are unmarked
atoms of the base, then on the weak cell every two distinct edges at every atom
of the output have the velocity gap `ε ^ υ` at the read point. -/
theorem Section15ExportDecoding.velocity_gap {M : RawIncidence} {d : ℕ}
    {B : Finset M.Atom} {O : ToyCutReadOutput M d} (D : M.Section15ExportDecoding d B O)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom} {epsilon : ℝ}
    {profile : M.Section15WeakTest orientation A → Bool}
    (inside : B ⊆ A \ M.section15WeakMarks orientation profile)
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (hz : z ∈ M.section15WeakCell orientation d epsilon profile)
    (x : O.1.incidence.Atom) (edge edge' : O.1.incidence.Edge) (distinct : edge ≠ edge')
    (incident : ∃ side, O.1.incidence.EdgeAtAtomOnSide x side edge)
    (incident' : ∃ side, O.1.incidence.EdgeAtAtomOnSide x side edge') :
    epsilon ^ RawIncidence.upsilon d ≤ ‖((O.2 z).1 edge).2 - ((O.2 z).1 edge').2‖ := by
  obtain ⟨side, hside⟩ := incident
  obtain ⟨side', hside'⟩ := incident'
  obtain ⟨q, hq, -, hqe⟩ := (O.1.incidence.edgeAtAtomOnSide_iff x side edge).mp hside
  obtain ⟨q', hq', -, hqe'⟩ := (O.1.incidence.edgeAtAtomOnSide_iff x side' edge').mp hside'
  have different : q ≠ q' := by
    intro equal
    apply distinct
    rw [← hqe, ← hqe', equal]
  have atom : M.portAtom (D.portOf q) = M.portAtom (D.portOf q') := by
    rw [D.portAtom_eq, D.portAtom_eq, hq, hq']
  have edges : M.portEdge (D.portOf q) ≠ M.portEdge (D.portOf q') :=
    section15Export_portEdge_ne_of_ne path acyclic
      (fun equal => different (D.portOf_injective equal)) atom
  have unmarked := Finset.mem_sdiff.mp (inside (D.atomOf_mem x))
  have gap := M.section15WeakCell_unmarked_velocity orientation unmarked.1 unmarked.2
    (by rw [D.portAtom_eq, hq]) (by rw [D.portAtom_eq, hq']) edges hz
  rw [← hqe, ← hqe', D.phase_eq, D.phase_eq]
  rw [dist_eq_norm] at gap
  rw [section15Export_farFactor_eq]
  exact gap.le

/-- The clock gap of a good `{33}` read output that is a `{33B}` molecule, at any
ordering of its two atoms. -/
theorem section15Export_clock_of_good {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {O : ToyCutReadOutput M d}
    (good : O.1.incidence.ToyGoodThirtyThree O.1.layers d epsilon (O.2 '' support)
      Finset.univ Finset.univ)
    (shape : O.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (x y : O.1.incidence.Atom) (carrier : (Finset.univ : Finset O.1.incidence.Atom) = {x, y})
    (z : Definition73AllEdgeRealAssociatedVariables d M) (hz : z ∈ support) :
    epsilon ^ RawIncidence.upsilon d ≤ |(O.2 z).2 x - (O.2 z).2 y| := by
  rcases good with aGood | bGood
  · exact (shape.2 aGood.1).elim
  obtain ⟨_, m, n, different, pair, _, _, _, _, _, _, _, _, _, _, _, _, time⟩ := bGood
  have gap := time (O.2 z) ⟨z, hz, rfl⟩
  rw [← section15Export_farFactor_eq] at gap
  have xy : ({x, y} : Finset O.1.incidence.Atom) = {m, n} := carrier.symm.trans pair
  have xmem : x ∈ ({m, n} : Finset O.1.incidence.Atom) := by
    rw [← xy]; exact Finset.mem_insert_self x {y}
  have ymem : y ∈ ({m, n} : Finset O.1.incidence.Atom) := by
    rw [← xy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have mmem : m ∈ ({x, y} : Finset O.1.incidence.Atom) := by
    rw [xy]; exact Finset.mem_insert_self m {n}
  have nmem : n ∈ ({x, y} : Finset O.1.incidence.Atom) := by
    rw [xy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
  simp only [Finset.mem_insert, Finset.mem_singleton] at xmem ymem mmem nmem
  rcases xmem with rfl | rfl <;> rcases ymem with rfl | rfl
  · exact absurd (nmem.elim id id) (Ne.symm different)
  · exact gap
  · rw [abs_sub_comm]; exact gap
  · exact absurd (mmem.elim id id) different

/-- **The full (9.23) gaps of a decoded good `{33B}` read output.** If a read
output decoded into the unmarked base is good on its read support, then, on a
support inside the weak cell, it is strong. -/
theorem section15ExportStrongB_of_decoding {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {B : Finset M.Atom} {O : ToyCutReadOutput M d} (D : M.Section15ExportDecoding d B O)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom}
    {profile : M.Section15WeakTest orientation A → Bool}
    (inside : B ⊆ A \ M.section15WeakMarks orientation profile)
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (contained : support ⊆ M.section15WeakCell orientation d epsilon profile)
    (good : O.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
      O.1.incidence.ToyGoodThirtyThree O.1.layers d epsilon (O.2 '' support)
        Finset.univ Finset.univ) :
    M.Section15ExportStrongB d epsilon support O := by
  intro shape x y carrier z hz
  refine ⟨section15Export_clock_of_good (good shape) shape x y carrier z hz, ?_⟩
  intro atom _ edge edge' distinct incident incident'
  exact D.velocity_gap path acyclic orientation inside (contained hz) atom edge edge' distinct
    incident incident'

end

end Boltzmann.Molecule.RawIncidence
