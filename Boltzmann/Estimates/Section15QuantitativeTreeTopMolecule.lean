module

public import Boltzmann.Molecule.Cutting.Section15ResidualSweep
public import Boltzmann.Molecule.Section10.FixedCutToyAdapter
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph
public import Boltzmann.Molecule.Cutting.ToyCutLayerPortBounds
public import Boltzmann.Molecule.Cutting.ToyCutOperationReader
public import Boltzmann.Molecule.Cutting.ToyGoodnessSplitting
public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates
public import Boltzmann.Molecule.Cutting.OvOrder
public import Boltzmann.Molecule.Cutting.SegmentLinear
public import Boltzmann.Molecule.Cutting.CutComponent

/-!
# Section 15 trees: the standalone top molecule `N₂`

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1 ("first cut `Mℓ` as free, then cut it using
Proposition 15.1"), Proposition 15.1 on printed page 177 ("Let `M` be a
connected molecule with only C-atoms"), Definition 8.3 and Remark 8.6
(printed pages 68--70), and Definition 3.20(4) (printed page 32: the layer
`Mℓ` "is connected (apart from possible empty ends which are root particle
lines) and has only C-atoms").

Proposition 15.1 is formalized on a standalone molecule; on the actual route
it runs on FRONT's original E-word core (`section15WordComponent_native_gain`),
and `N₂` below is the class-side endpoint of the core transport: the top layer
of the class source without its empty-root spectators.  `N₂` is the actual
native free output of cutting the top-layer atoms
`A = atomsAt top` as free (`toyCutOutput … A true`), followed by the actual
fixed output of cutting `∅` from it, which keeps every atom and drops exactly
the empty ends (the native assembler places all empty ends on the free side of
the first cut).  This module proves:

* `N₂` is well formed, has no empty end, is full when the molecule is, is a
  C-molecule when the top layer is, and has exactly
  `bondComponentNumber (atomsAt top)` native components, hence one when the
  top layer is bond-connected and nonempty;
* exact atom and port decoders of `N₂` onto the top-layer atoms and their
  ports, the original-edge decoder, and the port incidence laws;
* the all-edge reader `ψ` from the original variables to those of `N₂`
  (pure coordinate copying, measurable), and its real-variable version; the
  two full real/all-edge equivalences used by Proposition 15.1 and by GAIN's
  interface are literally the same map (`toyFullRealAssociatedReaderEquiv_eq`);
* the edge form of `N₂` at every port: free on a crossing edge, the original
  form otherwise;
* **the base correspondence**: at every port of `N₂` this is the form of the
  same original port in the legacy component `(whole M).piece (atomsAt top)`
  of Definition 8.3, i.e. in the first cut of the Chapter 15 word, for any
  well-formed full molecule whose top layer consists of C-atoms;
* the recollision number of `N₂` equals Definition 3.13's recollision number
  of the top layer `atomsAt top` of the original molecule.

Nonclaims: `N₂` is not claimed to be an E trajectory or to carry a physical
realization; the core-to-`N₂` isomorphism is not constructed here;
Proposition 15.1 is not applied; no native/legacy correspondence beyond this
first cut is proved; nothing about Proposition 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

namespace TopMolecule

variable (data : MoleculeData)

/-- The atoms of the top layer `Mℓ`. -/
abbrev topAtoms : Finset data.incidence.Atom :=
  data.layers.atomsAt data.layers.bounds.top

variable (hdata : data.WellFormed)

/-- The actual free output of cutting `Mℓ` as free (with all empty ends). -/
abbrev topFree : MoleculeData :=
  data.toyCutOutput hdata (topAtoms data) true

theorem topFree_wellFormed : (topFree data hdata).WellFormed :=
  data.toyCutOutput_wellFormed hdata (topAtoms data) true

/-- **`N₂`**: the fixed output of cutting `∅` from the free output, which keeps
every atom and port and drops the empty ends. -/
abbrev topMolecule : MoleculeData :=
  (topFree data hdata).toyCutOutput (topFree_wellFormed data hdata) ∅ false

theorem topMolecule_wellFormed : (topMolecule data hdata).WellFormed :=
  (topFree data hdata).toyCutOutput_wellFormed (topFree_wellFormed data hdata) ∅ false

/-! ## Decoders -/

private theorem decide_mem_empty_false {α : Type} (x : α) :
    decide (x ∈ (∅ : Finset α)) = false := by
  simp

/-- The atoms of `N₂` are the top-layer atoms. -/
def atomEquiv : (topMolecule data hdata).incidence.Atom ≃ {a : data.incidence.Atom // a ∈ topAtoms data} :=
  (((topFree data hdata).toyCutOutputAtoms (topFree_wellFormed data hdata) ∅ false).trans
    (Equiv.subtypeUnivEquiv (decide_mem_empty_false))).trans
    ((data.toyCutOutputAtoms hdata (topAtoms data) true).trans
      (Equiv.subtypeEquivRight fun _ => decide_eq_true_iff))

/-- The ports of `N₂` are the ports of the top-layer atoms. -/
def portEquiv : (topMolecule data hdata).incidence.Port ≃
    {p : data.incidence.Port // data.incidence.portAtom p ∈ topAtoms data} :=
  (((topFree data hdata).toyCutOutputPorts (topFree_wellFormed data hdata) ∅ false).trans
    (Equiv.subtypeUnivEquiv fun _ => decide_mem_empty_false _)).trans
    ((data.toyCutOutputPorts hdata (topAtoms data) true).trans
      (Equiv.subtypeEquivRight fun _ => decide_eq_true_iff))

/-- The original edge read by an edge of `N₂`. -/
def edgeOriginal (e : (topMolecule data hdata).incidence.Edge) : data.incidence.Edge :=
  data.toyCutOutputEdgeOriginal hdata (topAtoms data) true
    ((topFree data hdata).toyCutOutputEdgeOriginal (topFree_wellFormed data hdata) ∅ false e)

/-- Each port of `N₂` reads its original atom, local side and edge. -/
theorem port_incidence (p : (topMolecule data hdata).incidence.Port) :
    (atomEquiv data hdata ((topMolecule data hdata).incidence.portAtom p)).1 =
        data.incidence.portAtom (portEquiv data hdata p).1 ∧
      (topMolecule data hdata).incidence.portSide p =
        data.incidence.portSide (portEquiv data hdata p).1 ∧
      edgeOriginal data hdata ((topMolecule data hdata).incidence.portEdge p) =
        data.incidence.portEdge (portEquiv data hdata p).1 := by
  have second := (topFree data hdata).toyCutOutput_port_incidence
    (topFree_wellFormed data hdata) ∅ false p
  have first := data.toyCutOutput_port_incidence hdata (topAtoms data) true
    ((topFree data hdata).toyCutOutputPorts (topFree_wellFormed data hdata) ∅ false p).val
  refine ⟨?_, second.2.1.trans first.2.1, ?_⟩
  · change (data.toyCutOutputAtoms hdata (topAtoms data) true
      ((topFree data hdata).toyCutOutputAtoms (topFree_wellFormed data hdata) ∅ false
        ((topMolecule data hdata).incidence.portAtom p)).val).val = _
    rw [second.1]
    exact first.1
  · unfold edgeOriginal
    rw [second.2.2]
    exact first.2.2

theorem atomEquiv_mem (a : (topMolecule data hdata).incidence.Atom) :
    (atomEquiv data hdata a).1 ∈ topAtoms data :=
  (atomEquiv data hdata a).2

/-! ## Edge forms -/

private theorem not_crosses_empty (M : RawIncidence) (e : M.Edge) :
    ¬ M.ToyCutCrosses ∅ e := by
  rintro ⟨⟨_, _, member⟩, _⟩
  exact Finset.notMem_empty _ member

/-- The edge form of `N₂` at a port: free on an edge crossing `Mℓ`, the
original form otherwise. -/
theorem port_edgeForm (p : (topMolecule data hdata).incidence.Port) :
    (topMolecule data hdata).incidence.edgeForm ((topMolecule data hdata).incidence.portEdge p) =
      if data.incidence.ToyCutCrosses (topAtoms data)
          (data.incidence.portEdge (portEquiv data hdata p).1) then .nonemptyEnd .free
      else data.incidence.edgeForm (data.incidence.portEdge (portEquiv data hdata p).1) := by
  rw [(topFree data hdata).toyCutOutput_port_edgeForm (topFree_wellFormed data hdata) ∅ false p,
    ite_eq_right (not_crosses_empty _ _),
    data.toyCutOutput_port_edgeForm hdata (topAtoms data) true]
  rfl

/-- The edge form of any edge of an actual cut output, read through its
original edge: an end of the output side on a crossing edge, the original
form otherwise. -/
theorem toyCutOutput_edgeForm_eq (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) (f : (data.toyCutOutput hdata A side).incidence.Edge) :
    (data.toyCutOutput hdata A side).incidence.edgeForm f =
      if data.incidence.ToyCutCrosses A (data.toyCutOutputEdgeOriginal hdata A side f) then
        .nonemptyEnd (if side then .free else .fixed)
      else data.incidence.edgeForm (data.toyCutOutputEdgeOriginal hdata A side f) := by
  have hside := (data.incidence.toyCutOutputEdgeEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side f).property
  rw [RawIncidence.toyCutOutput_edgeForm, RawIncidence.toyCutRaw_edgeForm, hside]
  rfl

/-- No edge of the free output is a fixed end when the molecule is full. -/
private theorem topFree_edgeForm_ne_fixed (hfull : data.IsFull)
    (f : (topFree data hdata).incidence.Edge) :
    (topFree data hdata).incidence.edgeForm f ≠ .nonemptyEnd .fixed := by
  rw [toyCutOutput_edgeForm_eq]
  by_cases hcross : data.incidence.ToyCutCrosses (topAtoms data)
      (data.toyCutOutputEdgeOriginal hdata (topAtoms data) true f)
  · rw [ite_eq_left hcross]
    simp
  · rw [ite_eq_right hcross]
    exact (data.incidence.isFull_iff_no_fixedEnd.mp hfull) _

/-- **`N₂` is full** when the molecule is. -/
theorem topMolecule_isFull (hfull : data.IsFull) : (topMolecule data hdata).IsFull := by
  apply (isFull_iff_no_fixedEnd _).mpr
  intro e
  rw [toyCutOutput_edgeForm_eq, ite_eq_right (not_crosses_empty _ _)]
  exact topFree_edgeForm_ne_fixed data hdata hfull _

/-- **`N₂` has no empty end.** -/
theorem topMolecule_emptyEndEdges : (topMolecule data hdata).incidence.emptyEndEdges = ∅ :=
  MoleculeData.section15Residual_fixed_noEmpty (topFree data hdata)
    (topFree_wellFormed data hdata) ∅

/-- **`N₂` is a C-molecule** when the top layer consists of C-atoms. -/
theorem topMolecule_isCMolecule (hC : data.incidence.IsCAtomSet (topAtoms data)) :
    (topMolecule data hdata).IsCMolecule := fun a =>
  hC _ (atomEquiv_mem data hdata a)

/-! ## Native components -/

private theorem filter_empty_false (M : RawIncidence) :
    (Finset.univ.filter fun a : M.Atom => decide (a ∈ (∅ : Finset M.Atom)) = false) =
      Finset.univ := by
  ext a
  simp

private theorem filter_mem_true (M : RawIncidence) (A : Finset M.Atom) :
    (Finset.univ.filter fun a : M.Atom => decide (a ∈ A) = true) = A := by
  ext a
  simp

private theorem bondComponentNumber_eq_natCard (M : RawIncidence) (A : Finset M.Atom) :
    M.bondComponentNumber A = Nat.card (M.BondComponent A) := by
  unfold RawIncidence.bondComponentNumber
  exact Fintype.card_eq_nat_card

/-- The native components of `N₂` are the bond components of `Mℓ`. -/
theorem moleculeComponent_card :
    Nat.card (topMolecule data hdata).incidence.MoleculeComponent =
      data.incidence.bondComponentNumber (topAtoms data) := by
  have components := MoleculeData.section10_toyFixedOutput_componentEquiv (topFree data hdata)
    (topFree_wellFormed data hdata) ∅
  have second := (topFree data hdata).toyCutOutput_bondComponentNumber
    (topFree_wellFormed data hdata) ∅ false
  have first := data.toyCutOutput_bondComponentNumber hdata (topAtoms data) true
  rw [filter_empty_false] at second
  rw [filter_mem_true] at first
  rw [← Nat.card_congr components, ← bondComponentNumber_eq_natCard, second, first]

/-- **One native component** when the top layer is bond-connected and
nonempty, as Definition 3.20(4) states for `Mℓ`. -/
theorem moleculeComponent_card_eq_one
    (connected : data.incidence.bondComponentNumber (topAtoms data) ≤ 1)
    (nonempty : (topAtoms data).Nonempty) :
    Nat.card (topMolecule data hdata).incidence.MoleculeComponent = 1 := by
  rw [moleculeComponent_card]
  obtain ⟨a, ha⟩ := nonempty
  have positive : 0 < data.incidence.bondComponentNumber (topAtoms data) := by
    rw [bondComponentNumber_eq_natCard]
    haveI : Nonempty (data.incidence.BondComponent (topAtoms data)) :=
      ⟨data.incidence.atomBondComponent (topAtoms data) ⟨a, ha⟩⟩
    exact Nat.card_pos
  omega

/-- The same from the truncation top clause of Definition 3.20(4). -/
theorem moleculeComponent_card_eq_one_of_topClause
    (top : data.TopLayerConnectedApartFromEmptyRootLines)
    (nonempty : (topAtoms data).Nonempty) :
    Nat.card (topMolecule data hdata).incidence.MoleculeComponent = 1 :=
  moleculeComponent_card_eq_one data hdata top.1 nonempty

theorem subsingleton_moleculeComponent
    (connected : data.incidence.bondComponentNumber (topAtoms data) ≤ 1)
    (nonempty : (topAtoms data).Nonempty) :
    Subsingleton (topMolecule data hdata).incidence.MoleculeComponent := by
  have hone := moleculeComponent_card_eq_one data hdata connected nonempty
  obtain ⟨unique⟩ := Nat.card_eq_one_iff_unique.mp hone
  exact unique

/-! ## The reader `ψ` -/

/-- **The all-edge reader `ψ`**: copy every original edge phase and atom time
to `N₂`, through the two actual cut readers. -/
def reader (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d (topMolecule data hdata).incidence :=
  (topFree data hdata).toyCutOutputReader (topFree_wellFormed data hdata) ∅ false d ∘
    data.toyCutOutputReader hdata (topAtoms data) true d

/-- The reader is literal coordinate copying through the two decoders. -/
theorem reader_apply (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    reader data hdata d z =
      (fun e => z.1 (edgeOriginal data hdata e), fun a => z.2 (atomEquiv data hdata a).1) :=
  rfl

/-- Coordinate copying along edge and atom maps is measurable. -/
theorem measurable_coordinateCopy {d : ℕ} {M N : RawIncidence} (f : N.Edge → M.Edge)
    (g : N.Atom → M.Atom) :
    Measurable (fun z : Definition73AllEdgeRealAssociatedVariables d M =>
      ((fun e => z.1 (f e), fun a => z.2 (g a)) :
        Definition73AllEdgeRealAssociatedVariables d N)) :=
  (Measurable.of_eval fun e => (measurable_pi_apply (f e)).comp measurable_fst).prodMk
    (Measurable.of_eval fun a => (measurable_pi_apply (g a)).comp measurable_snd)

/-- Each actual cut reader is measurable. -/
theorem measurable_toyCutOutputReader (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) (d : ℕ) :
    Measurable (data.toyCutOutputReader hdata A side d) :=
  measurable_coordinateCopy (data.toyCutOutputEdgeOriginal hdata A side)
    (fun a => (data.toyCutOutputAtoms hdata A side a).val)

theorem measurable_reader (d : ℕ) : Measurable (reader data hdata d) :=
  (measurable_toyCutOutputReader (topFree data hdata) (topFree_wellFormed data hdata) ∅ false d).comp
    (measurable_toyCutOutputReader data hdata (topAtoms data) true d)

/-- At a port of `N₂` the reader returns the phase and time of the same
original port. -/
theorem reader_port (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (p : (topMolecule data hdata).incidence.Port) :
    (reader data hdata d z).1 ((topMolecule data hdata).incidence.portEdge p) =
        z.1 (data.incidence.portEdge (portEquiv data hdata p).1) ∧
      (reader data hdata d z).2 ((topMolecule data hdata).incidence.portAtom p) =
        z.2 (data.incidence.portAtom (portEquiv data hdata p).1) := by
  have read := port_incidence data hdata p
  refine ⟨?_, ?_⟩
  · show z.1 (edgeOriginal data hdata ((topMolecule data hdata).incidence.portEdge p)) = _
    rw [read.2.2]
  · show z.2 (atomEquiv data hdata ((topMolecule data hdata).incidence.portAtom p)).1 = _
    rw [read.1]

/-- **Reader agreement.**  The full real/all-edge equivalence used by
Proposition 15.1 is literally the one used by GAIN's interface. -/
theorem toyFullRealAssociatedReaderEquiv_eq {M : RawIncidence} (hfull : M.IsFull) (d : ℕ) :
    M.toyFullRealAssociatedReaderEquiv hfull d =
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull :=
  rfl

/-- The real-variable reader: original real associated variables to those of
`N₂`, through the two full charts and `ψ`. -/
def realReader (hfull : data.IsFull) (d : ℕ) :
    Definition73RealAssociatedVariables d data.incidence →
      Definition73RealAssociatedVariables d (topMolecule data hdata).incidence :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (topMolecule_isFull data hdata hfull)).symm ∘
    reader data hdata d ∘ definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull

theorem measurable_realReader (hfull : data.IsFull) (d : ℕ) :
    Measurable (realReader data hdata hfull d) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (topMolecule_isFull data hdata hfull)).symm.measurable.comp
    ((measurable_reader data hdata d).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable)

/-- The real reader commutes with the two all-edge charts. -/
theorem realReader_chart (hfull : data.IsFull) (d : ℕ)
    (z : Definition73RealAssociatedVariables d data.incidence) :
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (topMolecule_isFull data hdata hfull) (realReader data hdata hfull d z) =
      reader data hdata d (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull z) := by
  unfold realReader
  simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]

/-! ## The base correspondence with the legacy first cut -/

/-- **Definition 8.3(2a) on the top layer**, on raw incidence data with layers.
For a port of a top-layer atom, when the top layer consists of C-atoms, the
piece form after cutting the top layer as free is the native one: free on an
edge that crosses the top layer, the original form otherwise. -/
theorem piecePortForm_univ_top (M : RawIncidence) (layers : LayerData M)
    (hpath : M.LinePathWellFormed) (hlayer : layers.WellFormed)
    (hC : M.IsCAtomSet (layers.atomsAt layers.bounds.top)) {p : M.Port}
    (hp : M.portAtom p ∈ layers.atomsAt layers.bounds.top) :
    M.piecePortForm Finset.univ (layers.atomsAt layers.bounds.top) p =
      if M.ToyCutCrosses (layers.atomsAt layers.bounds.top) (M.portEdge p) then
        .nonemptyEnd .free
      else M.edgeForm (M.portEdge p) := by
  classical
  have topLayer : ∀ x : M.Atom, x ∈ layers.atomsAt layers.bounds.top ↔
      (layers.atomLayer x).1 = layers.bounds.ellHi := by
    intro x
    rw [LayerData.mem_atomsAt]
    constructor
    · intro hx
      rw [hx]
      rfl
    · intro hx
      exact Subtype.ext hx
  by_cases hcross : M.ToyCutCrosses (layers.atomsAt layers.bounds.top) (M.portEdge p)
  · rw [ite_eq_left hcross]
    obtain ⟨_, ⟨q, hqe, hqA⟩⟩ := hcross
    -- the other port lies outside the top layer, hence `p` is a bottom port
    have hqp : q ≠ p := fun hEq => hqA (hEq ▸ hp)
    have hside : M.portSide q ≠ M.portSide p := fun hEq =>
      hqp (M.eq_of_portEdge_eq_of_portSide_eq hpath hqe hEq)
    have hpBottom : M.portSide p = .bottom := by
      cases hps : M.portSide p with
      | bottom => rfl
      | top =>
          exfalso
          have hqs : M.portSide q = .bottom := by
            cases hqs : M.portSide q with
            | bottom => rfl
            | top => exact absurd (hqs.trans hps.symm) hside
          have hvia : M.ParentVia (M.portEdge p) (M.portAtom q) (M.portAtom p) :=
            M.parentVia_of_edgeAtAtomOnSide hpath
              ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hqs, hqe⟩)
              ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hps, rfl⟩)
          have hle := hlayer.parentLayersMonotone ⟨M.portEdge p, hvia⟩
          have hupper := AtomLayer.le_upper (layers.atomLayer (M.portAtom q))
          have hpTop := (topLayer (M.portAtom p)).mp hp
          exact hqA ((topLayer _).mpr (by omega))
    have hqTop : M.portSide q = .top := by
      cases hqs : M.portSide q with
      | top => rfl
      | bottom => exact absurd (hqs.trans hpBottom.symm) hside
    have hqBelow : (layers.atomLayer (M.portAtom q)).1 < layers.bounds.ellHi := by
      have hvia : M.ParentVia (M.portEdge p) (M.portAtom p) (M.portAtom q) :=
        M.parentVia_of_edgeAtAtomOnSide hpath
          ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hpBottom, rfl⟩)
          ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hqTop, hqe⟩)
      have hle := hlayer.parentLayersMonotone ⟨M.portEdge p, hvia⟩
      have hpTop := (topLayer (M.portAtom p)).mp hp
      have hne : (layers.atomLayer (M.portAtom q)).1 ≠ layers.bounds.ellHi :=
        fun hEq => hqA ((topLayer _).mpr hEq)
      omega
    have hqEdge : M.EdgeAtAtomOnSide (M.portAtom q) .top (M.portEdge p) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hqTop, hqe⟩
    have hbroken : ¬ M.SegmentIntact (layers.atomsAt layers.bounds.top) (M.portEdge p) :=
      fun hint => hqA (hint (hqe ▸ M.portAtom_mem_segmentAtoms q))
    refine M.piecePortForm_eq_free (M.segmentIntact_univ _) hbroken ?_
    rintro ⟨t, htA, _, hsees⟩
    rcases hsees with ⟨_, low, hlow, hchain⟩ | ⟨htop, _⟩
    · rcases Relation.ReflTransGen.cases_tail hchain with hEq | ⟨mid, hrest, hstep⟩
      · -- `t` is the other endpoint of the edge
        rw [← hEq] at hlow
        have htq : t = M.portAtom q := hpath.eq_atom_of_edgeAtAtomOnSide hlow hqEdge
        exact hqA (htq ▸ htA)
      · obtain ⟨o, _, hserial⟩ := hstep
        have hoq : o = M.portAtom q := hpath.eq_atom_of_edgeAtAtomOnSide hserial.2.1 hqEdge
        have hprec : M.Precedes t (M.portAtom q) :=
          M.precedes_of_chain hpath hlow hrest (hoq ▸ hserial.1)
        have hle := hlayer.atomLayer_le_of_precedes hprec
        have htTop := (topLayer t).mp htA
        omega
    · exact absurd (htop.symm.trans hpBottom) (by simp)
  · rw [ite_eq_right hcross]
    -- every port of the edge lies in the top layer
    have hall : ∀ r : M.Port, M.portEdge r = M.portEdge p →
        M.portAtom r ∈ layers.atomsAt layers.bounds.top := by
      intro r hr
      by_contra hrA
      exact hcross ⟨⟨p, rfl, hp⟩, ⟨r, hr, hrA⟩⟩
    have hnoO : ∀ o : M.Atom, ∀ side : Side, M.EdgeAtAtomOnSide o side (M.portEdge p) →
        M.atomKind o ≠ .O := by
      intro o side hoe hO
      obtain ⟨r, hro, _, hre⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hoe
      have hrA := hall r hre
      rw [hro] at hrA
      rw [hC o hrA] at hO
      exact AtomKind.noConfusion hO
    have hint : M.SegmentIntact (layers.atomsAt layers.bounds.top) (M.portEdge p) := by
      intro x hx
      obtain ⟨r, hrx, hseg⟩ := (M.mem_segmentAtoms _ x).mp hx
      rcases M.reflTransGen_oSerialNext_total hpath hseg with hforward | hbackward
      · rcases Relation.ReflTransGen.cases_head hforward with hEq | ⟨g, hstep, _⟩
        · exact hrx ▸ hall r hEq.symm
        · obtain ⟨o, hO, hserial⟩ := hstep
          exact absurd hO (hnoO o .bottom hserial.1)
      · rcases Relation.ReflTransGen.cases_tail hbackward with hEq | ⟨g, _, hstep⟩
        · exact hrx ▸ hall r hEq.symm
        · obtain ⟨o, hO, hserial⟩ := hstep
          exact absurd hO (hnoO o .top hserial.2.1)
    exact M.piecePortForm_of_inside (M.segmentIntact_univ _) hint

/-- The same on the top layer of a well-formed molecule. -/
theorem piecePortForm_univ_topAtoms (h : data.WellFormed)
    (hC : data.incidence.IsCAtomSet (topAtoms data)) {p : data.incidence.Port}
    (hp : data.incidence.portAtom p ∈ topAtoms data) :
    data.incidence.piecePortForm Finset.univ (topAtoms data) p =
      if data.incidence.ToyCutCrosses (topAtoms data) (data.incidence.portEdge p) then
        .nonemptyEnd .free
      else data.incidence.edgeForm (data.incidence.portEdge p) :=
  piecePortForm_univ_top data.incidence data.layers h.linePathWellFormed h.layerWellFormed hC hp

/-- **The base correspondence.**  At every port of `N₂` the edge form is the
form of the same original port in the legacy component
`(whole M).piece (atomsAt top)` produced by the first cut of the Chapter 15
word (Definition 8.3), for a well-formed full molecule whose top layer
consists of C-atoms. -/
theorem port_edgeForm_eq_piece_portForm (hfull : data.IsFull)
    (hC : data.incidence.IsCAtomSet (topAtoms data))
    (p : (topMolecule data hdata).incidence.Port) :
    (topMolecule data hdata).incidence.edgeForm ((topMolecule data hdata).incidence.portEdge p) =
      ((CutComponent.whole data.incidence).piece (topAtoms data)).portForm
        (portEquiv data hdata p).1 := by
  rw [port_edgeForm, CutComponent.whole,
    CutComponent.piece_remainderOf_portForm data.incidence hdata.linePathWellFormed
      hdata.parentAcyclic (data.incidence.isRegular_of_isFull hfull) Finset.univ (topAtoms data)
      (portEquiv data hdata p).2,
    piecePortForm_univ_topAtoms data hdata hC (portEquiv data hdata p).2]

/-! ## Recollision number -/

/-- A bond of `N₂` reads an original bond between top-layer atoms. -/
theorem parentVia_original {e : (topMolecule data hdata).incidence.Edge}
    {a b : (topMolecule data hdata).incidence.Atom}
    (hvia : (topMolecule data hdata).incidence.ParentVia e a b) :
    data.incidence.ParentVia (edgeOriginal data hdata e)
      (atomEquiv data hdata a).1 (atomEquiv data hdata b).1 := by
  obtain ⟨hbond, ha, hb⟩ := hvia
  obtain ⟨r, hra, hrs, hre⟩ := ((topMolecule data hdata).incidence.edgeAtAtomOnSide_iff _ _ _).mp ha
  obtain ⟨s, hsa, hss, hse⟩ := ((topMolecule data hdata).incidence.edgeAtAtomOnSide_iff _ _ _).mp hb
  have readR := port_incidence data hdata r
  have readS := port_incidence data hdata s
  refine ⟨?_, ?_, ?_⟩
  · have hform := port_edgeForm data hdata r
    rw [hre, hbond] at hform
    by_cases hcross : data.incidence.ToyCutCrosses (topAtoms data)
        (data.incidence.portEdge (portEquiv data hdata r).1)
    · rw [ite_eq_left hcross] at hform
      exact absurd hform (by simp)
    · rw [ite_eq_right hcross] at hform
      rw [← hre, readR.2.2]
      exact hform.symm
  · refine (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨(portEquiv data hdata r).1, ?_, readR.2.1.symm.trans hrs, ?_⟩
    · rw [← readR.1, hra]
    · rw [← readR.2.2, hre]
  · refine (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨(portEquiv data hdata s).1, ?_, readS.2.1.symm.trans hss, ?_⟩
    · rw [← readS.1, hsa]
    · rw [← readS.2.2, hse]

/-- **The bonds of `N₂` are the bonds of `Mℓ`**, counted with multiplicity. -/
theorem bondNumberWithin_eq (o₂ : (topMolecule data hdata).incidence.BondOrientationWellFormed)
    (o : data.incidence.BondOrientationWellFormed) :
    (topMolecule data hdata).incidence.bondNumberWithin o₂ Finset.univ =
      data.incidence.bondNumberWithin o (topAtoms data) := by
  classical
  set N := (topMolecule data hdata).incidence with hN
  set M := data.incidence with hM
  have hpath := hdata.linePathWellFormed
  have hall : N.bondsWithin o₂ Finset.univ = Finset.univ := by
    ext bond
    simp [RawIncidence.mem_bondsWithin]
  unfold RawIncidence.bondNumberWithin
  rw [hall]
  have hvia : ∀ bond : N.BondEdge, M.ParentVia (edgeOriginal data hdata bond.1)
      (atomEquiv data hdata (o₂.parentAtom bond)).1 (atomEquiv data hdata (o₂.childAtom bond)).1 :=
    fun bond => parentVia_original data hdata (o₂.parentVia_endpoints bond)
  refine Finset.card_bij (fun bond _ => (⟨edgeOriginal data hdata bond.1, (hvia bond).1⟩ :
    M.BondEdge)) ?_ ?_ ?_
  · intro bond _
    rw [RawIncidence.mem_bondsWithin]
    have hparent := o.eq_parentAtom_of_parentVia (hvia bond)
    have hchild := o.eq_childAtom_of_parentVia (hvia bond)
    exact ⟨hparent ▸ atomEquiv_mem data hdata _, hchild ▸ atomEquiv_mem data hdata _⟩
  · intro first _ second _ hsame
    have hedge : edgeOriginal data hdata first.1 = edgeOriginal data hdata second.1 :=
      congrArg Subtype.val hsame
    set r₁ := o₂.portOnSide first .bottom
    set r₂ := o₂.portOnSide second .bottom
    have read₁ := port_incidence data hdata r₁
    have read₂ := port_incidence data hdata r₂
    have he₁ : N.portEdge r₁ = first.1 := o₂.portEdge_portOnSide first .bottom
    have he₂ : N.portEdge r₂ = second.1 := o₂.portEdge_portOnSide second .bottom
    have hs₁ : N.portSide r₁ = .bottom := o₂.portSide_portOnSide first .bottom
    have hs₂ : N.portSide r₂ = .bottom := o₂.portSide_portOnSide second .bottom
    have horig : (portEquiv data hdata r₁).1 = (portEquiv data hdata r₂).1 := by
      apply M.eq_of_portEdge_eq_of_portSide_eq hpath
      · rw [← read₁.2.2, ← read₂.2.2, he₁, he₂, hedge]
      · rw [← read₁.2.1, ← read₂.2.1, hs₁, hs₂]
    have hr : r₁ = r₂ := (portEquiv data hdata).injective (Subtype.ext horig)
    apply Subtype.ext
    rw [← he₁, ← he₂, hr]
  · intro bond hmem
    rw [RawIncidence.mem_bondsWithin] at hmem
    set R := o.portOnSide bond .bottom with hR
    have hRA : M.portAtom R ∈ topAtoms data := hmem.1
    set r := (portEquiv data hdata).symm ⟨R, hRA⟩ with hr
    have hrR : (portEquiv data hdata r).1 = R := by
      rw [hr, Equiv.apply_symm_apply]
    have hRe : M.portEdge R = bond.1 := o.portEdge_portOnSide bond .bottom
    have hnoCross : ¬ M.ToyCutCrosses (topAtoms data) (M.portEdge R) := by
      rintro ⟨_, ⟨q, hqe, hqA⟩⟩
      apply hqA
      rw [hRe] at hqe
      cases hqs : M.portSide q with
      | bottom =>
          have hqR : q = R := M.eq_of_portEdge_eq_of_portSide_eq hpath
            (hqe.trans hRe.symm) (hqs.trans (o.portSide_portOnSide bond .bottom).symm)
          exact hqR ▸ hRA
      | top =>
          have hqT : q = o.portOnSide bond .top := M.eq_of_portEdge_eq_of_portSide_eq hpath
            (hqe.trans (o.portEdge_portOnSide bond .top).symm)
            (hqs.trans (o.portSide_portOnSide bond .top).symm)
          exact hqT ▸ hmem.2
    have hform : N.edgeForm (N.portEdge r) = .bond := by
      rw [port_edgeForm data hdata r, hrR, ite_eq_right hnoCross, hRe]
      exact bond.2
    refine ⟨⟨N.portEdge r, hform⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    change edgeOriginal data hdata (N.portEdge r) = bond.1
    rw [(port_incidence data hdata r).2.2, hrR, hRe]

/-- **The recollision number of `N₂` is that of `Mℓ`** (Definition 3.13). -/
theorem recollisionNumber_eq
    (o₂ : (topMolecule data hdata).incidence.BondOrientationWellFormed)
    (o : data.incidence.BondOrientationWellFormed) :
    (topMolecule data hdata).incidence.recollisionNumber o₂ Finset.univ =
      data.incidence.recollisionNumber o (topAtoms data) := by
  unfold RawIncidence.recollisionNumber
  have hbonds := bondNumberWithin_eq data hdata o₂ o
  have hcard : (Finset.univ : Finset (topMolecule data hdata).incidence.Atom).card =
      (topAtoms data).card := by
    rw [Finset.card_univ, Fintype.card_congr (atomEquiv data hdata), Fintype.card_coe]
  have hcomponents : (topMolecule data hdata).incidence.bondComponentNumber Finset.univ =
      data.incidence.bondComponentNumber (topAtoms data) := by
    rw [← moleculeComponent_card data hdata, bondComponentNumber_eq_natCard]
    exact Nat.card_congr (MoleculeData.section10_toyFixedOutput_componentEquiv (topFree data hdata)
      (topFree_wellFormed data hdata) ∅)
  rw [hbonds, hcard, hcomponents]

end TopMolecule

end
end Boltzmann.Estimates.Section15QuantitativeTree
