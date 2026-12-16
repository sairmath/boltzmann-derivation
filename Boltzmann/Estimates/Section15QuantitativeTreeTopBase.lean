module

public import Boltzmann.Estimates.Section15QuantitativeTreeTopMolecule
public import Boltzmann.Estimates.Section15QuantitativeTreeNativeLegacy

/-!
# Section 15 trees: the top layer as a base correspondence

Source: arXiv:2408.07818v3, Definition 3.20(4) (printed page 32: the layer
`Mℓ` "has only C-atoms"), Definition 8.3 and Remark 8.6 (printed pages
68--70), and page 178 ("first cut `Mℓ` as free, then cut it using
Proposition 15.1").

A maximal ov-segment passes serially only through O-atoms.  In a layered
molecule whose top layer `Mℓ` consists of C-atoms, no O-atom sits on the
segment of a port of `Mℓ` at the top layer, and every O-atom below sees only
atoms strictly below the top (parents never lie in lower layers).  Hence the
atoms of `Mℓ` on the segment of a port of `Mℓ`, and the atoms of `Mℓ` that
port sees, are those of the other port of its own edge
(`mem_segmentAtoms_top_iff`, `seesAtom_top_iff`).

With this locality, the standalone top molecule `N₂` and the top layer of
the molecule form a `BaseCorrespondence` (`topBase`): atoms, ports, sides,
kinds and edges are decoded by the actual cut decoders, two ports of `N₂`
share an edge exactly when their original ports do (`portEdge_eq_iff`), and the
forms of `N₂` are the legacy forms of the first piece `(whole M).piece Mℓ`.

Nonclaims: nothing is said about the native source of Proposition 15.1, the
class removal or a word; nothing about Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

namespace TopMolecule

/-! ## Locality of the top layer -/

section Locality

variable {M : RawIncidence} (layers : LayerData M) (hpath : M.LinePathWellFormed)
  (hlayer : layers.WellFormed) (hC : M.IsCAtomSet (layers.atomsAt layers.bounds.top))

theorem mem_top_iff (x : M.Atom) :
    x ∈ layers.atomsAt layers.bounds.top ↔ (layers.atomLayer x).1 = layers.bounds.ellHi := by
  rw [LayerData.mem_atomsAt]
  constructor
  · intro hx
    rw [hx]
    rfl
  · intro hx
    exact Subtype.ext hx

include hC in
theorem not_O_of_top {o : M.Atom} (ho : o ∈ layers.atomsAt layers.bounds.top) :
    M.atomKind o ≠ .O := fun hO => by
  rw [hC o ho] at hO
  exact AtomKind.noConfusion hO

include hpath hlayer hC in
/-- **The segment of a port of the top layer meets the top layer only on its
own edge.** -/
theorem segment_local {p : M.Port} (hp : M.portAtom p ∈ layers.atomsAt layers.bounds.top)
    {f : M.Edge} (hf : M.SameMaximalOvSegment (M.portEdge p) f) {r : M.Port}
    (hr : M.portEdge r = f) (hrT : M.portAtom r ∈ layers.atomsAt layers.bounds.top) :
    f = M.portEdge p := by
  have hpTop := (mem_top_iff layers _).mp hp
  rcases M.reflTransGen_oSerialNext_total hpath hf with hup | hdown
  · rcases Relation.ReflTransGen.cases_head hup with hEq | ⟨g, hstep, _⟩
    · exact hEq.symm
    · exfalso
      obtain ⟨o, hO, hser⟩ := hstep
      cases hps : M.portSide p with
      | bottom =>
          have hop : o = M.portAtom p := hpath.eq_atom_of_edgeAtAtomOnSide hser.1
            ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hps, rfl⟩)
          exact not_O_of_top layers hC hp (hop ▸ hO)
      | top =>
          have hvia : M.ParentVia (M.portEdge p) o (M.portAtom p) :=
            M.parentVia_of_edgeAtAtomOnSide hpath hser.1
              ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hps, rfl⟩)
          have hle := hlayer.parentLayersMonotone ⟨_, hvia⟩
          have hupper := AtomLayer.le_upper (layers.atomLayer o)
          exact not_O_of_top layers hC ((mem_top_iff layers o).mpr (by omega)) hO
  · rcases Relation.ReflTransGen.cases_tail hdown with hEq | ⟨g, hrest, hstep⟩
    · exact hEq.symm
    · exfalso
      obtain ⟨o, hO, hser⟩ := hstep
      cases hps : M.portSide p with
      | top =>
          have hop : o = M.portAtom p := hpath.eq_atom_of_edgeAtAtomOnSide hser.2.1
            ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hps, rfl⟩)
          exact not_O_of_top layers hC hp (hop ▸ hO)
      | bottom =>
          have hoT : o ∉ layers.atomsAt layers.bounds.top := fun ho =>
            not_O_of_top layers hC ho hO
          have hoNe : (layers.atomLayer o).1 ≠ layers.bounds.ellHi := fun h =>
            hoT ((mem_top_iff layers o).mpr h)
          have hoLe := AtomLayer.le_upper (layers.atomLayer o)
          have hrTop := (mem_top_iff layers _).mp hrT
          cases hrs : M.portSide r with
          | top =>
              have hprec := M.precedes_of_chain hpath
                ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, rfl, hrs, hr⟩) hrest hser.1
              have hle := hlayer.atomLayer_le_of_precedes hprec
              omega
          | bottom =>
              rcases Relation.ReflTransGen.cases_head hrest with hfg | ⟨h', hstep', _⟩
              · have hro : M.portAtom r = o := hpath.eq_atom_of_edgeAtAtomOnSide
                  ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, rfl, hrs, hr⟩) (by rw [hfg]; exact hser.1)
                exact hoT (hro ▸ hrT)
              · obtain ⟨o', hO', hser'⟩ := hstep'
                have hor : o' = M.portAtom r := hpath.eq_atom_of_edgeAtAtomOnSide hser'.1
                  ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, rfl, hrs, hr⟩)
                exact not_O_of_top layers hC hrT (hor ▸ hO')

include hpath hlayer hC in
/-- The atoms of the top layer on the segment of a port of the top layer are
those of the ports of its own edge. -/
theorem mem_segmentAtoms_top_iff {p : M.Port}
    (hp : M.portAtom p ∈ layers.atomsAt layers.bounds.top) {x : M.Atom}
    (hx : x ∈ layers.atomsAt layers.bounds.top) :
    x ∈ M.segmentAtoms (M.portEdge p) ↔ ∃ r, M.portEdge r = M.portEdge p ∧ M.portAtom r = x := by
  rw [M.mem_segmentAtoms]
  constructor
  · rintro ⟨r, hrx, hseg⟩
    exact ⟨r, segment_local layers hpath hlayer hC hp hseg rfl (hrx ▸ hx), hrx⟩
  · rintro ⟨r, hr, hrx⟩
    exact ⟨r, hrx, hr ▸ M.sameMaximalOvSegment_refl _⟩

include hpath hlayer hC in
/-- A port of the top layer sees an atom of the top layer exactly when that
atom carries the other port of its edge. -/
theorem seesAtom_top_iff {p : M.Port} (hp : M.portAtom p ∈ layers.atomsAt layers.bounds.top)
    {x : M.Atom} (hx : x ∈ layers.atomsAt layers.bounds.top) :
    M.SeesAtom p x ↔
      ∃ r, M.portEdge r = M.portEdge p ∧ M.portSide r ≠ M.portSide p ∧ M.portAtom r = x := by
  have hpTop := (mem_top_iff layers _).mp hp
  have hxTop := (mem_top_iff layers _).mp hx
  constructor
  · rintro (⟨hside, low, hlow, hchain⟩ | ⟨hside, high, hhigh, hchain⟩)
    · rcases Relation.ReflTransGen.cases_tail hchain with hEq | ⟨mid, hrest, hstep⟩
      · rw [← hEq] at hlow
        obtain ⟨r, hra, hrs, hre⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hlow
        exact ⟨r, hre, by rw [hrs, hside]; exact fun h => Side.noConfusion h, hra⟩
      · exfalso
        obtain ⟨o, hO, hser⟩ := hstep
        have hprec := M.precedes_of_chain hpath hlow hrest hser.1
        have hle := hlayer.atomLayer_le_of_precedes hprec
        have hoT : o ∉ layers.atomsAt layers.bounds.top := fun ho => not_O_of_top layers hC ho hO
        have hoNe : (layers.atomLayer o).1 ≠ layers.bounds.ellHi := fun h =>
          hoT ((mem_top_iff layers o).mpr h)
        have hoLe := AtomLayer.le_upper (layers.atomLayer o)
        omega
    · rcases Relation.ReflTransGen.cases_head hchain with hEq | ⟨g, hstep, _⟩
      · rw [← hEq] at hhigh
        obtain ⟨r, hra, hrs, hre⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hhigh
        exact ⟨r, hre, by rw [hrs, hside]; exact fun h => Side.noConfusion h, hra⟩
      · exfalso
        obtain ⟨o, hO, hser⟩ := hstep
        have hvia : M.ParentVia (M.portEdge p) o (M.portAtom p) :=
          M.parentVia_of_edgeAtAtomOnSide hpath hser.1
            ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩)
        have hle := hlayer.parentLayersMonotone ⟨_, hvia⟩
        have hupper := AtomLayer.le_upper (layers.atomLayer o)
        exact not_O_of_top layers hC ((mem_top_iff layers o).mpr (by omega)) hO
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

end Locality

/-! ## `N₂` as a base correspondence -/

variable (data : MoleculeData) (hdata : data.WellFormed)

/-- Two ports of `N₂` share an edge exactly when their original ports do. -/
theorem portEdge_eq_iff (q q' : (topMolecule data hdata).incidence.Port) :
    (topMolecule data hdata).incidence.portEdge q = (topMolecule data hdata).incidence.portEdge q' ↔
      data.incidence.portEdge (portEquiv data hdata q).1 =
        data.incidence.portEdge (portEquiv data hdata q').1 := by
  rw [(topFree data hdata).toyCutOutput_portEdge_eq_iff (topFree_wellFormed data hdata) ∅ false,
    data.toyCutOutput_portEdge_eq_iff hdata (topAtoms data) true]
  rfl

/-- A port of a top atom is the decoding of a port of `N₂`. -/
theorem exists_port_of_top (p : data.incidence.Port)
    (hp : data.incidence.portAtom p ∈ topAtoms data) :
    ∃ q, (portEquiv data hdata q).1 = p :=
  ⟨(portEquiv data hdata).symm ⟨p, hp⟩, by rw [Equiv.apply_symm_apply]⟩

theorem atomOf_portAtom (q : (topMolecule data hdata).incidence.Port) :
    (atomEquiv data hdata ((topMolecule data hdata).incidence.portAtom q)).1 =
      data.incidence.portAtom (portEquiv data hdata q).1 :=
  (port_incidence data hdata q).1

/-- **The top layer as a base correspondence** with its standalone molecule
`N₂`, for a full molecule whose top layer consists of C-atoms. -/
def topBase (hfull : data.IsFull) (hC : data.incidence.IsCAtomSet (topAtoms data)) :
    BaseCorrespondence (topMolecule data hdata) data.incidence (topAtoms data) where
  atomOf a := (atomEquiv data hdata a).1
  atomOf_injective _ _ h := (atomEquiv data hdata).injective (Subtype.ext h)
  atomOf_mem a := (atomEquiv data hdata a).2
  atomOf_surjOn x hx := ⟨(atomEquiv data hdata).symm ⟨x, hx⟩, by rw [Equiv.apply_symm_apply]⟩
  portOf q := (portEquiv data hdata q).1
  portOf_injective _ _ h := (portEquiv data hdata).injective (Subtype.ext h)
  portOf_surjOn p hp := exists_port_of_top data hdata p hp
  portAtom_eq q := atomOf_portAtom data hdata q
  portSide_eq q := (port_incidence data hdata q).2.1
  atomKind_eq _ := rfl
  edgeOf := edgeOriginal data hdata
  portEdge_eq q := (port_incidence data hdata q).2.2
  form_eq q := by
    rw [port_edgeForm_eq_piece_portForm data hdata hfull hC q, CutComponent.whole,
      CutComponent.piece_remainderOf_portForm data.incidence hdata.linePathWellFormed
        hdata.parentAcyclic (data.incidence.isRegular_of_isFull hfull) Finset.univ (topAtoms data)
        (portEquiv data hdata q).2]
  segment_iff q x hx := by
    rw [mem_segmentAtoms_top_iff data.layers hdata.linePathWellFormed hdata.layerWellFormed hC
      (portEquiv data hdata q).2 hx]
    constructor
    · rintro ⟨r, hr, hrx⟩
      obtain ⟨r', rfl⟩ := exists_port_of_top data hdata r (hrx ▸ hx)
      exact ⟨r', (portEdge_eq_iff data hdata r' q).mpr hr, by rw [atomOf_portAtom]; exact hrx⟩
    · rintro ⟨r, hr, hrx⟩
      exact ⟨(portEquiv data hdata r).1, (portEdge_eq_iff data hdata r q).mp hr,
        by rw [← atomOf_portAtom]; exact hrx⟩
  sees_iff q x hx := by
    have hN₂C : (topMolecule data hdata).incidence.IsCMolecule :=
      topMolecule_isCMolecule data hdata hC
    rw [seesAtom_top_iff data.layers hdata.linePathWellFormed hdata.layerWellFormed hC
      (portEquiv data hdata q).2 hx]
    constructor
    · rintro ⟨r, hr, hrs, hrx⟩
      obtain ⟨r', rfl⟩ := exists_port_of_top data hdata r (hrx ▸ hx)
      refine ⟨(topMolecule data hdata).incidence.portAtom r', by rw [atomOf_portAtom]; exact hrx, ?_⟩
      rw [cMolecule_seesAtom_iff hN₂C]
      refine ⟨r', (portEdge_eq_iff data hdata r' q).mpr hr, ?_, rfl⟩
      rw [(port_incidence data hdata r').2.1, (port_incidence data hdata q).2.1]
      exact hrs
    · rintro ⟨y, rfl, hsees⟩
      obtain ⟨r, hr, hrs, rfl⟩ := (cMolecule_seesAtom_iff hN₂C q y).mp hsees
      refine ⟨(portEquiv data hdata r).1, (portEdge_eq_iff data hdata r q).mp hr, ?_,
        (atomOf_portAtom data hdata r).symm⟩
      rw [← (port_incidence data hdata r).2.1, ← (port_incidence data hdata q).2.1]
      exact hrs

end TopMolecule

end
end Boltzmann.Estimates.Section15QuantitativeTree
