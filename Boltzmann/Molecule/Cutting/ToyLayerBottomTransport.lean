module

public import Boltzmann.Molecule.Cutting.ToyLayerBottomDescent

/-!
# Prefix connection and cyclic-component transport

All paths stay in the literal half-open slab used by Definition 11.23.
The cyclic-component alternative records a positive rank in the component
met by the displayed line, not a cycle elsewhere in the molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace LayerData

variable {M : RawIncidence}

theorem toyConnectionAtoms_mono_upper (data : LayerData M)
    {lower first second : AtomLayer data.bounds} (hupper : first.1 ≤ second.1) :
    data.toyConnectionAtoms lower first ⊆ data.toyConnectionAtoms lower second := by
  intro atom ha
  have h := (data.mem_toyConnectionAtoms lower first atom).mp ha
  exact (data.mem_toyConnectionAtoms lower second atom).mpr ⟨h.1, h.2.trans_le hupper⟩

theorem toyConnectionAtoms_contains_layer (data : LayerData M)
    {layer upper : AtomLayer data.bounds} (hlayer : layer.1 < upper.1) :
    data.atomsAt layer ⊆ data.toyConnectionAtoms data.bounds.bottom upper := by
  intro atom ha
  have heq := (data.mem_atomsAt layer atom).mp ha
  apply (data.mem_toyConnectionAtoms _ _ atom).mpr
  exact ⟨(data.atomLayer atom).lower_le, by rw [heq]; exact hlayer⟩

theorem toyConnection_linesConnectedVia_trans (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (lower upper : AtomLayer data.bounds) {first middle last : M.Line}
    (hfirst : M.LinesConnectedVia (data.toyConnectionAtoms lower upper) first middle)
    (hlast : M.LinesConnectedVia (data.toyConnectionAtoms lower upper) middle last) :
    M.LinesConnectedVia (data.toyConnectionAtoms lower upper) first last := by
  apply data.toy_linesConnectedVia_trans_of_layer_convex hdata hpath _ ?_ hfirst hlast
  intro first last middle hf hl hlo hhi
  have hf' := (data.mem_toyConnectionAtoms lower upper first).mp hf
  have hl' := (data.mem_toyConnectionAtoms lower upper last).mp hl
  exact (data.mem_toyConnectionAtoms lower upper middle).mpr
    ⟨hf'.1.trans hlo, hhi.trans_lt hl'.2⟩

theorem toyLayer_linesConnectedVia_trans (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (layer : AtomLayer data.bounds) {first middle last : M.Line}
    (hfirst : M.LinesConnectedVia (data.atomsAt layer) first middle)
    (hlast : M.LinesConnectedVia (data.atomsAt layer) middle last) :
    M.LinesConnectedVia (data.atomsAt layer) first last := by
  apply data.toy_linesConnectedVia_trans_of_layer_convex hdata hpath _ ?_ hfirst hlast
  intro first last middle hf hl hlo hhi
  have hf' := congrArg Subtype.val ((data.mem_atomsAt layer first).mp hf)
  have hl' := congrArg Subtype.val ((data.mem_atomsAt layer last).mp hl)
  apply (data.mem_atomsAt layer middle).mpr
  apply Subtype.ext
  omega

/-- Following an actual connection reaches the same cyclic component. -/
theorem toyConnection_cycle_transport (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) {first second : M.Line}
    (hconn : M.LinesConnectedVia (data.toyConnectionAtoms lower upper) first second)
    (hcycle : ∃ component : (M.inducedBondMultigraph orientation
        (data.toyConnectionAtoms lower upper)).Component,
      data.LineMeetsToyComponent orientation (data.toyConnectionAtoms lower upper) component second ∧
        0 < ((M.inducedBondMultigraph orientation
          (data.toyConnectionAtoms lower upper)).componentSubgraph component).circuitRank) :
    ∃ component : (M.inducedBondMultigraph orientation
        (data.toyConnectionAtoms lower upper)).Component,
      data.LineMeetsToyComponent orientation (data.toyConnectionAtoms lower upper) component first ∧
        0 < ((M.inducedBondMultigraph orientation
          (data.toyConnectionAtoms lower upper)).componentSubgraph component).circuitRank := by
  obtain ⟨a, b, ha, hb, hal, hbl, hab⟩ := hconn
  obtain ⟨component, ⟨c, hc, hcl⟩, hcycle⟩ := hcycle
  have hbc := data.toyConnection_sameLine_connected hdata hpath lower upper second
    ⟨b, hb⟩ c hbl hcl
  have hac := Relation.EqvGen.trans _ _ _ hab hbc
  have hcomp := ((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mpr
    ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr hac)
  exact ⟨component, ⟨⟨a, ha⟩, hcomp.trans hc, hal⟩, hcycle⟩

/-- An actual connection to a different displayed crossing contributes to
the existing v-star carrier. -/
theorem toyCrossingConnected_of_linesConnectedVia (data : LayerData M)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (crossings : Finset M.Line) {first second : M.Line}
    (hsecond : second ∈ crossings) (hne : second ≠ first)
    (hconn : M.LinesConnectedVia A first second) :
    data.ToyCrossingConnected orientation A crossings first := by
  obtain ⟨a, b, ha, hb, hal, hbl, hab⟩ := hconn
  let graph := M.inducedBondMultigraph orientation A
  have hcomp := (graph.componentOf_eq_iff ⟨a, ha⟩ ⟨b, hb⟩).mpr
    ((M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mpr hab)
  exact ⟨graph.componentOf ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl, hal⟩,
    Or.inl ⟨second, hsecond, hne, ⟨⟨b, hb⟩, hcomp.symm, hbl⟩⟩⟩

end LayerData

namespace MoleculeData

variable (data : MoleculeData) (hdata : data.WellFormed)

/-- One upward step uses exactly clause B's two alternatives: a genuine
within-layer connection, or the unchanged original crossing identity. -/
theorem toy_crossing_ascends_one
    {previous current : AtomLayer data.layers.bounds}
    (hprevious : previous.1 + 1 = current.1)
    (hclause : data.Definition320ClauseBAt hdata current)
    {line : data.incidence.Line} (hline : line ∈ data.layers.linesCrossingAt previous) :
    ∃ root ∈ data.layers.linesCrossingAt current,
      line = root ∨ data.incidence.LinesConnectedVia (data.layers.atomsAt current) line root := by
  have hc := (data.layers.lineCrossesAt_iff_endpointIndex line previous).mp
    ((data.layers.mem_linesCrossingAt previous line).mp hline)
  have ho : line ∈ data.layers.linesOccurringAt current := by
    apply (data.layers.mem_linesOccurringAt current line).mpr
    apply (data.layers.lineOccursAt_iff_endpointIndex line current).mpr
    exact ⟨by omega, by omega⟩
  rcases hclause.1 line ho with ⟨root, hroot, hconn⟩ | hroot
  · exact ⟨root, hroot, Or.inr hconn⟩
  · exact ⟨line, hroot, Or.inl rfl⟩

end MoleculeData

end
end Boltzmann.Molecule
