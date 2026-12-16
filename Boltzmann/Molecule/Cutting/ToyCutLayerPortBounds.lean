module

public import Boltzmann.Molecule.Cutting.ToyCutOperationPorts
public import Boltzmann.Molecule.Cutting.ToyCutRawForms

/-!
# Original port layers and unchanged cut-edge forms outside a layer window

A top port can only share its edge with an atom in the same or a higher
layer; a bottom port can only share it with an atom in the same or a lower
layer. These statements use actual incidences and the original parent-layer
monotonicity. They do not assert an atom at the other end of a free end.

The actual output form formula retains the original port decoder and the
literal free/fixed side. It applies to the complete output with its new
serial-component line carrier, without identifying old and new lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace LayerData

/-- Every other port of a top-port edge belongs to an atom in a layer no
lower than that top-port atom. Same-side incidences name the same atom. -/
theorem toy_atomLayer_le_of_top_port_edge {M : RawIncidence} (layers : LayerData M)
    (hpath : M.LinePathWellFormed) (hmono : layers.ParentLayersMonotone)
    (p q : M.Port) (hp : M.portSide p = .top) (he : M.portEdge q = M.portEdge p) :
    (layers.atomLayer (M.portAtom p)).val ≤ (layers.atomLayer (M.portAtom q)).val := by
  have hpinc : M.EdgeAtAtomOnSide (M.portAtom p) .top (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩
  cases hq : M.portSide q with
  | top =>
      have hqinc : M.EdgeAtAtomOnSide (M.portAtom q) .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hq, he⟩
      rw [hpath.eq_atom_of_edgeAtAtomOnSide hpinc hqinc]
  | bottom =>
      have hqinc : M.EdgeAtAtomOnSide (M.portAtom q) .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hq, he⟩
      exact hmono ⟨M.portEdge p, M.parentVia_of_edgeAtAtomOnSide hpath hqinc hpinc⟩

/-- Every other port of a bottom-port edge belongs to an atom in a layer
no higher than that bottom-port atom. No new endpoint is postulated. -/
theorem toy_atomLayer_le_of_bottom_port_edge {M : RawIncidence} (layers : LayerData M)
    (hpath : M.LinePathWellFormed) (hmono : layers.ParentLayersMonotone)
    (p q : M.Port) (hp : M.portSide p = .bottom) (he : M.portEdge q = M.portEdge p) :
    (layers.atomLayer (M.portAtom q)).val ≤ (layers.atomLayer (M.portAtom p)).val := by
  have hpinc : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩
  cases hq : M.portSide q with
  | top =>
      have hqinc : M.EdgeAtAtomOnSide (M.portAtom q) .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hq, he⟩
      exact hmono ⟨M.portEdge p, M.parentVia_of_edgeAtAtomOnSide hpath hpinc hqinc⟩
  | bottom =>
      have hqinc : M.EdgeAtAtomOnSide (M.portAtom q) .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, rfl, hq, he⟩
      rw [hpath.eq_atom_of_edgeAtAtomOnSide hpinc hqinc]

end LayerData

namespace MoleculeData

attribute [local instance] Classical.propDecidable

/-- The exact port-edge form of a genuine cut output, through its original
port decoder. The cut side is the actual Boolean output side. -/
theorem toyCutOutput_port_edgeForm (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (p : (data.toyCutOutput hdata A side).incidence.Port) :
    (data.toyCutOutput hdata A side).incidence.edgeForm
      ((data.toyCutOutput hdata A side).incidence.portEdge p) =
      if data.incidence.ToyCutCrosses A
          (data.incidence.portEdge (data.toyCutOutputPorts hdata A side p).val) then
        .nonemptyEnd (if side then .free else .fixed)
      else data.incidence.edgeForm
        (data.incidence.portEdge (data.toyCutOutputPorts hdata A side p).val) := by
  classical
  rw [RawIncidence.toyCutOutput_edgeForm,
    (data.incidence.toyCutOutput_port_incidence A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side p).2.2,
    RawIncidence.toyCutRaw_edgeForm, RawIncidence.toyCutRaw_portEdge_decode]
  have hs := (data.toyCutOutputPorts hdata A side p).property
  change data.incidence.toyCutPortSide A (data.toyCutOutputPorts hdata A side p).val = side at hs
  change (if data.incidence.ToyCutCrosses A
      (data.incidence.portEdge (data.toyCutOutputPorts hdata A side p).val) then
    .nonemptyEnd (if data.incidence.toyCutPortSide A
      (data.toyCutOutputPorts hdata A side p).val then .free else .fixed)
    else data.incidence.edgeForm
      (data.incidence.portEdge (data.toyCutOutputPorts hdata A side p).val)) = _
  rw [hs]

/-- A top port strictly above all cut atoms is not on a crossing edge. -/
theorem toyCut_not_crosses_of_top_above (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (k : ℕ)
    (hA : ∀ a ∈ A, (data.layers.atomLayer a).val ≤ k)
    (p : data.incidence.Port) (hp : data.incidence.portSide p = .top)
    (hlayer : k < (data.layers.atomLayer (data.incidence.portAtom p)).val) :
    ¬ data.incidence.ToyCutCrosses A (data.incidence.portEdge p) := by
  rintro ⟨⟨q, he, hq⟩, _⟩
  have hle := data.layers.toy_atomLayer_le_of_top_port_edge hdata.linePathWellFormed
    hdata.parentLayersMonotone p q hp he
  have hqle := hA _ hq
  omega

/-- A bottom port strictly below all cut atoms is not on a crossing edge. -/
theorem toyCut_not_crosses_of_bottom_below (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (k : ℕ)
    (hA : ∀ a ∈ A, k ≤ (data.layers.atomLayer a).val)
    (p : data.incidence.Port) (hp : data.incidence.portSide p = .bottom)
    (hlayer : (data.layers.atomLayer (data.incidence.portAtom p)).val < k) :
    ¬ data.incidence.ToyCutCrosses A (data.incidence.portEdge p) := by
  rintro ⟨⟨q, he, hq⟩, _⟩
  have hle := data.layers.toy_atomLayer_le_of_bottom_port_edge hdata.linePathWellFormed
    hdata.parentLayersMonotone p q hp he
  have hqle := hA _ hq
  omega

end MoleculeData
end Boltzmann.Molecule
