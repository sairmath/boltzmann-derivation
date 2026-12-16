module

public import Boltzmann.Molecule.Cutting.ToyCutLayerOutsideAtoms
public import Boltzmann.Molecule.Cutting.ToyCutLayerPortBounds

/-!
# Directed fixed-end conditions on the actual outside outputs

The high free output and saved low fixed remainder are obtained by cutting
the closed layer window and then its strict upper outside carrier. Original
fullness excludes fixed ends once the actual port decoders and parent-layer
monotonicity show that the relevant directed edges were never cut. A second
free-side crossing can only create a free end. No output fullness, original
line carrier, or unproved output condition is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem output_port_layer (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (p : (data.toyCutOutput hdata A side).incidence.Port) :
    (data.toyCutOutput hdata A side).layers.atomLayer
      ((data.toyCutOutput hdata A side).incidence.portAtom p) =
        data.layers.atomLayer (data.incidence.portAtom
          (data.toyCutOutputPorts hdata A side p).val) := by
  rw [data.toyCutOutput_atomLayer, (data.toyCutOutput_port_incidence hdata A side p).1]

/-- The actual high free output has no C-top fixed end, as required by UP.
This follows from original fullness, not a new output assumption. -/
theorem toyCutLayerOutside_free_noCTopFixedEnd (data : MoleculeData)
    (hdata : data.WellFormed) (hfull : data.IsFull)
    (lower upper : AtomLayer data.layers.bounds) :
    (data.toyCutSecondOutput hdata (data.layers.toySelectedAtoms lower upper)
      (data.layers.toyUpperAtoms upper data.layers.bounds.top) true).incidence.NoCTopFixedEnd := by
  let W := data.layers.toySelectedAtoms lower upper
  let H := data.layers.toyUpperAtoms upper data.layers.bounds.top
  let R := data.toyCutOutput hdata W false
  let hR := data.toyCutOutput_wellFormed hdata W false
  let S := data.toyCutRemainingSelection hdata W H
  intro p _ hp
  let q := (R.toyCutOutputPorts hR S true p).val
  let r := (data.toyCutOutputPorts hdata W false q).val
  have hq : R.incidence.portSide q = .top :=
    (R.toyCutOutput_port_incidence hR S true p).2.1.symm.trans hp
  have hr : data.incidence.portSide r = .top :=
    (data.toyCutOutput_port_incidence hdata W false q).2.1.symm.trans hq
  have hlayer := data.toyCutLayerOutside_free_atomLayer hdata lower upper
    ((R.toyCutOutput hR S true).incidence.portAtom p)
  change upper.val < ((R.toyCutOutput hR S true).layers.atomLayer
    ((R.toyCutOutput hR S true).incidence.portAtom p)).val at hlayer
  rw [output_port_layer R hR S true p, output_port_layer data hdata W false q] at hlayer
  have hnot := data.toyCut_not_crosses_of_top_above hdata W upper.val
    (fun a ha => ((data.layers.mem_toySelectedAtoms lower upper a).mp ha).2) r hr hlayer
  change (R.toyCutOutput hR S true).incidence.edgeForm
    ((R.toyCutOutput hR S true).incidence.portEdge p) ≠ _
  rw [R.toyCutOutput_port_edgeForm hR S true p]
  change (if R.incidence.ToyCutCrosses S (R.incidence.portEdge q) then
    .nonemptyEnd .free else R.incidence.edgeForm (R.incidence.portEdge q)) ≠ _
  split_ifs
  · simp
  · rw [data.toyCutOutput_port_edgeForm hdata W false q, ite_eq_right hnot]
    exact data.incidence.isFull_iff_no_fixedEnd.mp hfull _

/-- The saved actual low fixed remainder has no C-bottom fixed end, as
required by DOWN. Both preceding cuts preserve each relevant original edge. -/
theorem toyCutLayerOutside_fixed_noCBottomFixedEndIn (data : MoleculeData)
    (hdata : data.WellFormed) (hfull : data.IsFull)
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val) :
    (data.toyCutSecondOutput hdata (data.layers.toySelectedAtoms lower upper)
      (data.layers.toyUpperAtoms upper data.layers.bounds.top) false).incidence.NoCBottomFixedEndIn
        Finset.univ Finset.univ := by
  let W := data.layers.toySelectedAtoms lower upper
  let H := data.layers.toyUpperAtoms upper data.layers.bounds.top
  let R := data.toyCutOutput hdata W false
  let hR := data.toyCutOutput_wellFormed hdata W false
  let S := data.toyCutRemainingSelection hdata W H
  intro p _ _ hp
  let q := (R.toyCutOutputPorts hR S false p).val
  let r := (data.toyCutOutputPorts hdata W false q).val
  have hq : R.incidence.portSide q = .bottom :=
    (R.toyCutOutput_port_incidence hR S false p).2.1.symm.trans hp
  have hr : data.incidence.portSide r = .bottom :=
    (data.toyCutOutput_port_incidence hdata W false q).2.1.symm.trans hq
  have hlayer := data.toyCutLayerOutside_fixed_atomLayer hdata lower upper horder
    ((R.toyCutOutput hR S false).incidence.portAtom p)
  change ((R.toyCutOutput hR S false).layers.atomLayer
    ((R.toyCutOutput hR S false).incidence.portAtom p)).val < lower.val at hlayer
  rw [output_port_layer R hR S false p] at hlayer
  have hnotSecond := R.toyCut_not_crosses_of_bottom_below hR S lower.val
    (by
      intro a ha
      have hmem := (data.mem_toyCutRemainingSelection hdata W H a).mp ha
      have hhigh := ((data.layers.mem_toyUpperAtoms upper data.layers.bounds.top _).mp hmem).1
      rw [data.toyCutOutput_atomLayer]
      exact horder.trans (Nat.le_of_lt hhigh)) q hq hlayer
  rw [output_port_layer data hdata W false q] at hlayer
  have hnotFirst := data.toyCut_not_crosses_of_bottom_below hdata W lower.val
    (fun a ha => ((data.layers.mem_toySelectedAtoms lower upper a).mp ha).1) r hr hlayer
  rw [RawIncidence.portForm_univ]
  change (R.toyCutOutput hR S false).incidence.edgeForm
    ((R.toyCutOutput hR S false).incidence.portEdge p) ≠ _
  rw [R.toyCutOutput_port_edgeForm hR S false p, ite_eq_right hnotSecond]
  change R.incidence.edgeForm (R.incidence.portEdge q) ≠ _
  rw [data.toyCutOutput_port_edgeForm hdata W false q, ite_eq_right hnotFirst]
  exact data.incidence.isFull_iff_no_fixedEnd.mp hfull _

end
end Boltzmann.Molecule.MoleculeData
