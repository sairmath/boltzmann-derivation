module

public import Boltzmann.Molecule.Cutting.ToyCutOperationCarriers

/-!
# Actual port and original-edge readers for consecutive cuts

The first maps use the native standalone output equivalences. The second
maps pass through the actual first fixed remainder and then through its
second cut. A second output is never replaced by a second cut of the whole
first output. Original edge projections retain the precise edge copies at
both stages; no old/new line equivalence or cardinality matching is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The original ports on precisely the chosen first cut side. -/
abbrev toyCutOutputPorts (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutOutput hdata A side).incidence.Port ≃
      {p : data.incidence.Port // decide (data.incidence.portAtom p ∈ A) = side} :=
  data.incidence.toyCutOutputPortEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side

/-- Decode a standalone edge through its whole-cut copy to the exact
original edge. This map does not forget a copy by comparing counts. -/
def toyCutOutputEdgeOriginal (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (edge : (data.toyCutOutput hdata A side).incidence.Edge) : data.incidence.Edge :=
  (data.incidence.toyCutEdgeEquiv A
    (data.incidence.toyCutOutputEdgeEquiv A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side edge).val).val.1

/-- Each first-output port reads its original atom, local side and edge. -/
theorem toyCutOutput_port_incidence (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (port : (data.toyCutOutput hdata A side).incidence.Port) :
    (data.toyCutOutputAtoms hdata A side
      ((data.toyCutOutput hdata A side).incidence.portAtom port)).val =
        data.incidence.portAtom (data.toyCutOutputPorts hdata A side port).val ∧
    (data.toyCutOutput hdata A side).incidence.portSide port =
      data.incidence.portSide (data.toyCutOutputPorts hdata A side port).val ∧
    data.toyCutOutputEdgeOriginal hdata A side
      ((data.toyCutOutput hdata A side).incidence.portEdge port) =
        data.incidence.portEdge (data.toyCutOutputPorts hdata A side port).val := by
  have read := data.incidence.toyCutOutput_port_incidence A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side port
  refine ⟨read.1, read.2.1, ?_⟩
  unfold toyCutOutputEdgeOriginal
  rw [read.2.2, data.incidence.toyCutRaw_portEdge_original]

/-- Exact original ports of the second output, after passing through the
first fixed remainder. Their atoms lie outside `A` and on the given `B` side. -/
def toyCutSecondOutputPorts (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutSecondOutput hdata A B side).incidence.Port ≃
      {p : data.incidence.Port // decide (data.incidence.portAtom p ∈ A) = false ∧
        decide (data.incidence.portAtom p ∈ B) = side} := by
  let first := data.toyCutOutputPorts hdata A false
  let second := (data.toyCutOutput hdata A false).toyCutOutputPorts
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side
  have selected (p : (data.toyCutOutput hdata A false).incidence.Port) :
      decide ((data.toyCutOutput hdata A false).incidence.portAtom p ∈
        data.toyCutRemainingSelection hdata A B) =
          decide (data.incidence.portAtom (first p).val ∈ B) := by
    simp only [mem_toyCutRemainingSelection]
    rw [(data.toyCutOutput_port_incidence hdata A false p).1]
  refine
    { toFun := fun p => ⟨(first (second p).val).val,
        (first (second p).val).property,
        (selected (second p).val).symm.trans (second p).property⟩
      invFun := fun p => second.symm ⟨first.symm ⟨p.val, p.property.1⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [selected, Equiv.apply_symm_apply]
    exact p.property.2
  · intro p
    apply second.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact first.symm_apply_apply (second p).val
  · intro p
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A second-output edge is decoded first to the first fixed remainder's
edge, then through that remainder's original first-cut copy. -/
def toyCutSecondOutputEdgeOriginal (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool)
    (edge : (data.toyCutSecondOutput hdata A B side).incidence.Edge) : data.incidence.Edge :=
  data.toyCutOutputEdgeOriginal hdata A false
    ((data.toyCutOutput hdata A false).toyCutOutputEdgeOriginal
      (data.toyCutOutput_wellFormed hdata A false)
      (data.toyCutRemainingSelection hdata A B) side edge)

/-- Composed original port incidence for the actual second cut. All three
identities pass through the same first fixed remainder. -/
theorem toyCutSecondOutput_port_incidence (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool)
    (port : (data.toyCutSecondOutput hdata A B side).incidence.Port) :
    (data.toyCutSecondOutputAtoms hdata A B side
      ((data.toyCutSecondOutput hdata A B side).incidence.portAtom port)).val =
        data.incidence.portAtom (data.toyCutSecondOutputPorts hdata A B side port).val ∧
    (data.toyCutSecondOutput hdata A B side).incidence.portSide port =
      data.incidence.portSide (data.toyCutSecondOutputPorts hdata A B side port).val ∧
    data.toyCutSecondOutputEdgeOriginal hdata A B side
      ((data.toyCutSecondOutput hdata A B side).incidence.portEdge port) =
        data.incidence.portEdge (data.toyCutSecondOutputPorts hdata A B side port).val := by
  let fixed := data.toyCutOutput hdata A false
  let hfixed := data.toyCutOutput_wellFormed hdata A false
  let selection := data.toyCutRemainingSelection hdata A B
  let middlePort := (fixed.toyCutOutputPorts hfixed selection side port).val
  have second := fixed.toyCutOutput_port_incidence hfixed selection side port
  have first := data.toyCutOutput_port_incidence hdata A false middlePort
  refine ⟨?_, second.2.1.trans first.2.1, ?_⟩
  · change (data.toyCutOutputAtoms hdata A false
      (fixed.toyCutOutputAtoms hfixed selection side
        ((data.toyCutSecondOutput hdata A B side).incidence.portAtom port)).val).val = _
    rw [second.1]
    exact first.1
  · change data.toyCutOutputEdgeOriginal hdata A false
      (fixed.toyCutOutputEdgeOriginal hfixed selection side
        ((data.toyCutSecondOutput hdata A B side).incidence.portEdge port)) = _
    rw [second.2.2]
    exact first.2.2

end
end Boltzmann.Molecule.MoleculeData
