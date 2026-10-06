module

public import Boltzmann.HardSphere.Proposition72SingleLayerPortTransport

/-!
# The actual single-layer decoder has the exact original port-edge kernel

Bond incidence follows from the complete decoded internal bond carrier.
Every non-bond edge has at most one actual port by the original end arity.
These cases prove both kernel directions on the entire original port
carrier. No kernel equality is assumed as a reconstruction premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

private theorem port_eq_of_nonbond {raw : RawIncidence} (path : raw.LinePathWellFormed)
    {first second : raw.Port} (notBond : raw.edgeForm (raw.portEdge first) ≠ .bond)
    (same : raw.portEdge first = raw.portEdge second) : first = second := by
  have card : (raw.portsOfEdge (raw.portEdge first)).card ≤ 1 := by
    cases form : raw.edgeForm (raw.portEdge first) with
    | bond => exact False.elim (notBond form)
    | nonemptyEnd status => exact le_of_eq (path.nonemptyEndArity _ status form)
    | emptyEnd => rw [path.emptyEndArity _ form]; decide
  exact Finset.card_le_one.mp card first ((raw.mem_portsOfEdge _ _).mpr rfl)
    second ((raw.mem_portsOfEdge _ _).mpr same.symm)

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (allM : ∀ atom, atom ∈ M.data.layers.atomsAt layerM)
variable (allN : ∀ atom, atom ∈ N.data.layers.atomsAt layerN)
variable (same : proposition72ActualSizedExtraBondCode M layerM =
  proposition72ActualSizedExtraBondCode N layerN)

/-- Exact equality of original port-edge fibers, proved in both directions
from the actual code and original arities, for all original ports. -/
theorem proposition72SingleLayerPortEquiv_kernel (first second : M.data.incidence.Port) :
    M.data.incidence.portEdge first = M.data.incidence.portEdge second ↔
      N.data.incidence.portEdge
          (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same first) =
        N.data.incidence.portEdge
          (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same second) := by
  constructor
  · intro original
    by_cases bond : M.data.incidence.edgeForm (M.data.incidence.portEdge first) = .bond
    · let edge : M.data.incidence.BondEdge := ⟨M.data.incidence.portEdge first, bond⟩
      have firstEdge := (proposition72SingleLayerBondPort_edge_iff M N layerM layerN allM allN same edge first).mpr rfl
      have secondEdge := (proposition72SingleLayerBondPort_edge_iff M N layerM layerN allM allN same edge second).mpr original.symm
      exact firstEdge.trans secondEdge.symm
    · exact congrArg (fun port => N.data.incidence.portEdge
        (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same port))
        (port_eq_of_nonbond M.wellFormed.linePathWellFormed bond original)
  · intro target
    by_cases bond : N.data.incidence.edgeForm (N.data.incidence.portEdge
        (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same first)) = .bond
    · obtain ⟨edge, mapsTo⟩ := (proposition72SingleLayerBondEquiv M N layerM layerN allM allN same).surjective
        ⟨N.data.incidence.portEdge
          (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same first), bond⟩
      have named := congrArg Subtype.val mapsTo
      have firstEdge := (proposition72SingleLayerBondPort_edge_iff M N layerM layerN allM allN same edge first).mp named.symm
      have secondEdge := (proposition72SingleLayerBondPort_edge_iff M N layerM layerN allM allN same edge second).mp
        (target.symm.trans named.symm)
      exact firstEdge.trans secondEdge.symm
    · have ports := (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same).injective
        (port_eq_of_nonbond N.wellFormed.linePathWellFormed bond target)
      exact congrArg M.data.incidence.portEdge ports

end
end Boltzmann.HardSphere
