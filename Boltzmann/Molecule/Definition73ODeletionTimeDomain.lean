module

public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The whole strict real time domain under actual O-deletion

Locked source: arXiv:2408.07818v3, Definitions 3.1(1a),(2),
3.10--3.11 and 7.3(3), with Remark 7.4(1), printed pages 25--26,
28--29 and 64--65. An actual O-deletion retains the original layer
bounds and the layer of each surviving atom. The equality of bounds
is the actual certificate field, and its dependent AtomLayer cast
preserves the literal natural layer value.

Consequently the unchanged retained real clocks satisfy the WHOLE
strict domain (7.5): both original open layer bounds and every strict
target parent inequality. The latter follows from the genuine source
parent path reflected by the deletion, not an assumed target order.
The iterated conclusions follow the actual recursive transported state,
so every intermediate bound cast and retained clock is accounted for.

Time injectivity is a separate inherited property with its own explicit
source hypothesis. It is NOT inferred from the strict domain. No
regularity, fullness, positive lowest layer, nonnegative atom clocks,
diameter or dimension restriction is added. The zero-step deletion and
empty final atom carrier remain literal. These are exact time-domain
and injectivity statements, not shortened Footnote 6 layers, a clock
invariance of a fixed D, a measure identity or prescribed dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletion

variable {source target : MoleculeData}

/-- Actual retained clocks preserve both strict layer windows and all
strict parent inequalities of the whole original real domain. -/
theorem definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain
    (deletion : ODeletion source target) (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes source.incidence)
    (hD : times ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    deletion.definition73RealAtomTimesTransport times ∈
      definition73RealAssociatedTimeDomain target.layers tau := by
  constructor
  · intro atom
    have layerEq : (target.layers.atomLayer atom).1 =
        (source.layers.atomLayer (deletion.atomEquiv.symm atom).1).1 := by
      simpa only [Equiv.apply_symm_apply, AtomLayer.val_cast] using
        congrArg Subtype.val (deletion.atomLayer_map (deletion.atomEquiv.symm atom))
    change (((target.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
        times (deletion.atomEquiv.symm atom).1 ∧
      times (deletion.atomEquiv.symm atom).1 <
        ((target.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
    rw [layerEq]
    exact hD.1 (deletion.atomEquiv.symm atom).1
  · exact deletion.strictParentOrder_atomEquiv_symm times hD.2

/-- Restricting the original injective clock to the actual retained
atom carrier preserves injectivity, separately from domain membership. -/
theorem injective_definition73RealAtomTimesTransport
    (deletion : ODeletion source target)
    (times : Definition73RealAtomTimes source.incidence)
    (hinjective : Function.Injective times) :
    Function.Injective (deletion.definition73RealAtomTimesTransport times) := by
  intro first second equal
  apply deletion.atomEquiv.symm.injective
  apply Subtype.ext
  exact hinjective equal

end ODeletion

namespace AllODeletion

variable {source target : MoleculeData} {d : ℕ}

/-- The real clock of the actual recursively transported state remains
in the whole final strict domain, through every genuine layer-bound cast. -/
theorem definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    (deletion : AllODeletion source target) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    (deletion.definition73RealAssociatedStateTransport state).2 ∈
      definition73RealAssociatedTimeDomain target.layers tau := by
  induction deletion with
  | done _ _ _ => exact hD
  | step first rest ih =>
      exact ih (first.definition73RealAssociatedStateTransport state)
        (first.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain
          tau state.2 hD)

/-- The exact final transported atom clock inherits source injectivity;
no time-domain or target-clock injectivity premise replaces the proof. -/
theorem injective_definition73RealAssociatedStateTransport_times
    (deletion : AllODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hinjective : Function.Injective state.2) :
    Function.Injective (deletion.definition73RealAssociatedStateTransport state).2 := by
  induction deletion with
  | done _ _ _ => exact hinjective
  | step first rest ih =>
      exact ih (first.definition73RealAssociatedStateTransport state)
        (first.injective_definition73RealAtomTimesTransport state.2 hinjective)

end AllODeletion

end

end Boltzmann.Molecule
