module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryUpdate
public import Boltzmann.Molecule.Definition73ForwardKernelTransport

/-!
# Actual atom kernels in exact output-history coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite local
construction in Proposition 7.5, printed pages 64--67. An atom's history
kernel first reads the original raw local-output law through the exact
inverse history chart, then writes the resulting ordered phase pair and
time into that atom's single history entry. All bottom phases are retained.

The definition is a literal single-coordinate history update construction,
not a definition as the conjugate of the whole raw state kernel. The actual
pointwise update commuting theorem proves that conjugacy. The same proved
per-atom identity then transports every finite list of actual atom steps,
with its original order and multiplicity, including the empty list.

Incoming shared edges are read from the reconstructed original state, not
from independent atom-local input copies. No schedule, chronology, event,
positive-radius, or positive-dimension premise is introduced. S-finiteness
comes from the actual local kernel, not normalization. No unit-mass law,
physical indicator, history-product factorization or global Delta assertion
is supplied by this coordinate representation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem measurable_atomOutputHistoryWrite (atom : M.Atom) :
    Measurable (fun pair :
      (Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) ×
          Definition73LocalPhaseTimeOutput d ↦
      (pair.1.1, Function.update pair.1.2 atom pair.2)) := by
  fun_prop

/-- Read the actual raw local output through the exact inverse chart, then
write just this atom's output/time entry, preserving the supplied bottom block. -/
def definition73AtomOutputHistoryKernel
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (epsilon : ℝ) :
    Kernel
      (Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d))
      (Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d)) :=
  definition73StateUpdateKernel
    (((presentations atom).definition73RawAtomPhaseTimeKernel epsilon).comap
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable)
    (fun pair ↦ (pair.1.1, Function.update pair.1.2 atom pair.2))
    (measurable_atomOutputHistoryWrite atom)

/-- The actual history fiber is the raw local-output measure at the exact
reconstructed input, mapped by the literal one-entry history write. -/
theorem definition73AtomOutputHistoryKernel_apply
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (epsilon : ℝ)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    definition73AtomOutputHistoryKernel hpath presentations atom epsilon history =
      ((presentations atom).definition73RawAtomPhaseTimeKernel epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history)).map
          (fun output ↦ (history.1, Function.update history.2 atom output)) := by
  letI : IsSFiniteKernel
      ((presentations atom).definition73RawAtomPhaseTimeKernel (d := d) epsilon) :=
    (presentations atom).isSFiniteKernel_definition73RawAtomPhaseTimeKernel epsilon
  rw [definition73AtomOutputHistoryKernel, definition73StateUpdateKernel_apply,
    Kernel.comap_apply]

/-- The history kernel is genuinely s-finite because its actual input-comap
local kernel is s-finite; no unit mass or finite-integral premise is needed. -/
theorem isSFiniteKernel_definition73AtomOutputHistoryKernel
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (epsilon : ℝ) :
    IsSFiniteKernel
      (definition73AtomOutputHistoryKernel (d := d) hpath presentations atom epsilon) := by
  letI : IsSFiniteKernel
      ((presentations atom).definition73RawAtomPhaseTimeKernel (d := d) epsilon) :=
    (presentations atom).isSFiniteKernel_definition73RawAtomPhaseTimeKernel epsilon
  unfold definition73AtomOutputHistoryKernel
  exact isSFiniteKernel_definition73StateUpdateKernel _ _ _

/-- The actual raw atom kernel and the independently constructed literal
history-update kernel commute with the exact chart, by the proved write law. -/
theorem definition73RawAtomStateKernel_map_historyEquiv
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (epsilon : ℝ) :
    ((presentations atom).definition73RawAtomStateKernel (d := d) epsilon).map
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations) =
      (definition73AtomOutputHistoryKernel hpath presentations atom epsilon).comap
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations)
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable := by
  apply Kernel.ext
  intro state
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      (presentations atom).updateAllEdgePhaseTimeState state output) :=
    (presentations atom).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [Kernel.map_apply _
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable,
    Kernel.comap_apply,
    (presentations atom).definition73RawAtomStateKernel_apply,
    definition73AtomOutputHistoryKernel_apply,
    Measure.map_map
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable hupdate,
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm_apply_apply]
  apply congrArg (fun map : Definition73LocalPhaseTimeOutput d →
      Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
    ((presentations atom).definition73RawAtomPhaseTimeKernel epsilon state).map map)
  funext output
  exact definition73AtomOutputHistoryMeasurableEquiv_update
    hpath presentations atom state output

/-- Every actual finite atom list transports to its literal history kernels.
The per-step premise is proved above; order, repetitions, and empty lists
are preserved, with no schedule or normalization hypothesis. -/
theorem definition73ForwardRawAtomStateKernel_map_historyEquiv
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atoms : List M.Atom) (epsilon : ℝ) :
    (definition73ForwardKernelComposition
      (atoms.map fun atom ↦
        (presentations atom).definition73RawAtomStateKernel (d := d) epsilon)).map
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations) =
      (definition73ForwardKernelComposition
        (atoms.map fun atom ↦
          definition73AtomOutputHistoryKernel hpath presentations atom epsilon)).comap
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations)
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable := by
  apply definition73ForwardKernelComposition_map_eq_comap atoms
    (fun atom ↦ (presentations atom).definition73RawAtomStateKernel epsilon)
    (fun atom ↦ definition73AtomOutputHistoryKernel hpath presentations atom epsilon)
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations)
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable
  intro atom _
  exact definition73RawAtomStateKernel_map_historyEquiv hpath presentations atom epsilon

end

end Boltzmann.Molecule
