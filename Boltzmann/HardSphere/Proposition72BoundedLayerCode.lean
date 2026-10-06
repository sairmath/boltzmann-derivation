module

public import Boltzmann.HardSphere.Proposition72ActualCutNumericProfile
public import Boltzmann.HardSphere.Proposition72ActualCutEmptyCount

/-!
# A finite complete layer-code carrier with original numerical indices

A code consists of the existing decorated forest/extra-bond payload and
one bounded empty-edge count. Realizability and the complete line bound are
predicates, never additional counted witnesses. The fixed canonical line
carrier is the same one used by the proved decoder, and its cardinal is
uniformly bounded for EVERY member of this ambient code carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- Finite layer payloads with fixed original atom/recollision counts,
bounded empty-edge count, and a proved complete line bound. Realization is
a proposition and adds no choice factor. -/
abbrev Proposition72BoundedLayerCode (m R s P : ℕ) :=
  {payload : SlotForestShape.WithExtraBonds Proposition72AtomDecoration 4 m R × Fin (s + 1) //
    ∃ presentation : Proposition72SingleLayerPresentation,
      presentation.incidenceCode = (⟨m, R, payload.1⟩, payload.2.1) ∧
        presentation.molecule.data.incidence.lineCount ≤ P}

instance proposition72BoundedLayerCode_finite (m R s P : ℕ) :
    Finite (Proposition72BoundedLayerCode m R s P) := by
  letI : Finite (SlotForestShape 4 m) := SlotForestShape.finite (by decide)
  infer_instance

/-- The realized incidence code is exactly the stored finite payload;
no new representative choice is included in the code. -/
def Proposition72BoundedLayerCode.realized {m R s P : ℕ}
    (code : Proposition72BoundedLayerCode m R s P) : Proposition72RealizedIncidenceCode :=
  ⟨(⟨m, R, code.1.1⟩, code.1.2.1), by
    obtain ⟨presentation, same, _⟩ := code.2
    exact ⟨presentation, same⟩⟩

/-- EVERY finite layer code has the asserted bound on its same canonical
complete line carrier, by its realization and the actual decoded line map. -/
theorem Proposition72BoundedLayerCode.lines_card_le {m R s P : ℕ}
    (code : Proposition72BoundedLayerCode m R s P) :
    Fintype.card code.realized.Line ≤ P := by
  obtain ⟨presentation, same, bounded⟩ := code.2
  let actual : Proposition72PresentationOfCode code.realized := ⟨presentation, same⟩
  rw [actual.lines_card]
  exact bounded

/-- The entire finite carrier, not just actual readers, satisfies the
original exponential decorated-forest and two-endpoint extra-edge bound. -/
theorem proposition72BoundedLayerCode_card_le (m R s P : ℕ) :
    Nat.card (Proposition72BoundedLayerCode m R s P) ≤
      ((3125 * 2 ^ 33) ^ m * (4 * m) ^ (2 * R)) * (s + 1) := by
  letI : Finite (SlotForestShape 4 m) := SlotForestShape.finite (by decide)
  have bound := Nat.card_le_card_of_injective
    (fun code : Proposition72BoundedLayerCode m R s P => code.1) Subtype.val_injective
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (s + 1)), Fintype.card_fin] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (proposition72DecoratedExtraBondCodes_card_le m R))

/-- Read an actual presentation into the finite carrier using exact
original atom/recollision indices and proved empty/line bounds. -/
def proposition72BoundedLayerCodeOfPresentation (presentation : Proposition72SingleLayerPresentation)
    (m R s P : ℕ) (atoms : presentation.incidenceCode.1.1 = m)
    (extra : presentation.incidenceCode.1.2.1 = R)
    (empty : presentation.incidenceCode.2 ≤ s)
    (lines : presentation.molecule.data.incidence.lineCount ≤ P) :
    Proposition72BoundedLayerCode m R s P := by
  subst m
  subst R
  exact ⟨(presentation.incidenceCode.1.2.2, ⟨presentation.incidenceCode.2, by omega⟩),
    presentation, rfl, lines⟩

/-- The bounded reader leaves the whole actual incidence code unchanged. -/
theorem proposition72BoundedLayerCodeOfPresentation_readback
    (presentation : Proposition72SingleLayerPresentation)
    (m R s P : ℕ) (atoms : presentation.incidenceCode.1.1 = m)
    (extra : presentation.incidenceCode.1.2.1 = R)
    (empty : presentation.incidenceCode.2 ≤ s)
    (lines : presentation.molecule.data.incidence.lineCount ≤ P) :
    (proposition72BoundedLayerCodeOfPresentation presentation m R s P atoms extra empty lines).realized.1 =
      presentation.incidenceCode := by
  subst m
  subst R
  rfl

/-- The actual original temporal cut belongs to the finite carrier at its
ORIGINAL m_layer, R_layer and s_layer, with its full occurring-line bound. -/
def proposition72ActualBoundedLayerCode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (roots : M.data.Definition320ClauseBAt M.wellFormed layer)
    (P : ℕ) (lines : (M.data.layers.linesOccurringAt layer).card ≤ P) :
    Proposition72BoundedLayerCode (M.data.layers.atomsAt layer).card
      (M.layerRecollisionNumber layer).toNat (M.layerCrossingNumber layer) P :=
  proposition72BoundedLayerCodeOfPresentation (proposition72ActualCutPresentation M layer)
    _ _ _ P (proposition72ActualCutIncidenceCode_atoms M layer)
    (proposition72ActualCutIncidenceCode_extra M layer)
    (proposition72ActualCutEmptyCount_le_crossing M layer roots)
    (by
      change Fintype.card (M.data.ExactLayerLine layer) ≤ P
      simpa only [Fintype.card_coe] using lines)

end
end Boltzmann.HardSphere
