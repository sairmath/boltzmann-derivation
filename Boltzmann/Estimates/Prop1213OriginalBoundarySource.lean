module

public import Boltzmann.Estimates.Prop1213ActualSelectionBudgets
public import Boltzmann.Molecule.Equation588AdjacentInterface
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope

/-!
# Original crossing boundaries, including H0, without a physical zero layer

Definition 12.12 uses boundary indices 0 through ell and physical layers
1 through ell. The additional boundary is the SAME source's initial-link
support. Positive boundaries read the existing physical crossing sets.
Their sum with the original recollisions is exactly Definition 7.1 rho.
The old positive-only rho is related explicitly, not silently identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- A boundary is H0 or an existing physical layer's upper crossing.
The none constructor is not an atom layer or a thin layer. -/
abbrev q1213Boundary (bounds : LayerBounds) := Option (AtomLayer bounds)

/-- The printed boundary index, with the initial-link boundary at zero. -/
def q1213BoundaryIndex {bounds : LayerBounds} : q1213Boundary bounds → ℕ
  | none => 0
  | some layer => layer.val

/-- Original H0 and the exact existing positive crossing sets. -/
noncomputable def q1213BoundaryLines (M : LabeledMolecule) :
    q1213Boundary M.data.layers.bounds → Finset M.data.incidence.Line
  | none => linesWithInitialLink M
  | some layer => M.data.layers.linesCrossingAt layer

/-- Definition 7.1's s_k on its complete boundary domain. -/
noncomputable def q1213BoundaryCount (M : LabeledMolecule)
    (boundary : q1213Boundary M.data.layers.bounds) : ℕ :=
  (q1213BoundaryLines M boundary).card

/-- The source readers retain literal H0 and every positive crossing. -/
theorem q1213_boundary_readers (M : LabeledMolecule) :
    q1213BoundaryLines M none = linesWithInitialLink M ∧
    q1213BoundaryCount M none = M.initialLinkParticleNumber ∧
    ∀ layer, q1213BoundaryLines M (some layer) = M.data.layers.linesCrossingAt layer ∧
      q1213BoundaryCount M (some layer) = layerSelectionCrossingCount M.data.layers layer := by
  exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- With original lowest physical layer one, the boundary index is
injective: the initial boundary never aliases a physical layer. -/
theorem q1213_boundary_index_injective (bounds : LayerBounds) (lower : bounds.ellLo = 1) :
    Function.Injective (@q1213BoundaryIndex bounds) := by
  intro first second equal
  cases first with
  | none =>
      cases second with
      | none => rfl
      | some layer =>
          have low := AtomLayer.lower_le layer
          change 0 = layer.val at equal
          omega
  | some first =>
      cases second with
      | none =>
          have low := AtomLayer.lower_le first
          change first.val = 0 at equal
          omega
      | some second =>
          congr 1
          exact Subtype.ext equal

/-- This is precisely boundary domain 0 through ell; the physical
carrier remains unchanged and has no zero element. -/
theorem q1213_boundary_index_range (bounds : LayerBounds) (lower : bounds.ellLo = 1)
    (k : ℕ) :
    (∃ boundary : q1213Boundary bounds, q1213BoundaryIndex boundary = k) ↔ k ≤ bounds.ellHi := by
  constructor
  · rintro ⟨boundary, rfl⟩
    cases boundary with
    | none => exact Nat.zero_le _
    | some layer => exact AtomLayer.le_upper layer
  · intro high
    by_cases zero : k = 0
    · exact ⟨none, zero.symm⟩
    · exact ⟨some ⟨k, Finset.mem_Icc.mpr ⟨by omega, high⟩⟩, rfl⟩

/-- The source rho is exactly the complete boundary sum plus the same
physical recollisions, including its initial-link support term. -/
theorem q1213_original_rho_boundary_sum (M : LabeledMolecule) :
    M.definition71Rho =
      (∑ boundary : q1213Boundary M.data.layers.bounds, q1213BoundaryCount M boundary) +
        layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation := by
  rw [Fintype.sum_option]
  rfl

/-- Exact scope of the old positive-only quantity: it lacks precisely
the original initial-link particle number, not a physical zero fiber. -/
theorem q1213_original_rho_positive_relation (M : LabeledMolecule) :
    M.definition71Rho = M.initialLinkParticleNumber +
      layerSelectionRho M.data.layers M.wellFormed.bondOrientation := by
  unfold LabeledMolecule.definition71Rho layerSelectionRho layerSelectionTotalRecollisions
  exact Nat.add_assoc _ _ _

end Boltzmann.HardSphere
