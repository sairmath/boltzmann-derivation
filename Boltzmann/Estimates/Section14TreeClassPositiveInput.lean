module

public import Boltzmann.Estimates.Section14TreeClassInputIntegral

/-! # P14.5: the actual positive-diameter signed input on original tree classes -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
noncomputable section

namespace Section14DescendantTree
variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
local notation "B" => M.section14RootBoundary source.uniqueRoot source.connected source.hasAtom

/-- The literal signed normalized retained input in the original canonical
coordinates. Consumer: the finite original-class sum compared with P14.4. -/
def canonicalSignedPositiveInput {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (time : ℝ) (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  (-1 : ℝ)^M.data.incidence.overlapAtoms.card *
    (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
      ∫ state, (B).data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel source.canonicalSchedule (B).wellFormed.linePathWellFormed
          (B).section14CanonicalPresentations epsilon (fun _ => root))

/-- Original representative independence follows from the existing actual
positive-radius source transport and preservation of the overlap sign. -/
theorem canonicalSignedPositiveInput_map (iso : LabeledMoleculeIso M N) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (root : PhasePoint d) :
    source.canonicalSignedPositiveInput epsilon tau time input root =
      target.canonicalSignedPositiveInput epsilon tau time input root := by
  have count : M.data.incidence.overlapAtoms.card = N.data.incidence.overlapAtoms.card := by
    apply Finset.card_equiv iso.dataIso.incidenceIso.atomEquiv
    intro atom
    simp only [RawIncidence.mem_overlapAtoms, iso.dataIso.incidenceIso.atomKind_map]
  unfold canonicalSignedPositiveInput
  rw [count, source.canonical_normalized_input_map target iso epsilon tau time input root]

end Section14DescendantTree

/-- The original positive-radius class term paired with the already
constructed zero-radius class term in the P14.5 finite sum. -/
def section14TreeClassSignedPositiveInput {n d : ℕ} (treeClass : Section14DescendantTreeClass n)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  treeClass.out.2.canonicalSignedPositiveInput epsilon tau time input root

/-- The quotient value is the actual signed input of every original
representative; no coordinate or integral-equality premise is introduced. -/
theorem section14TreeClassSignedPositiveInput_mk {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) {d : ℕ} (epsilon : ℝ)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (root : PhasePoint d) :
    section14TreeClassSignedPositiveInput (Quotient.mk (representativeSetoid (Section14DescendantTree n)) ⟨M,tree⟩)
      epsilon tau time input root = tree.canonicalSignedPositiveInput epsilon tau time input root := by
  let q : Section14DescendantTreeClass n := Quotient.mk _ ⟨M,tree⟩
  obtain ⟨iso⟩ : LabeledMoleculeEquivalent q.out.1 M := Quotient.exact (Quotient.out_eq q)
  exact q.out.2.canonicalSignedPositiveInput_map tree iso epsilon tau time input root

end
end Boltzmann.Molecule
