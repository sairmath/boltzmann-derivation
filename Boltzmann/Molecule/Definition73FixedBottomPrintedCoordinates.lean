module

public import Boltzmann.Molecule.Definition73PrintedHistoryEmbedding

/-!
# Printed coordinates with the actual bottom phases fixed as a parameter

Locked source: arXiv:2408.07818v3, Definition 7.3 and the fixed-bottom
coordinate integrations in Proposition 7.5, printed pages 64--67.
For each given tuple of all actual bottom phases, this module restricts the
existing global printed-history map along the literal section
`outputs ↦ (bottom, outputs)` and keeps its atom-residual block. The exact
strict stratum is the preimage under that same section, not a replacement
constraint or a supplied regularity predicate.

Both definitions are literal restrictions of the existing global objects.
In particular, the residual definition is exactly the second projection of
the global residual at `(bottom, outputs)`, while its first projection is
definitionally the given bottom tuple. Thus no bottom variable is integrated,
chosen from a seed, or discarded from the reconstructed shared-edge input.

The actual schedule derives injectivity on this section's strict stratum.
Measurability and the finite-coordinate standard-Borel structure give a
measurable embedding of that restriction. The zero-vector/prescribed-radius
fiber is exactly the existing all-atom regular-contact condition on the
decoded state. This does not assert existence, physical realization, unit
mass, a Jacobian, volume transport, or a global Delta identity. All real
diameters, dimensions, stored times and bottom ends, including empty ends,
are retained, including empty-atom and empty-stratum cases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The atom-residual block of the actual global map along the literal
fixed-bottom section. This equality with the global reader holds by definition. -/
def definition73FixedBottomPrintedResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    M.Atom → ((PhasePoint d × PhasePoint d) × ℝ) :=
  (definition73PrintedHistoryResidual hpath presentations epsilon (bottom, outputs)).2

/-- The exact global strict-stratum preimage under the same fixed-bottom
section; no contact-radius or zero-vector equation is added. -/
def definition73FixedBottomPrintedStrictStratum
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Set (M.Atom → Definition73LocalPhaseTimeOutput d) :=
  (fun outputs ↦ (bottom, outputs)) ⁻¹'
    definition73PrintedHistoryStrictStratum hpath presentations

/-- At every given bottom tuple, the actual atom-residual map is measurable
on the entire output/time carrier, not only on compatible or strict fibers. -/
theorem measurable_definition73FixedBottomPrintedResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Measurable (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom) := by
  have hsection : Measurable (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
      (bottom, outputs)) := measurable_const.prodMk measurable_id
  have hglobal :=
    (measurable_definition73PrintedHistoryResidual hpath presentations epsilon).comp hsection
  exact hglobal.snd

/-- Actual global triangular injectivity specializes to the fixed-bottom
section without adding any hypothesis of prefix or local-input agreement. -/
theorem injOn_definition73FixedBottomPrintedResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Set.InjOn (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)
      (definition73FixedBottomPrintedStrictStratum hpath presentations bottom) := by
  intro first hfirst second hsecond heq
  have hglobal : definition73PrintedHistoryResidual hpath presentations epsilon (bottom, first) =
      definition73PrintedHistoryResidual hpath presentations epsilon (bottom, second) := by
    apply Prod.ext
    · rfl
    · exact heq
  have hhistory := (injOn_definition73PrintedHistoryResidual
    schedule hpath presentations epsilon) hfirst hsecond hglobal
  exact congrArg Prod.snd hhistory

/-- The true strict-stratum restriction at each given bottom tuple is a
measurable embedding. Its standard-Borel subtype is derived from the actual
finite output carrier and measurable global-stratum preimage. -/
theorem measurableEmbedding_definition73FixedBottomPrintedResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    MeasurableEmbedding
      ((definition73FixedBottomPrintedStrictStratum hpath presentations bottom).domRestrict
        (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  letI : StandardBorelSpace (Definition73LocalPhaseTimeOutput d) := by infer_instance
  letI : StandardBorelSpace (M.Atom → Definition73LocalPhaseTimeOutput d) := by infer_instance
  have hsection : Measurable (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
      (bottom, outputs)) := measurable_const.prodMk measurable_id
  have hstratum : MeasurableSet
      (definition73FixedBottomPrintedStrictStratum hpath presentations bottom) :=
    (measurableSet_definition73PrintedHistoryStrictStratum hpath presentations).preimage hsection
  letI : StandardBorelSpace
      (definition73FixedBottomPrintedStrictStratum hpath presentations bottom) :=
    hstratum.standardBorel
  exact ((measurable_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom).comp measurable_subtype_coe).measurableEmbedding
    (Set.injOn_iff_injective.mp
      (injOn_definition73FixedBottomPrintedResidual schedule hpath presentations epsilon bottom))

/-- The strict zero-vector/prescribed-radius fiber with these given bottom
phases is exactly the existing all-atom regular-contact conjunction on the
original decoded shared state. This equivalence does not imply inhabitation. -/
theorem definition73FixedBottomPrintedResidual_eq_zero_radius_iff_regularContact
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    (outputs ∈ definition73FixedBottomPrintedStrictStratum hpath presentations bottom ∧
      definition73FixedBottomPrintedResidual hpath presentations epsilon bottom outputs =
        fun _ : M.Atom ↦ (0, epsilon)) ↔
      ∀ atom : M.Atom,
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs) ∈
          (presentations atom).definition73RegularContactStateSet epsilon := by
  have hglobal := definition73PrintedHistoryResidual_eq_zero_radius_iff_regularContact
    hpath presentations epsilon (bottom, outputs)
  constructor
  · rintro ⟨hstrict, hresidual⟩
    apply hglobal.mp
    refine ⟨hstrict, ?_⟩
    apply Prod.ext
    · rfl
    · exact hresidual
  · intro hregular
    have h := hglobal.mpr hregular
    have hresidual := congrArg Prod.snd h.2
    exact ⟨h.1, hresidual⟩

end

end Boltzmann.Molecule
