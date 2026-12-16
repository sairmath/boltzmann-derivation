module

public import Boltzmann.HardSphere.ExactDefinition320FErrorRootFiberFinite

/-!
# The corrected single-layer family `T` is finite, unconditionally

Locked source: arXiv:2408.07818v3, Definition 3.20(3), printed page 32:

> "(3) The set `T_{Lambda_ell}` and `T^err_{Lambda_ell}`.  Given `Lambda_ell`
> (which is a single number), define `T_{Lambda_ell}` to be the set of
> equivalence class `[M]` of labeled molecules `M` such that it has only one
> layer `ell` ... and no initial link, has only one root particle labeled by
> `1`, and satisfies (1a)-(1c)."

A corrected `T` representative carries clause (1a) at its single layer with
all three caps, clause (1b), and the forest clause (1c), so the shared
per-layer hypothesis `ExactLayerCarrierBounded` holds there and the five raw
carrier counts are bounded by the displayed parameters.  Its initial link
count is literally zero.

Definition 3.20(3) also fixes the root data completely: there is exactly one
root particle line and it carries the label `1`.  Two representatives with
literally equal molecule data therefore already agree on every root label, so
the finite code of a class is its representative's molecule data alone, with
no label component.

This strengthens the existing `exactDefinition320T_finite`, which is
conditional on `Definition57320ExactTCompatibility` relating the corrected
quotient to a Definition-5.11 class.  The statement below carries no
hypothesis beyond the parameters.

It proves no cardinality estimate, no equation (3.19), no `T^err` statement,
and no Proposition 3.25 statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace MoleculeData

/-! ## The single layer interval and its carrier bounds -/

/-- The literal single-layer interval `[ell : ell]` of Definition 3.20(3). -/
def Definition320TParameters.exactTBounds (parameters : Definition320TParameters) :
    LayerBounds :=
  ⟨parameters.ell, parameters.ell, le_refl _⟩

theorem ExactIsTRepresentative.layers_bounds_eq
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTRepresentative parameters M) :
    M.data.layers.bounds = parameters.exactTBounds :=
  LayerBounds.ext' hT.1 hT.2.1

/-- The sole layer of a corrected `T` representative is its top layer. -/
theorem ExactIsTRepresentative.layer_eq_top
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) : layer = M.data.layers.bounds.top := by
  have hmem := Finset.mem_Icc.mp layer.2
  have hlo : M.data.layers.bounds.ellLo = parameters.ell := hT.1
  have hhi : M.data.layers.bounds.ellHi = parameters.ell := hT.2.1
  exact Subtype.ext (show layer.1 = M.data.layers.bounds.ellHi by omega)

/-- Clause (1a) of Definition 3.20(3) supplies the shared per-layer
hypothesis at the sole layer. -/
theorem ExactIsTRepresentative.exactLayerCarrierBounded
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    ExactLayerCarrierBounded M.data M.wellFormed layer
      parameters.particleCap parameters.clusterCap parameters.recollisionCap := by
  rw [hT.layer_eq_top layer]
  exact ⟨hT.2.2.2.2.1.1, fun component => Nat.le_of_lt (hT.2.2.2.2.1.2.1 component),
    hT.2.2.2.2.1.2.2⟩

/-- The all-line bound of a corrected `T` representative. -/
def Definition320TParameters.exactTLineBound (parameters : Definition320TParameters) : ℕ :=
  parameters.particleCap * parameters.clusterCap ^ 2

/-- The atom bound of a corrected `T` representative. -/
def Definition320TParameters.exactTAtomBound (parameters : Definition320TParameters) : ℕ :=
  parameters.particleCap * parameters.clusterCap ^ 2 * (1 + parameters.recollisionCap) +
    parameters.particleCap * parameters.clusterCap

theorem ExactIsTRepresentative.lineCount_le_exactTLineBound
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTRepresentative parameters M) :
    M.data.incidence.lineCount ≤ parameters.exactTLineBound := by
  classical
  calc
    M.data.incidence.lineCount
        ≤ ∑ layer : AtomLayer M.data.layers.bounds,
            (M.data.layers.linesOccurringAt layer).card :=
          M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines
            (M.data.layers.allParticleLinesHaveNonemptyLifespan_of_ellLo_eq_ellHi
              (hT.1.trans hT.2.1.symm))
    _ ≤ ∑ _layer : AtomLayer M.data.layers.bounds, parameters.exactTLineBound :=
          Finset.sum_le_sum fun layer _ =>
            card_linesOccurringAt_le_of_bounded M.data M.wellFormed layer
              (hT.exactLayerCarrierBounded layer) (hT.layer_eq_top layer ▸ hT.2.2.2.2.2.1)
    _ = ∑ _k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          parameters.exactTLineBound :=
          LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
            (fun _ => parameters.exactTLineBound)
    _ = parameters.exactTLineBound := by
          rw [hT.1, hT.2.1, Finset.Icc_self, Finset.sum_singleton]

theorem ExactIsTRepresentative.atomCount_le_exactTAtomBound
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTRepresentative parameters M) :
    M.data.incidence.atomCount ≤ parameters.exactTAtomBound := by
  classical
  calc
    M.data.incidence.atomCount
        = ∑ layer : AtomLayer M.data.layers.bounds, (M.data.layers.atomsAt layer).card :=
          M.data.atomCount_eq_sum_card_atomsAt
    _ ≤ ∑ _layer : AtomLayer M.data.layers.bounds, parameters.exactTAtomBound :=
          Finset.sum_le_sum fun layer _ =>
            card_atomsAt_le_of_bounded M layer (hT.exactLayerCarrierBounded layer)
              (hT.layer_eq_top layer ▸ hT.2.2.2.2.2.1)
              (hT.layer_eq_top layer ▸ hT.2.2.2.2.2.2.1)
    _ = ∑ _k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          parameters.exactTAtomBound :=
          LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
            (fun _ => parameters.exactTAtomBound)
    _ = parameters.exactTAtomBound := by
          rw [hT.1, hT.2.1, Finset.Icc_self, Finset.sum_singleton]

/-- The five raw counts of a corrected `T` representative, packaged. -/
def Definition320TParameters.ExactTRawBounded (parameters : Definition320TParameters)
    (raw : RawIncidence) : Prop :=
  raw.atomCount ≤ parameters.exactTAtomBound ∧
    raw.edgeCount ≤ 4 * parameters.exactTAtomBound + parameters.exactTLineBound ∧
    raw.portCount ≤ 4 * parameters.exactTAtomBound ∧
    raw.lineCount ≤ parameters.exactTLineBound ∧
    raw.linkCount ≤ 0

theorem ExactIsTRepresentative.exactTRawBounded
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTRepresentative parameters M) :
    parameters.ExactTRawBounded M.data.incidence := by
  have hport : M.data.incidence.portCount = 4 * M.data.incidence.atomCount :=
    M.data.incidence.portCount_eq_four_mul_atomCount
      M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts
  have hports : M.data.incidence.portCount ≤ 4 * parameters.exactTAtomBound := by
    rw [hport]
    exact Nat.mul_le_mul_left 4 hT.atomCount_le_exactTAtomBound
  refine ⟨hT.atomCount_le_exactTAtomBound, ?_, hports,
    hT.lineCount_le_exactTLineBound, le_of_eq hT.2.2.1⟩
  exact le_trans (M.data.incidence.edgeCount_le_portCount_add_lineCount
      M.wellFormed.linePathWellFormed)
    (Nat.add_le_add hports hT.lineCount_le_exactTLineBound)

end MoleculeData

open MoleculeData

/-! ## The finite code -/

abbrev ExactTBoundedRawIncidence (parameters : Definition320TParameters) :=
  RawIncidenceWithBoundedCounts parameters.exactTAtomBound
    (4 * parameters.exactTAtomBound + parameters.exactTLineBound)
    (4 * parameters.exactTAtomBound) parameters.exactTLineBound 0

abbrev ExactTMoleculeDataCode (parameters : Definition320TParameters) :=
  Σ raw : ExactTBoundedRawIncidence parameters,
    LayerDataWithBounds raw.1 parameters.exactTBounds × InitialLinkData raw.1

theorem exactTMoleculeDataCode_finite (parameters : Definition320TParameters) :
    Finite (ExactTMoleculeDataCode parameters) := by
  letI : Finite (ExactTBoundedRawIncidence parameters) :=
    rawIncidenceWithBoundedCounts_finite _ _ _ _ _
  letI (raw : ExactTBoundedRawIncidence parameters) :
      Finite (LayerDataWithBounds raw.1 parameters.exactTBounds) :=
    layerDataWithBounds_finite raw.1 parameters.exactTBounds
  letI (raw : ExactTBoundedRawIncidence parameters) : Finite (InitialLinkData raw.1) :=
    initialLinkData_finite raw.1
  infer_instance

/-- The code of one corrected `T` representative: its molecule data.  No label
component is needed, because Definition 3.20(3) labels the unique root line
`1`. -/
def exactTRepresentativeCode {parameters : Definition320TParameters}
    (M : {M : LabeledMolecule // ExactIsTRepresentative parameters M}) :
    ExactTMoleculeDataCode parameters :=
  ⟨⟨M.1.data.incidence, M.2.exactTRawBounded⟩,
    (⟨M.1.data.layers, M.2.layers_bounds_eq⟩, M.1.data.links)⟩

/-- Representatives with the same code are equivalent: equal data, and equal
root labels because both label every root line `1`. -/
theorem labeledMoleculeEquivalent_of_exactTRepresentativeCode_eq
    {parameters : Definition320TParameters}
    (M N : {M : LabeledMolecule // ExactIsTRepresentative parameters M})
    (hcode : exactTRepresentativeCode M = exactTRepresentativeCode N) :
    LabeledMoleculeEquivalent M.1 N.1 := by
  have hrootM := M.2.2.2.2.1.2
  have hrootN := N.2.2.2.2.1.2
  rcases M with ⟨⟨⟨incidenceM, layersM, linksM⟩, wellFormedM, labelsM⟩, hTM⟩
  rcases N with ⟨⟨⟨incidenceN, layersN, linksN⟩, wellFormedN, labelsN⟩, hTN⟩
  unfold exactTRepresentativeCode at hcode
  obtain ⟨hraw, hrest⟩ := Sigma.mk.inj_iff.mp hcode
  have hincidence : incidenceM = incidenceN := Subtype.ext_iff.mp hraw
  subst hincidence
  have hrest' := eq_of_heq hrest
  obtain ⟨hlayers, hlinks⟩ := Prod.mk.inj hrest'
  have hlayers' : layersM = layersN := Subtype.ext_iff.mp hlayers
  subst hlayers'
  subst hlinks
  apply labeledMoleculeEquivalent_of_eq_data_of_rootLabels
  intro line hroot
  rw [hrootN line hroot, hrootM line hroot]

/-- **The corrected Definition-3.20 `T` quotient is finite, with no
compatibility hypothesis.** -/
theorem exactDefinition320T_finite_of_parameters
    (parameters : Definition320TParameters) : Finite (ExactDefinition320T parameters) := by
  classical
  letI : Finite (ExactTMoleculeDataCode parameters) :=
    exactTMoleculeDataCode_finite parameters
  refine Finite.of_injective
    (fun c : ExactDefinition320T parameters => exactTRepresentativeCode (Quotient.out c)) ?_
  intro first second hcode
  calc
    first = Quotient.mk _ (Quotient.out first) := (Quotient.out_eq first).symm
    _ = Quotient.mk _ (Quotient.out second) :=
        Quotient.sound (labeledMoleculeEquivalent_of_exactTRepresentativeCode_eq
          (Quotient.out first) (Quotient.out second) hcode)
    _ = second := Quotient.out_eq second

instance instFiniteExactDefinition320T (parameters : Definition320TParameters) :
    Finite (ExactDefinition320T parameters) :=
  exactDefinition320T_finite_of_parameters parameters

/-- An unconditional finite enumeration of the corrected `T` quotient. -/
def exactDefinition320TEnumerationOfParameters (parameters : Definition320TParameters) :
    FiniteEnumeration (ExactDefinition320T parameters) :=
  FiniteEnumeration.ofFinite _

end

end Boltzmann.Molecule
