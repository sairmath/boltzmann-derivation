module

public import Boltzmann.HardSphere.ExactDefinition320FTruncationErrorRootFiberFinite
public import Boltzmann.Molecule.ExactDefinition320TError

/-!
# Finite fixed-root fibers of the corrected error family `T^err`

Locked source: arXiv:2408.07818v3, Definition 3.20(3), printed page 32:

> "Define also `T^err_{Lambda_ell}` to be the set of `[M]` such that `M` is
> obtained from a molecule in `T_{Lambda_ell}` by joining two edges `e_1` and
> `e_2` with an extra O-atom."

A corrected `T^err` representative carries a certified O-creation from a
corrected `T` representative.  The creation certificate supplies a line
equivalence, a link equivalence, an equality of layer intervals, and an
equivalence between the target atoms other than the inserted one and the
source atoms.  Hence the target has the source's particle lines, the source's
initial links, the source's layer interval, and exactly one atom more.  With
the `T` carrier bounds already proved this bounds all five raw carriers of a
`T^err` representative, and the fixed-root fiber is finite by the same code as
the regular family.

No cardinality estimate, no equation (3.19), no integral realization, and no
Proposition 3.25 statement follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace MoleculeData

/-! ## Carrier transport along one certified O-creation -/

/-- An O-creation adds exactly one atom. -/
theorem atomCount_eq_of_oCreation {source target : MoleculeData}
    (creation : OCreation source target) :
    target.incidence.atomCount = source.incidence.atomCount + 1 := by
  classical
  have hcard : Fintype.card {atom : target.incidence.Atom // atom ≠ creation.site.atom} =
      Fintype.card source.incidence.Atom := Fintype.card_congr creation.atomEquiv
  have hcompl : Fintype.card {atom : target.incidence.Atom // atom ≠ creation.site.atom} =
      Fintype.card target.incidence.Atom - 1 := by
    have := Fintype.card_subtype_compl (fun atom : target.incidence.Atom =>
      atom = creation.site.atom)
    rw [Fintype.card_subtype_eq] at this
    exact this
  have hpos : 0 < Fintype.card target.incidence.Atom :=
    Fintype.card_pos_iff.mpr ⟨creation.site.atom⟩
  have hsource : Fintype.card source.incidence.Atom = source.incidence.atomCount :=
    Identity.card
  have htarget : Fintype.card target.incidence.Atom = target.incidence.atomCount :=
    Identity.card
  omega

/-- An O-creation keeps the particle lines. -/
theorem lineCount_eq_of_oCreation {source target : MoleculeData}
    (creation : OCreation source target) :
    target.incidence.lineCount = source.incidence.lineCount := by
  have hcard : Fintype.card target.incidence.Line = Fintype.card source.incidence.Line :=
    Fintype.card_congr creation.lineEquiv
  have hsource : Fintype.card source.incidence.Line = source.incidence.lineCount :=
    Identity.card
  have htarget : Fintype.card target.incidence.Line = target.incidence.lineCount :=
    Identity.card
  omega

/-- An O-creation keeps the initial links. -/
theorem linkCount_eq_of_oCreation {source target : MoleculeData}
    (creation : OCreation source target) :
    target.incidence.linkCount = source.incidence.linkCount := by
  have hcard : Fintype.card target.incidence.Link = Fintype.card source.incidence.Link :=
    Fintype.card_congr creation.linkEquiv
  have hsource : Fintype.card source.incidence.Link = source.incidence.linkCount :=
    Identity.card
  have htarget : Fintype.card target.incidence.Link = target.incidence.linkCount :=
    Identity.card
  omega

/-- An O-creation keeps the layer interval. -/
theorem bounds_eq_of_oCreation {source target : MoleculeData}
    (creation : OCreation source target) :
    target.layers.bounds = source.layers.bounds := creation.bounds_eq

/-! ## The raw carrier bounds of a corrected `T^err` representative -/

theorem ExactIsTErrorRepresentative.layers_bounds_eq
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTErrorRepresentative parameters M) :
    M.data.layers.bounds = parameters.exactTBounds := by
  obtain ⟨generation⟩ := hT
  rw [bounds_eq_of_oCreation generation.created.creation]
  exact generation.source_isExactT.layers_bounds_eq

theorem ExactIsTErrorRepresentative.atomCount_le
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTErrorRepresentative parameters M) :
    M.data.incidence.atomCount ≤ parameters.exactTAtomBound + 1 := by
  obtain ⟨generation⟩ := hT
  rw [atomCount_eq_of_oCreation generation.created.creation]
  exact Nat.add_le_add_right generation.source_isExactT.atomCount_le_exactTAtomBound 1

theorem ExactIsTErrorRepresentative.lineCount_le
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTErrorRepresentative parameters M) :
    M.data.incidence.lineCount ≤ parameters.exactTLineBound := by
  obtain ⟨generation⟩ := hT
  rw [lineCount_eq_of_oCreation generation.created.creation]
  exact generation.source_isExactT.lineCount_le_exactTLineBound

theorem ExactIsTErrorRepresentative.linkCount_le
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTErrorRepresentative parameters M) :
    M.data.incidence.linkCount ≤ 0 := by
  obtain ⟨generation⟩ := hT
  rw [linkCount_eq_of_oCreation generation.created.creation]
  exact le_of_eq generation.source_isExactT.2.2.1

theorem ExactIsTErrorRepresentative.portCount_le
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTErrorRepresentative parameters M) :
    M.data.incidence.portCount ≤ 4 * (parameters.exactTAtomBound + 1) := by
  rw [M.data.incidence.portCount_eq_four_mul_atomCount
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts]
  exact Nat.mul_le_mul_left 4 hT.atomCount_le

theorem ExactIsTErrorRepresentative.edgeCount_le
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTErrorRepresentative parameters M) :
    M.data.incidence.edgeCount ≤
      4 * (parameters.exactTAtomBound + 1) + parameters.exactTLineBound :=
  le_trans (M.data.incidence.edgeCount_le_portCount_add_lineCount
      M.wellFormed.linePathWellFormed)
    (Nat.add_le_add hT.portCount_le hT.lineCount_le)

/-- The five raw counts of a corrected `T^err` representative, packaged. -/
def Definition320TParameters.ExactTErrorRawBounded (parameters : Definition320TParameters)
    (raw : RawIncidence) : Prop :=
  raw.atomCount ≤ parameters.exactTAtomBound + 1 ∧
    raw.edgeCount ≤ 4 * (parameters.exactTAtomBound + 1) + parameters.exactTLineBound ∧
    raw.portCount ≤ 4 * (parameters.exactTAtomBound + 1) ∧
    raw.lineCount ≤ parameters.exactTLineBound ∧
    raw.linkCount ≤ 0

theorem ExactIsTErrorRepresentative.rawBounded
    {parameters : Definition320TParameters} {M : LabeledMolecule}
    (hT : ExactIsTErrorRepresentative parameters M) :
    parameters.ExactTErrorRawBounded M.data.incidence :=
  ⟨hT.atomCount_le, hT.edgeCount_le, hT.portCount_le, hT.lineCount_le, hT.linkCount_le⟩

end MoleculeData

open MoleculeData

/-! ## The finite code and the fibers -/

abbrev ExactTErrorBoundedRawIncidence (parameters : Definition320TParameters) :=
  RawIncidenceWithBoundedCounts (parameters.exactTAtomBound + 1)
    (4 * (parameters.exactTAtomBound + 1) + parameters.exactTLineBound)
    (4 * (parameters.exactTAtomBound + 1)) parameters.exactTLineBound 0

abbrev ExactTErrorMoleculeDataCode (parameters : Definition320TParameters) :=
  Σ raw : ExactTErrorBoundedRawIncidence parameters,
    LayerDataWithBounds raw.1 parameters.exactTBounds × InitialLinkData raw.1

abbrev ExactTErrorRootFiberCode (parameters : Definition320TParameters) (H : Finset ℕ) :=
  Σ code : ExactTErrorMoleculeDataCode parameters,
    (code.1.1.Line → Option {n : ℕ // n ∈ H})

theorem exactTErrorRootFiberCode_finite (parameters : Definition320TParameters)
    (H : Finset ℕ) : Finite (ExactTErrorRootFiberCode parameters H) := by
  letI : Finite (ExactTErrorBoundedRawIncidence parameters) :=
    rawIncidenceWithBoundedCounts_finite _ _ _ _ _
  letI (raw : ExactTErrorBoundedRawIncidence parameters) :
      Finite (LayerDataWithBounds raw.1 parameters.exactTBounds) :=
    layerDataWithBounds_finite raw.1 parameters.exactTBounds
  letI (raw : ExactTErrorBoundedRawIncidence parameters) :
      Finite (InitialLinkData raw.1) := initialLinkData_finite raw.1
  letI : Finite (ExactTErrorMoleculeDataCode parameters) := by infer_instance
  infer_instance

/-- The fixed-root fiber of the corrected `T^err` quotient. -/
abbrev ExactDefinition320TErrorRootFiber
    (parameters : Definition320TParameters) (H : Finset ℕ) :=
  Definition320RootFiber (ExactIsTErrorRepresentative parameters) H

def exactTErrorRepresentativeCode {parameters : Definition320TParameters} {H : Finset ℕ}
    (M : {M : LabeledMolecule // ExactIsTErrorRepresentative parameters M})
    (hH : M.1.labels.rootLabelSet M.1.data.layers = H) :
    ExactTErrorRootFiberCode parameters H :=
  ⟨⟨⟨M.1.data.incidence, M.2.rawBounded⟩,
      (⟨M.1.data.layers, M.2.layers_bounds_eq⟩, M.1.data.links)⟩,
    fun line =>
      if hroot : M.1.data.layers.IsRootLine line then
        some ⟨M.1.labels line, by
          rw [← hH]
          exact Finset.mem_image_of_mem _
            ((M.1.data.layers.mem_rootLines line).mpr hroot)⟩
      else none⟩

theorem labeledMoleculeEquivalent_of_exactTErrorRepresentativeCode_eq
    {parameters : Definition320TParameters} {H : Finset ℕ}
    (M N : {M : LabeledMolecule // ExactIsTErrorRepresentative parameters M})
    (hM : M.1.labels.rootLabelSet M.1.data.layers = H)
    (hN : N.1.labels.rootLabelSet N.1.data.layers = H)
    (hcode : exactTErrorRepresentativeCode M hM = exactTErrorRepresentativeCode N hN) :
    LabeledMoleculeEquivalent M.1 N.1 := by
  rcases M with ⟨⟨⟨incidenceM, layersM, linksM⟩, wellFormedM, labelsM⟩, hTM⟩
  rcases N with ⟨⟨⟨incidenceN, layersN, linksN⟩, wellFormedN, labelsN⟩, hTN⟩
  unfold exactTErrorRepresentativeCode at hcode
  obtain ⟨hdata, hlabels⟩ := Sigma.mk.inj_iff.mp hcode
  obtain ⟨hraw, hrest⟩ := Sigma.mk.inj_iff.mp hdata
  have hincidence : incidenceM = incidenceN := Subtype.ext_iff.mp hraw
  subst hincidence
  have hrest' := eq_of_heq hrest
  obtain ⟨hlayers, hlinks⟩ := Prod.mk.inj hrest'
  have hlayers' : layersM = layersN := Subtype.ext_iff.mp hlayers
  subst hlayers'
  subst hlinks
  have hlabels' := eq_of_heq hlabels
  apply labeledMoleculeEquivalent_of_eq_data_of_rootLabels
  intro line hroot
  have hline := congrFun hlabels' line
  simp only [dite_eq_left hroot, Option.some.injEq, Subtype.mk.injEq] at hline
  exact hline.symm

theorem exactTError_rootLabelSet_out_eq {parameters : Definition320TParameters}
    {H : Finset ℕ} (fiber : ExactDefinition320TErrorRootFiber parameters H) :
    (Quotient.out fiber.1).1.labels.rootLabelSet
        (Quotient.out fiber.1).1.data.layers = H := by
  have hclass := fiber.2
  rw [← Quotient.out_eq fiber.1] at hclass
  exact hclass

def exactTErrorRootFiberEncode {parameters : Definition320TParameters} {H : Finset ℕ}
    (fiber : ExactDefinition320TErrorRootFiber parameters H) :
    ExactTErrorRootFiberCode parameters H :=
  exactTErrorRepresentativeCode (Quotient.out fiber.1) (exactTError_rootLabelSet_out_eq fiber)

theorem exactTErrorRootFiberEncode_injective (parameters : Definition320TParameters)
    (H : Finset ℕ) :
    Function.Injective
      (exactTErrorRootFiberEncode (parameters := parameters) (H := H)) := by
  intro first second hcode
  apply Subtype.ext
  have hequivalent :=
    labeledMoleculeEquivalent_of_exactTErrorRepresentativeCode_eq
      (Quotient.out first.1) (Quotient.out second.1)
      (exactTError_rootLabelSet_out_eq first) (exactTError_rootLabelSet_out_eq second) hcode
  calc
    first.1 = Quotient.mk _ (Quotient.out first.1) := (Quotient.out_eq first.1).symm
    _ = Quotient.mk _ (Quotient.out second.1) := Quotient.sound hequivalent
    _ = second.1 := Quotient.out_eq second.1

/-- **Every fixed-root fiber of the corrected `T^err` quotient is finite.** -/
theorem exactDefinition320TErrorRootFiber_finite (parameters : Definition320TParameters)
    (H : Finset ℕ) : Finite (ExactDefinition320TErrorRootFiber parameters H) := by
  letI : Finite (ExactTErrorRootFiberCode parameters H) :=
    exactTErrorRootFiberCode_finite parameters H
  exact Finite.of_injective _ (exactTErrorRootFiberEncode_injective parameters H)

instance instFiniteExactDefinition320TErrorRootFiber
    (parameters : Definition320TParameters) (H : Finset ℕ) :
    Finite (ExactDefinition320TErrorRootFiber parameters H) :=
  exactDefinition320TErrorRootFiber_finite parameters H

/-- A finite enumeration of every corrected `T^err` root fiber. -/
def exactDefinition320TErrorRootFiberEnumeration (parameters : Definition320TParameters)
    (H : Finset ℕ) : FiniteEnumeration (ExactDefinition320TErrorRootFiber parameters H) :=
  FiniteEnumeration.ofFinite _

end

end Boltzmann.Molecule
