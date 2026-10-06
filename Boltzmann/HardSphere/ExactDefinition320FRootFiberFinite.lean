module

public import Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds
public import Boltzmann.HardSphere.Remark513Equation532BoundedRawIncidenceFiniteCode
public import Boltzmann.HardSphere.FixedBoundsLayerDataFinite
public import Boltzmann.HardSphere.Remark513Equation532BoundedSingleLayerNormalizedFiniteCode
public import Boltzmann.Molecule.Proposition325SourceExactFRootFiberEnumerationBoundary
public import Boltzmann.Molecule.FiniteEnumerationOfFinite

/-!
# Track B, gates B2.2 and B2.3: finite corrected regular-F root fibers

Locked source: Definition 3.3 (printed page 26) fixes labeled-molecule
equivalence as "same molecule structure and the same labels for root
particle lines", with `[M]` obtained by relabeling non-root particle lines;
Definition 3.20(1) (pages 31-32) sums over such classes; equation (3.17)
(page 34) fixes the literal root set `r(M) = H`.  Proposition 7.2, proof
part 1 (page 63) and Proposition 10.4(1) (page 96) bound the size of every
such molecule by the displayed parameters.

Encoding.  A class in the fixed-root fiber is sent to the complete molecule
data of one representative together with the root labels of that
representative (values in `H`).  Two representatives with literally equal
molecule data and equal root labels are equivalent through the identity
structure isomorphism, so the code is injective on classes.  All five raw
carrier counts are bounded by gate B2.1, the physical interval is the
literal `[1 : ell]`, and the root labels lie in the finite set `H`, so the
code type is finite by the committed bounded-carrier finite codes.  No
canonical representative, no label normalization, and no comparison with
the legacy `IsFRepresentative` carrier is used.

This proves finiteness and supplies the enumeration record.  It proves no
cardinality estimate, no equation (7.2), and no Proposition 7.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace MoleculeData

/-- The literal physical interval `[1 : ell]` of Definition 3.20(1a). -/
def Definition320Parameters.exactFBounds (parameters : Definition320Parameters) :
    LayerBounds :=
  ⟨1, parameters.ell, parameters.ell_positive⟩

/-- Two layer intervals with the same endpoints are equal. -/
theorem _root_.Boltzmann.Molecule.LayerBounds.ext' {first second : LayerBounds}
    (hlo : first.ellLo = second.ellLo) (hhi : first.ellHi = second.ellHi) :
    first = second := by
  cases first
  cases second
  simp only at hlo hhi
  subst hlo
  subst hhi
  rfl

/-- A corrected regular-`F` representative has exactly the interval `[1 : ell]`. -/
theorem ExactIsFRepresentative.layers_bounds_eq
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M) :
    M.data.layers.bounds = parameters.exactFBounds :=
  LayerBounds.ext' hF.1 hF.2.1

/-- The five raw-count bounds of gate B2.1, packaged as one predicate on raw
incidence data. -/
def Definition320Parameters.ExactFRawBounded (parameters : Definition320Parameters)
    (raw : RawIncidence) : Prop :=
  raw.atomCount ≤ parameters.exactFAtomBound ∧
    raw.edgeCount ≤ 4 * parameters.exactFAtomBound + parameters.exactFLineBound ∧
    raw.portCount ≤ 4 * parameters.exactFAtomBound ∧
    raw.lineCount ≤ parameters.exactFLineBound ∧
    raw.linkCount ≤ parameters.particleCap 1 * parameters.clusterCap 1 ^ 2

/-- Gate B2.1 in packaged form. -/
theorem ExactIsFRepresentative.exactFRawBounded
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M) :
    parameters.ExactFRawBounded M.data.incidence :=
  ⟨hF.atomCount_le_exactFAtomBound, hF.edgeCount_le,
    hF.portCount_le_four_mul_exactFAtomBound, hF.lineCount_le_exactFLineBound,
    hF.linkCount_le⟩

end MoleculeData

open MoleculeData

/-! ## The finite code type -/

/-- Bounded raw carriers of a corrected regular-`F` representative, in the
committed bounded-count carrier. -/
abbrev ExactFBoundedRawIncidence (parameters : Definition320Parameters) :=
  RawIncidenceWithBoundedCounts parameters.exactFAtomBound
    (4 * parameters.exactFAtomBound + parameters.exactFLineBound)
    (4 * parameters.exactFAtomBound) parameters.exactFLineBound
    (parameters.particleCap 1 * parameters.clusterCap 1 ^ 2)

/-- Complete molecule data with bounded raw counts and the literal interval
`[1 : ell]`. -/
abbrev ExactFMoleculeDataCode (parameters : Definition320Parameters) :=
  Σ raw : ExactFBoundedRawIncidence parameters,
    LayerDataWithBounds raw.1 parameters.exactFBounds × InitialLinkData raw.1

/-- Molecule data code together with the root labels, valued in the literal
root set `H`; a non-root line carries `none`. -/
abbrev ExactFRootFiberCode (parameters : Definition320Parameters) (H : Finset ℕ) :=
  Σ code : ExactFMoleculeDataCode parameters, (code.1.1.Line → Option {n : ℕ // n ∈ H})

theorem exactFMoleculeDataCode_finite (parameters : Definition320Parameters) :
    Finite (ExactFMoleculeDataCode parameters) := by
  letI : Finite (ExactFBoundedRawIncidence parameters) :=
    rawIncidenceWithBoundedCounts_finite _ _ _ _ _
  letI (raw : ExactFBoundedRawIncidence parameters) :
      Finite (LayerDataWithBounds raw.1 parameters.exactFBounds) :=
    layerDataWithBounds_finite raw.1 parameters.exactFBounds
  letI (raw : ExactFBoundedRawIncidence parameters) :
      Finite (InitialLinkData raw.1) :=
    initialLinkData_finite raw.1
  infer_instance

theorem exactFRootFiberCode_finite (parameters : Definition320Parameters)
    (H : Finset ℕ) : Finite (ExactFRootFiberCode parameters H) := by
  letI : Finite (ExactFMoleculeDataCode parameters) :=
    exactFMoleculeDataCode_finite parameters
  infer_instance

/-! ## Encoding representatives -/

/-- The code of one corrected representative whose literal root-label set is
`H`. -/
def exactFRepresentativeCode {parameters : Definition320Parameters} {H : Finset ℕ}
    (M : {M : LabeledMolecule // ExactIsFRepresentative parameters M})
    (hH : M.1.labels.rootLabelSet M.1.data.layers = H) :
    ExactFRootFiberCode parameters H :=
  ⟨⟨⟨M.1.data.incidence, M.2.exactFRawBounded⟩,
      (⟨M.1.data.layers, M.2.layers_bounds_eq⟩, M.1.data.links)⟩,
    fun line =>
      if hroot : M.1.data.layers.IsRootLine line then
        some ⟨M.1.labels line, by
          rw [← hH]
          exact Finset.mem_image_of_mem _
            ((M.1.data.layers.mem_rootLines line).mpr hroot)⟩
      else none⟩

/-- Equal molecule data and equal root labels give Definition 3.3
equivalence through the identity structure isomorphism. -/
theorem labeledMoleculeEquivalent_of_eq_data_of_rootLabels
    {data : MoleculeData} {wellFormedFirst wellFormedSecond : data.WellFormed}
    {labelsFirst labelsSecond : LineLabeling data.incidence ℕ}
    (hroot : ∀ line, data.layers.IsRootLine line →
      labelsSecond line = labelsFirst line) :
    LabeledMoleculeEquivalent ⟨data, wellFormedFirst, labelsFirst⟩
      ⟨data, wellFormedSecond, labelsSecond⟩ :=
  ⟨⟨MoleculeDataIso.refl data, fun line hline => hroot line hline⟩⟩

/-- Representatives with the same code are equivalent. -/
theorem labeledMoleculeEquivalent_of_exactFRepresentativeCode_eq
    {parameters : Definition320Parameters} {H : Finset ℕ}
    (M N : {M : LabeledMolecule // ExactIsFRepresentative parameters M})
    (hM : M.1.labels.rootLabelSet M.1.data.layers = H)
    (hN : N.1.labels.rootLabelSet N.1.data.layers = H)
    (hcode : exactFRepresentativeCode M hM = exactFRepresentativeCode N hN) :
    LabeledMoleculeEquivalent M.1 N.1 := by
  rcases M with ⟨⟨⟨incidenceM, layersM, linksM⟩, wellFormedM, labelsM⟩, hFM⟩
  rcases N with ⟨⟨⟨incidenceN, layersN, linksN⟩, wellFormedN, labelsN⟩, hFN⟩
  unfold exactFRepresentativeCode at hcode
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

/-! ## Encoding the fixed-root fiber -/

/-- A representative of a class in the fiber over `H` has literal root-label
set `H`. -/
theorem rootLabelSet_out_eq {parameters : Definition320Parameters} {H : Finset ℕ}
    (fiber : ExactDefinition320FRootFiber parameters H) :
    (Quotient.out fiber.1).1.labels.rootLabelSet
        (Quotient.out fiber.1).1.data.layers = H := by
  have hclass := fiber.2
  rw [← Quotient.out_eq fiber.1] at hclass
  exact hclass

/-- The code of a class: the code of a chosen representative. -/
def exactFRootFiberEncode {parameters : Definition320Parameters} {H : Finset ℕ}
    (fiber : ExactDefinition320FRootFiber parameters H) :
    ExactFRootFiberCode parameters H :=
  exactFRepresentativeCode (Quotient.out fiber.1) (rootLabelSet_out_eq fiber)

/-- Classes with the same code coincide. -/
theorem exactFRootFiberEncode_injective (parameters : Definition320Parameters)
    (H : Finset ℕ) :
    Function.Injective (exactFRootFiberEncode (parameters := parameters) (H := H)) := by
  intro first second hcode
  apply Subtype.ext
  have hequivalent :=
    labeledMoleculeEquivalent_of_exactFRepresentativeCode_eq
      (Quotient.out first.1) (Quotient.out second.1)
      (rootLabelSet_out_eq first) (rootLabelSet_out_eq second) hcode
  calc
    first.1 = Quotient.mk _ (Quotient.out first.1) := (Quotient.out_eq first.1).symm
    _ = Quotient.mk _ (Quotient.out second.1) := Quotient.sound hequivalent
    _ = second.1 := Quotient.out_eq second.1

/-- **B2.2.**  Every fixed-root fiber of the corrected regular-`F` quotient is
finite. -/
theorem exactDefinition320FRootFiber_finite (parameters : Definition320Parameters)
    (H : Finset ℕ) : Finite (ExactDefinition320FRootFiber parameters H) := by
  letI : Finite (ExactFRootFiberCode parameters H) :=
    exactFRootFiberCode_finite parameters H
  exact Finite.of_injective _ (exactFRootFiberEncode_injective parameters H)

instance instFiniteExactDefinition320FRootFiber (parameters : Definition320Parameters) (H : Finset ℕ) :
    Finite (ExactDefinition320FRootFiber parameters H) :=
  exactDefinition320FRootFiber_finite parameters H

/-! ## The enumeration record -/

/-- **B2.3.**  A finite enumeration of every corrected regular-`F` root fiber. -/
def exactDefinition320FRootFiberEnumeration (parameters : Definition320Parameters)
    (H : Finset ℕ) : FiniteEnumeration (ExactDefinition320FRootFiber parameters H) :=
  FiniteEnumeration.ofFinite _

/-- The source-exact regular-`F` enumeration record of equation (3.17), now
inhabited unconditionally. -/
def proposition325SourceExactFRootFiberEnumerations
    (parameters : Proposition325Parameters) :
    Proposition325SourceExactFRootFiberEnumerations parameters where
  f ell H := exactDefinition320FRootFiberEnumeration (parameters.fParameters ell) H.1

end

end Boltzmann.Molecule
