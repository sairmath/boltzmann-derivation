module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPhysicalCover
public import Boltzmann.HardSphere.Remark513Equation532BoundedSingleLayerNormalizedFiniteCode
public import Boltzmann.HardSphere.Remark513Equation532Normalization

/-!
# A quantitative code for the one-layer truncation top classes

The existing physical cover proves finiteness of these classes.  Here each
class is sent to a normalized zero-link single-layer molecule whose raw
counts are bounded by the top clause.  The already proved bounded-molecule
code then gives an explicit count; no numerical epsilon estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualTruncationTopClassCount

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open MoleculeData
open Section6ActualPositiveLayerTruncationPhysicalCover
open scoped BigOperators

noncomputable section

def particleCap (caps : Definition320Parameters) : ℕ :=
  3 * caps.clusterCap caps.ell

def rawCap (caps : Definition320Parameters) : ℕ :=
  5 * (caps.recollisionCap + 2) * (particleCap caps + 1)

private theorem top_raw_count_bounds
    (caps : Definition320Parameters) (s : ℕ)
    (positive : 1 ≤ particleCap caps)
    (representative : topRepresentative caps s) :
    let B := rawCap caps
    representative.1.molecule.data.incidence.atomCount ≤ B ∧
      representative.1.molecule.data.incidence.edgeCount ≤ B ∧
      representative.1.molecule.data.incidence.portCount ≤ B ∧
      representative.1.molecule.data.incidence.lineCount ≤ particleCap caps ∧
      representative.1.molecule.data.incidence.linkCount ≤ 0 := by
  let M := representative.1
  have top : Definition320TruncationTopClause caps
      M.molecule.data M.molecule.wellFormed := representative.2.2.2.1
  have topLines : M.molecule.data.layers.linesOccurringAt
      M.molecule.data.layers.bounds.top = Finset.univ := by
    ext line
    simp only [Finset.mem_univ, iff_true]
    exact definition57320_line_mem_top M.isSingleLayerAt line
  have topAtoms : M.molecule.data.layers.atomsAt
      M.molecule.data.layers.bounds.top = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    apply M.molecule.data.layers.mem_atomsAt _ atom |>.mpr
    apply Subtype.ext
    have lower := AtomLayer.lower_le (M.molecule.data.layers.atomLayer atom)
    have upper := AtomLayer.le_upper (M.molecule.data.layers.atomLayer atom)
    change (M.molecule.data.layers.atomLayer atom).1 =
      M.molecule.data.layers.bounds.ellHi
    have single := M.lowestLayer_eq.trans M.highestLayer_eq.symm
    omega
  have lines : M.molecule.data.incidence.lineCount ≤ particleCap caps := by
    have bound := top.2.2.1
    rw [topLines] at bound
    simpa only [particleCap, Finset.card_univ, Identity.card] using bound
  have atoms : M.molecule.data.incidence.atomCount ≤
      particleCap caps + 2 * caps.recollisionCap := by
    have localCount := M.molecule.data.section15ExactLayer_atom_count_le_lines_add_rank
      M.molecule.wellFormed M.molecule.data.layers.bounds.top
    have rank := top.2.2.2.1
    rw [topAtoms, topLines] at localCount
    rw [topAtoms] at rank
    simp only [Finset.card_univ, Identity.card] at localCount
    dsimp only [particleCap] at lines ⊢
    omega
  have ports : M.molecule.data.incidence.portCount ≤
      4 * (particleCap caps + 2 * caps.recollisionCap) := by
    rw [M.molecule.data.incidence.portCount_eq_four_mul_atomCount
      M.molecule.wellFormed.atomsHaveTwoTopPorts M.molecule.wellFormed.atomsHaveTwoBottomPorts]
    exact Nat.mul_le_mul_left 4 atoms
  have edges : M.molecule.data.incidence.edgeCount ≤
      4 * (particleCap caps + 2 * caps.recollisionCap) + particleCap caps :=
    (M.molecule.data.incidence.edgeCount_le_portCount_add_lineCount
      M.molecule.wellFormed.linePathWellFormed).trans (Nat.add_le_add ports lines)
  have noLinks : M.molecule.data.incidence.linkCount = 0 := representative.2.2.1
  have gammaTimes : caps.recollisionCap ≤
      caps.recollisionCap * particleCap caps := by
    simpa using Nat.mul_le_mul_left caps.recollisionCap positive
  have budgetAtom : particleCap caps + 2 * caps.recollisionCap ≤ rawCap caps := by
    dsimp [rawCap]
    nlinarith
  have budgetEdge :
      4 * (particleCap caps + 2 * caps.recollisionCap) + particleCap caps ≤
        rawCap caps := by
    dsimp [rawCap]
    nlinarith
  have budgetPort : 4 * (particleCap caps + 2 * caps.recollisionCap) ≤
      rawCap caps := by
    dsimp [rawCap]
    nlinarith
  dsimp only
  exact ⟨atoms.trans budgetAtom, edges.trans budgetEdge,
    ports.trans budgetPort, lines, noLinks.le⟩

private abbrev CountCode (caps : Definition320Parameters) :=
  Σ p : Fin (particleCap caps + 1),
    BoundedSingleLayerNormalizedLabeledMolecule
      (rawCap caps) (rawCap caps) (rawCap caps) (rawCap caps) 0 caps.ell p.1

private def normalizedCode (caps : Definition320Parameters) (s : ℕ)
    (positive : 1 ≤ particleCap caps) (cls : topClass caps s) : CountCode caps := by
  let representative := Quotient.out cls
  let M := representative.1
  let roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s :=
    representative.2.2.2.2
  let normalized := remark513NormalizedOneLayerMolecule M s roots
  have bounds := top_raw_count_bounds caps s positive representative
  let p := M.molecule.data.incidence.lineCount
  refine ⟨⟨p, Nat.lt_succ_of_le bounds.2.2.2.1⟩, ⟨normalized.molecule, ?_⟩⟩
  have particleLeBudget : particleCap caps ≤ rawCap caps := by
    dsimp [rawCap]
    nlinarith [Nat.zero_le caps.recollisionCap]
  have raw : normalized.molecule.data.incidence.atomCount ≤ rawCap caps ∧
      normalized.molecule.data.incidence.edgeCount ≤ rawCap caps ∧
      normalized.molecule.data.incidence.portCount ≤ rawCap caps ∧
      normalized.molecule.data.incidence.lineCount ≤ rawCap caps ∧
      normalized.molecule.data.incidence.linkCount ≤ 0 := by
    change M.molecule.data.incidence.atomCount ≤ rawCap caps ∧
      M.molecule.data.incidence.edgeCount ≤ rawCap caps ∧
      M.molecule.data.incidence.portCount ≤ rawCap caps ∧
      M.molecule.data.incidence.lineCount ≤ rawCap caps ∧
      M.molecule.data.incidence.linkCount ≤ 0
    exact ⟨bounds.1, bounds.2.1, bounds.2.2.1,
      bounds.2.2.2.1.trans particleLeBudget, bounds.2.2.2.2⟩
  refine ⟨raw, normalized.isSingleLayerAt, ?_, ?_⟩
  · change M.molecule.data.incidence.particleLineNumber = p
    simp only [RawIncidence.particleLineNumber_eq_lineCount, p]
  · exact remark513NormalizedRepresentative_isNormalized M.molecule s roots

private theorem normalizedCode_injective (caps : Definition320Parameters) (s : ℕ)
    (positive : 1 ≤ particleCap caps) :
    Function.Injective (normalizedCode caps s positive) := by
  intro first second same
  have sameMolecule :
      (normalizedCode caps s positive first).2.1 =
        (normalizedCode caps s positive second).2.1 :=
    congrArg (fun code : CountCode caps => code.2.1) same
  let firstRep := Quotient.out first
  let secondRep := Quotient.out second
  let firstRoots : firstRep.1.molecule.labels.rootLabelSet firstRep.1.molecule.data.layers =
      Finset.Icc 1 s := firstRep.2.2.2.2
  let secondRoots : secondRep.1.molecule.labels.rootLabelSet secondRep.1.molecule.data.layers =
      Finset.Icc 1 s := secondRep.2.2.2.2
  have normalizedEqual :
      remark513NormalizedRepresentative firstRep.1.molecule s firstRoots =
        remark513NormalizedRepresentative secondRep.1.molecule s secondRoots := by
    change (remark513NormalizedOneLayerMolecule firstRep.1 s firstRoots).molecule =
      (remark513NormalizedOneLayerMolecule secondRep.1 s secondRoots).molecule at sameMolecule
    simpa only [remark513NormalizedOneLayerMolecule_molecule] using sameMolecule
  have related : LabeledMoleculeEquivalent firstRep.1.molecule secondRep.1.molecule := by
    have firstIso := remark513NormalizedRepresentativeIso firstRep.1.molecule s firstRoots
    have secondIso := remark513NormalizedRepresentativeIso secondRep.1.molecule s secondRoots
    rw [normalizedEqual] at firstIso
    exact ⟨firstIso.trans secondIso.symm⟩
  calc
    first = Quotient.mk _ firstRep := (Quotient.out_eq first).symm
    _ = Quotient.mk _ secondRep := Quotient.sound related
    _ = second := Quotient.out_eq second

/-- The actual one-layer top quotient has a finite explicit zero-link code.
Only its original top clause and root normalization enter the count. -/
theorem topClass_card_le (caps : Definition320Parameters) (s : ℕ)
    (positive : 1 ≤ particleCap caps) :
    Nat.card (topClass caps s) ≤
      (particleCap caps + 1) *
        (rawCap caps + 1) ^ (8 * rawCap caps + 4) := by
  letI : Finite (topClass caps s) := topClass_finite caps s
  letI (p : Fin (particleCap caps + 1)) : Finite
      (BoundedSingleLayerNormalizedLabeledMolecule
        (rawCap caps) (rawCap caps) (rawCap caps) (rawCap caps) 0 caps.ell p.1) :=
    boundedSingleLayerNormalizedLabeledMolecule_finite _ _ _ _ _ _ _
  letI (p : Fin (particleCap caps + 1)) : Fintype
      (BoundedSingleLayerNormalizedLabeledMolecule
        (rawCap caps) (rawCap caps) (rawCap caps) (rawCap caps) 0 caps.ell p.1) :=
    Fintype.ofFinite _
  letI : Finite (CountCode caps) := inferInstance
  have code := Nat.card_le_card_of_injective (normalizedCode caps s positive)
    (normalizedCode_injective caps s positive)
  have three : 3 ≤ rawCap caps := by dsimp [rawCap]; nlinarith
  have cap : particleCap caps ≤ rawCap caps := by dsimp [rawCap]; nlinarith
  calc
    Nat.card (topClass caps s) ≤ Nat.card (CountCode caps) := code
    _ = ∑ p : Fin (particleCap caps + 1), Nat.card
        (BoundedSingleLayerNormalizedLabeledMolecule
          (rawCap caps) (rawCap caps) (rawCap caps) (rawCap caps) 0 caps.ell p.1) := by
      simp only [CountCode, Nat.card_sigma]
    _ ≤ ∑ _p : Fin (particleCap caps + 1),
        (rawCap caps + 1) ^ (8 * rawCap caps + 4) := by
      apply Finset.sum_le_sum
      intro p _
      exact boundedSingleLayerNormalizedLabeledMolecule_zeroLinks_card_le
        (rawCap caps) caps.ell p.1 three ((Nat.le_of_lt_succ p.2).trans cap)
    _ = (particleCap caps + 1) *
        (rawCap caps + 1) ^ (8 * rawCap caps + 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Restricting to tops genuinely attained by the original bad-word source
cannot increase the explicit class count. -/
theorem actualSourceTopClass_card_le
    (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (caps : Definition320Parameters) (s : ℕ)
    (positive : 1 ≤ particleCap caps) :
    Nat.card (actualSourceTopClass d epsilon tau caps s) ≤
      (particleCap caps + 1) *
        (rawCap caps + 1) ^ (8 * rawCap caps + 4) := by
  letI : Finite (topClass caps s) := topClass_finite caps s
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    (topClass_card_le caps s positive)

end
end Boltzmann.Estimates.Section6ActualTruncationTopClassCount
