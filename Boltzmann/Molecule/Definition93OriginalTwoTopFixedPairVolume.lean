module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition
public import Boltzmann.Molecule.Definition73FixedPhaseFiber
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Native original two-TOP fixed boundary

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The ORIGINAL fixed labels are exactly F.top0 and G.top1. Their ordered
phase chart preserves native ALL-fixed volume with scalar one. Distinct
labels follow from actual top-port ownership and F != G, not a supplied
cardinality or coordinate-independence premise. The chart reads the same
original edge labels in the original order.

Every fixed end is genuinely a top end, so the existing FixedTopPhase
carrier is also identified with ALL-fixed phases by their literal raw
labels, with native volume preserved. No fixed flag is changed. The
intended bond G.top0=F.bottom1 is not needed for these boundary-only facts;
neither exhaustiveness, no-empty, atom kind, radius nor dimension positivity
is assumed. This is not a source equality or a claim about physical fibers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopFixedPairVolume

open Classical MeasureTheory
open RetainedFixedTopDisintegration

noncomputable section

section Pair

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
      edge = (presentations G).topEdgeAtSlot 1)

private def fixedSlotEquiv : Fin 2 ≃ Definition73FixedEdge data.incidence := by
  let first : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).topEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let second : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  have distinct : first ≠ second := by
    intro equal
    have same : (presentations F).topEdgeAtSlot 0 =
        (presentations G).topEdgeAtSlot 1 := congrArg Subtype.val equal
    have owners : (F, (0 : Fin 2)) = (G, (1 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective
        wellFormed.linePathWellFormed presentations same
    exact different (congrArg Prod.fst owners)
  exact Equiv.ofBijective (fun slot : Fin 2 => if slot = 0 then first else second)
    ⟨by
      intro left right equal
      fin_cases left <;> fin_cases right <;> simp_all,
      by
      intro edge
      rcases (fixed_shape edge.val).mp edge.property with left | right
      · exact ⟨0, by simpa only [ite_true] using (Subtype.ext left.symm : first = edge)⟩
      · exact ⟨1, by simpa only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          using (Subtype.ext right.symm : second = edge)⟩⟩

/-- Exact ordered coordinates on the original ALL-fixed carrier. -/
def fixedPairChart (d : ℕ) :
    Definition73FixedPhaseConfiguration d data.incidence ≃ᵐ PhasePoint d × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedSlotEquiv data wellFormed F G different presentations fixed_shape)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))

/-- The chart reads F.top0 first and G.top1 second, without relabelling. -/
theorem fixedPairChart_apply (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    fixedPairChart data wellFormed F G different presentations fixed_shape d fixed =
      (fixed ⟨(presentations F).topEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩,
        fixed ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩) := rfl

/-- Restricting the original phase configuration gives the literal top reads. -/
theorem fixedPairChart_restrict (d : ℕ)
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence) :
    fixedPairChart data wellFormed F G different presentations fixed_shape d
        (definition73RestrictFixedPhase d data.incidence phases) =
      (phases ((presentations F).topEdgeAtSlot 0),
        phases ((presentations G).topEdgeAtSlot 1)) := rfl

/-- Native ALL-fixed volume becomes the native ordered phase-pair volume,
with scalar one, also in dimension zero. -/
theorem measurePreserving_fixedPairChart (d : ℕ) :
    MeasurePreserving (fixedPairChart data wellFormed F G different presentations fixed_shape d)
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedSlotEquiv data wellFormed F G different presentations fixed_shape)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
        (fixedSlotEquiv data wellFormed F G different presentations fixed_shape))
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp reindex

end Pair

section FixedTop

variable (data : MoleculeData) (F G : data.incidence.Atom)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
      edge = (presentations G).topEdgeAtSlot 1)

include fixed_shape in
/-- Each original fixed label is actually a top end, as derived from its
fixed nonempty-end form and its original top-port incidence. -/
theorem fixedEnd_isTopEnd (edge : data.incidence.Edge)
    (fixed : edge ∈ data.incidence.fixedEndEdges) : data.incidence.IsTopEnd edge := by
  have form := (data.incidence.mem_fixedEndEdges edge).mp fixed
  have endMember := (data.incidence.mem_endEdges edge).mpr (Or.inr (Or.inl form))
  rcases (fixed_shape edge).mp fixed with first | second
  · rw [first] at endMember ⊢
    exact (data.incidence.isTopEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨(presentations F).topPortAtSlot 0,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_topPortsAt F _).mp
          ((presentations F).topPortAtSlot_mem 0)).2⟩⟩
  · rw [second] at endMember ⊢
    exact (data.incidence.isTopEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨(presentations G).topPortAtSlot 1,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_topPortsAt G _).mp
          ((presentations G).topPortAtSlot_mem 1)).2⟩⟩

private def fixedTopEdgeEquiv :
    FixedTopEdge data.incidence ≃ Definition73FixedEdge data.incidence where
  toFun edge := ⟨edge.val.val, edge.property⟩
  invFun edge := ⟨⟨edge.val,
    fixedEnd_isTopEnd data F G presentations fixed_shape edge.val edge.property⟩,
    edge.property⟩
  left_inv edge := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv edge := by
    apply Subtype.ext
    rfl

/-- Identify ALL-fixed phases with the existing retained-TOP parameter
carrier by the same original edge labels, without changing any fixed flag. -/
def fixedTopChart (d : ℕ) :
    Definition73FixedPhaseConfiguration d data.incidence ≃ᵐ FixedTopPhase d data.incidence :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedTopEdgeEquiv data F G presentations fixed_shape)).symm

/-- The retained-top chart is the literal original fixed-edge reader. -/
theorem fixedTopChart_apply (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (edge : FixedTopEdge data.incidence) :
    fixedTopChart data F G presentations fixed_shape d fixed edge =
      fixed ⟨edge.val.val, edge.property⟩ := rfl

/-- The ALL-fixed and fixed-TOP native volumes agree with scalar one. -/
theorem measurePreserving_fixedTopChart (d : ℕ) :
    MeasurePreserving (fixedTopChart data F G presentations fixed_shape d)
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      (volume : Measure (FixedTopPhase d data.incidence)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedTopEdgeEquiv data F G presentations fixed_shape)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
        (fixedTopEdgeEquiv data F G presentations fixed_shape))

end FixedTop

end

end Boltzmann.Molecule.OriginalTwoTopFixedPairVolume
