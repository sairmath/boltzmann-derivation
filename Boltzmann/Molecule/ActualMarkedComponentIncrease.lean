module

public import Boltzmann.Molecule.ODeletionExactLayerClusterRank
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Setoid.Basic

/-!
# Actual occupied-component growth in one layer-refining deletion

The occupied components are the literal image of the original exact
positive-rank clusters under their actual complete-component owner map.
An actual O-deletion can split but cannot join physical-layer components.
On the same positive-cluster markers, the target owner partition therefore
maps onto the source partition. The actual pair separated by the deletion
proves that this surjection is not injective, hence the count grows strictly.

The target's own positive-cluster inventory is identified using the proved
individual rank transport, not an assumed count or a total-rank identity.
This is only the one-step count; prefix induction and its budget are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
attribute [local instance] Classical.propDecidable

namespace MoleculeData

/-- Complete physical-layer components occupied by positive-rank exact
clusters, counted by their literal owner image. Zero-rank and C-empty
clusters remain in the original carrier; only the positive filter marks. -/
def exactLayerPositiveComponentNumber (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) : ℕ :=
  ((Finset.univ.filter fun cluster : data.ExactLayerCluster layer =>
    0 < data.exactLayerClusterRecollisionNumber h layer cluster).image
      (data.exactLayerClusterToComponent layer)).card

end MoleculeData

private abbrev c2611_markers (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :=
  {cluster : data.ExactLayerCluster layer //
    0 < data.exactLayerClusterRecollisionNumber h layer cluster}

private def c2611_owner (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    c2611_markers data h layer → data.ExactLayerComponent layer :=
  fun cluster => data.exactLayerClusterToComponent layer cluster.val

private theorem c2611_count_eq_quotient
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.exactLayerPositiveComponentNumber h layer =
      Fintype.card (Quotient (Setoid.ker (c2611_owner data h layer))) := by
  symm
  calc
    _ = Fintype.card (Set.range (c2611_owner data h layer)) :=
      Fintype.card_congr (Setoid.quotientKerEquivRange (c2611_owner data h layer))
    _ = _ := by
      unfold MoleculeData.exactLayerPositiveComponentNumber
      apply Fintype.card_of_finset'
      intro component
      constructor
      · intro member
        obtain ⟨cluster, positive, same⟩ := Finset.mem_image.mp member
        exact ⟨⟨cluster, (Finset.mem_filter.mp positive).2⟩, same⟩
      · rintro ⟨⟨cluster, positive⟩, same⟩
        exact Finset.mem_image.mpr
          ⟨cluster, Finset.mem_filter.mpr ⟨Finset.mem_univ _, positive⟩, same⟩

namespace ODeletion

variable {source target : MoleculeData}

private theorem c2611_component_reflect (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds) (first second : source.ExactLayerLine layer)
    (connected : target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer first) (deletion.exactLayerLineEquiv layer second)) :
    source.ExactSameLayerComponent layer first second := by
  let lines := deletion.exactLayerLineEquiv layer
  have reflects {a b : target.ExactLayerLine (AtomLayer.cast deletion.bounds_eq layer)}
      (path : target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer) a b) :
      source.ExactSameLayerComponent layer (lines.symm a) (lines.symm b) := by
    change Relation.EqvGen (target.ExactLayerAdjacent _) a b at path
    induction path with
    | rel a b adjacent =>
        obtain ⟨targetAtom, inLayer, firstOn, secondOn⟩ := adjacent
        obtain ⟨atom, rfl⟩ := deletion.atomEquiv.surjective targetAtom
        have firstMapped : target.incidence.AtomOnLine (deletion.atomEquiv atom)
            (lines (lines.symm a)).val := by
          simpa only [Equiv.apply_symm_apply] using firstOn
        have secondMapped : target.incidence.AtomOnLine (deletion.atomEquiv atom)
            (lines (lines.symm b)).val := by
          simpa only [Equiv.apply_symm_apply] using secondOn
        have firstRead := (deletion.atomOnExactLayerLine_atomEquiv_iff
          layer atom (lines.symm a)).mp ⟨inLayer, firstMapped⟩
        have secondRead := (deletion.atomOnExactLayerLine_atomEquiv_iff
          layer atom (lines.symm b)).mp ⟨inLayer, secondMapped⟩
        exact Relation.EqvGen.rel _ _ ⟨atom.val, firstRead.1, firstRead.2, secondRead.2⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ firstIH secondIH =>
        exact Relation.EqvGen.trans _ _ _ firstIH secondIH
  have result := reflects connected
  simpa only [lines, Equiv.symm_apply_apply] using result

private theorem c2611_owner_reflect (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds) (first second : source.ExactLayerCluster layer) :
    target.exactLayerClusterToComponent (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerClusterEquiv layer first) =
      target.exactLayerClusterToComponent (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerClusterEquiv layer second) →
      source.exactLayerClusterToComponent layer first =
        source.exactLayerClusterToComponent layer second := by
  refine Quotient.inductionOn₂ first second ?_
  intro p q same
  change target.exactLayerClusterToComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerClusterEquiv layer (source.exactLayerClusterOfLine layer p)) =
    target.exactLayerClusterToComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerClusterEquiv layer (source.exactLayerClusterOfLine layer q)) at same
  change source.exactLayerComponentOfLine layer p = source.exactLayerComponentOfLine layer q
  have targetSame : target.exactLayerComponentOfLine (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerLineEquiv layer p) =
      target.exactLayerComponentOfLine (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerLineEquiv layer q) := by
    simpa only [deletion.exactLayerClusterEquiv_clusterOfLine,
      target.exactLayerClusterToComponent_clusterOfLine] using same
  exact (source.exactLayerComponentOfLine_eq_iff layer p q).mpr
    (c2611_component_reflect deletion layer p q
      ((target.exactLayerComponentOfLine_eq_iff _ _ _).mp targetSame))

private def c2611_positiveEquiv (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer) :
    c2611_markers source deletion.sourceWellFormed layer ≃
      c2611_markers target deletion.targetWellFormed (AtomLayer.cast deletion.bounds_eq layer) :=
  Equiv.subtypeEquiv (deletion.exactLayerClusterEquiv layer) fun cluster => by
    rw [deletion.exactLayerClusterRecollisionNumber_map layer siteInLayer cluster]

/-- A genuine layer-refining step strictly increases the literal number
of complete components occupied by positive exact clusters. The two
positive original line owners are connected before and separated after
this SAME actual deletion; no graph/count/rank transport law is assumed. -/
theorem exactLayerPositiveComponentNumber_lt_of_separating
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (p q : source.ExactLayerLine layer)
    (pPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer p))
    (qPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer q))
    (connected : source.ExactSameLayerComponent layer p q)
    (separated : ¬ target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer p) (deletion.exactLayerLineEquiv layer q)) :
    source.exactLayerPositiveComponentNumber deletion.sourceWellFormed layer <
      target.exactLayerPositiveComponentNumber deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) := by
  let K := c2611_markers source deletion.sourceWellFormed layer
  let beforeOwner := c2611_owner source deletion.sourceWellFormed layer
  let afterOwner : K → target.ExactLayerComponent (AtomLayer.cast deletion.bounds_eq layer) :=
    fun cluster => target.exactLayerClusterToComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerClusterEquiv layer cluster.val)
  let before := Setoid.ker beforeOwner
  let after := Setoid.ker afterOwner
  have refines : after ≤ before := by
    intro a b same
    exact c2611_owner_reflect deletion layer a.val b.val same
  let collapse : Quotient after → Quotient before :=
    Quotient.map id (fun _ _ same => refines same)
  have onto : Function.Surjective collapse := by
    intro component
    refine Quotient.inductionOn component ?_
    intro cluster
    exact ⟨Quotient.mk after cluster, rfl⟩
  have notInjective : ¬ Function.Injective collapse := by
    intro injective
    let first : K := ⟨source.exactLayerClusterOfLine layer p, pPositive⟩
    let second : K := ⟨source.exactLayerClusterOfLine layer q, qPositive⟩
    have oldSame : beforeOwner first = beforeOwner second :=
      (source.exactLayerComponentOfLine_eq_iff layer p q).mpr connected
    have newSame : Quotient.mk after first = Quotient.mk after second :=
      injective (show collapse (Quotient.mk after first) = collapse (Quotient.mk after second)
        from Quotient.sound oldSame)
    have owners : afterOwner first = afterOwner second := Quotient.exact newSame
    apply separated
    apply (target.exactLayerComponentOfLine_eq_iff _ _ _).mp
    simpa only [afterOwner, first, second, deletion.exactLayerClusterEquiv_clusterOfLine,
      target.exactLayerClusterToComponent_clusterOfLine] using owners
  have strict := Fintype.card_lt_of_surjective_not_injective collapse onto notInjective
  let targetOwner := c2611_owner target deletion.targetWellFormed
    (AtomLayer.cast deletion.bounds_eq layer)
  let actual : Quotient after ≃ Quotient (Setoid.ker targetOwner) :=
    Quotient.congr (c2611_positiveEquiv deletion layer siteInLayer) fun _ _ => Iff.rfl
  calc
    _ = Fintype.card (Quotient before) := c2611_count_eq_quotient source _ layer
    _ < Fintype.card (Quotient after) := strict
    _ = Fintype.card (Quotient (Setoid.ker targetOwner)) := Fintype.card_congr actual
    _ = _ := (c2611_count_eq_quotient target _ _).symm

end ODeletion

end

end Boltzmann.Molecule
