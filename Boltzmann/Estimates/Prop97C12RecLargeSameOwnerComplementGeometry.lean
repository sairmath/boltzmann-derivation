module

public import Boltzmann.Estimates.Prop97ActualRecLargeThinMarkedSource
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# Geometry of the same selected owner's literal complement

Only original layers strictly above the distinguished layer are refined.
The marked set removes whole bond components of that unchanged bottom
layer. Its remaining components retain original crossing roots through
the same actual deletion prefix, and its upper complement satisfies
Remark 10.5. These are geometry statements for the literal sets used by
the component expense; no numerical component bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem thin_interval_self (data : MoleculeData) (R : data.layers.Refinement)
    (bot : ThinLayer data.layers.bounds) :
    R.atomsThinIcc bot bot = R.atomsAtThin bot := by
  ext atom
  rw [R.mem_atomsThinIcc, R.mem_atomsAtThin]
  constructor
  · rintro ⟨survives, lower, upper⟩
    exact ⟨survives, ThinLayer.le_antisymm upper lower⟩
  · rintro ⟨survives, same⟩
    rw [same]
    exact ⟨survives, ThinLayer.le_refl _, ThinLayer.le_refl _⟩

private theorem complement_closed (M : RawIncidence) (A Y : Finset M.Atom)
    (closed : p1211ClosedIn M Y A) : p1211ClosedIn M (A \ Y) A := by
  intro first firstIn second secondIn adjacent
  obtain ⟨firstA, firstNotY⟩ := Finset.mem_sdiff.mp firstIn
  refine Finset.mem_sdiff.mpr ⟨secondIn, ?_⟩
  intro secondY
  exact firstNotY (closed second secondY first firstA (M.bondAdjacent_symm adjacent))

private theorem complement_physical_partition (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (A Y D : Finset data.incidence.Atom)
    (band : A = data.layers.atomsAt layer) (below : D = data.layers.atomsIio layer.val)
    (marked : Y ⊆ A) :
    (Finset.univ \ Y) \ D = data.layers.atomsIoi layer.val ∪ (A \ Y) := by
  ext atom
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    data.layers.mem_atomsIoi]
  constructor
  · rintro ⟨notY, notD⟩
    have notBelow : ¬ (data.layers.atomLayer atom).val < layer.val := by
      intro low
      exact notD (below.symm ▸ (data.layers.mem_atomsIio _ _).mpr low)
    by_cases above : layer.val < (data.layers.atomLayer atom).val
    · exact Or.inl above
    · have same : data.layers.atomLayer atom = layer := Subtype.ext (by omega)
      exact Or.inr ⟨band.symm ▸ (data.layers.mem_atomsAt _ _).mpr same, notY⟩
  · rintro (above | ⟨inA, notY⟩)
    · refine ⟨?_, ?_⟩
      · intro inY
        have same := (data.layers.mem_atomsAt _ _).mp (band ▸ marked inY)
        have value := congrArg Subtype.val same
        omega
      · intro inD
        have low := (data.layers.mem_atomsIio _ _).mp (below ▸ inD)
        omega
    · refine ⟨notY, ?_⟩
      intro inD
      have same := (data.layers.mem_atomsAt _ _).mp (band ▸ inA)
      have low := (data.layers.mem_atomsIio _ _).mp (below ▸ inD)
      have value := congrArg Subtype.val same
      omega

private theorem band_line_convex (N : LabeledMolecule) (R : N.data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (bot : ThinLayer N.data.layers.bounds) :
    N.data.incidence.r105LineConvex (R.atomsThinIcc bot bot) := by
  apply q1213_actual_thin_region_line_convex N.data N.wellFormed R empty ordered
    (R.atomsThinIcc bot bot) (fun z => bot.Le z ∧ z.Le bot)
  · intro atom
    exact R.mem_atomsThinIcc bot bot atom
  · intro first middle last firstIn lastIn lower upper
    exact ⟨ThinLayer.le_trans firstIn.1 lower, ThinLayer.le_trans upper lastIn.2⟩

private theorem complement_line_convex (N : LabeledMolecule)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (bot : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (inside : Y ⊆ R.atomsThinIcc bot bot)
    (closed : p1211ClosedIn N.data.incidence Y (R.atomsThinIcc bot bot)) :
    N.data.incidence.r105LineConvex ((Finset.univ \ Y) \ R.atomsThinIio bot) := by
  let M := N.data.incidence
  let A := R.atomsThinIcc bot bot
  have survives (atom : M.Atom) : atom ∉ R.deleted := by
    rw [empty]
    exact Finset.notMem_empty atom
  have sameA : M.c1215Remark105 A :=
    M.r105Remark105i N.wellFormed.linePathWellFormed (band_line_convex N R empty ordered bot)
  intro line first middle last firstIn _lastIn between
  have firstNotY : first ∉ Y :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp firstIn).1).2
  have firstNotD : first ∉ R.atomsThinIio bot := (Finset.mem_sdiff.mp firstIn).2
  have firstLower : bot.Le (R.thinLayer first) := by
    apply (ThinLayer.not_lt_iff_le _ _).mp
    intro below
    exact firstNotD ((R.mem_atomsThinIio bot first).mpr ⟨survives first, below⟩)
  obtain ⟨lower, _⟩ := q1213_actual_thin_order_between N.data N.wellFormed R ordered between
  have middleLower : bot.Le (R.thinLayer middle) := ThinLayer.le_trans firstLower lower
  have middleNotD : middle ∉ R.atomsThinIio bot := by
    intro member
    exact ((ThinLayer.not_lt_iff_le _ _).mpr middleLower)
      ((R.mem_atomsThinIio bot middle).mp member).2
  have middleNotY : middle ∉ Y := by
    intro middleY
    have middleA : middle ∈ A := inside middleY
    have middleUpper : (R.thinLayer middle).Le bot :=
      ((R.mem_atomsThinIcc bot bot middle).mp middleA).2.2
    have firstA : first ∈ A := (R.mem_atomsThinIcc bot bot first).mpr
      ⟨survives first, firstLower, ThinLayer.le_trans lower middleUpper⟩
    obtain ⟨firstEdge, middleEdge, _lastEdge, firstLine, firstBottom, middleBottom,
      _lastBottom, firstPrecedes, _lastPrecedes⟩ := between
    have middleLine : M.lineOfEdge middleEdge = line :=
      (M.lineOfEdge_eq_of_edgePrecedes firstPrecedes).symm.trans firstLine
    have connected : M.SameBondComponentWithin A ⟨first, firstA⟩ ⟨middle, middleA⟩ :=
      sameA line ⟨first, firstA⟩ ⟨middle, middleA⟩
        (M.atomOnLine_of_r105BottomEdge firstBottom firstLine)
        (M.atomOnLine_of_r105BottomEdge middleBottom middleLine)
    obtain ⟨firstY, _⟩ := (M.p1211_same_of_closed closed connected).2 middleY
    exact firstNotY firstY
  exact Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, middleNotY⟩, middleNotD⟩

private theorem q97_original_bottom_remaining_component_roots
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds)
    (clauseB : M.data.Definition320ClauseBAt M.wellFormed one) (L : ℕ)
    (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L
      parameters.recollisionCap K indices)
    (A B : Finset N.data.incidence.Atom)
    (Aphysical : A = N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq one))
    (Bsubset : B ⊆ A)
    (convexA : N.data.incidence.r105LineConvex A)
    (Bclosed : N.data.incidence.p1211ClosedIn B A) :
    ∀ component : N.data.incidence.BondComponent B,
      ∃ root : M.data.ExactLayerLine one,
        root.val ∈ M.data.layers.linesCrossingAt one ∧
        trace.lineEquiv root.val ∈
          N.data.layers.linesCrossingAt (AtomLayer.cast trace.bounds_eq one) ∧
        ∃ atom : N.data.incidence.AtomIn B,
          N.data.incidence.atomBondComponent B atom = component ∧
          N.data.incidence.AtomOnLine atom.val (trace.lineEquiv root.val) := by
  classical
  let oldA := M.data.layers.atomsAt one
  let selected := ((Finset.univ : Finset (AtomLayer M.data.layers.bounds)).filter
    (fun layer => one.val < layer.val)).toList
  have absent : one ∉ selected := by
    simp [selected]
  have survives (atom : M.data.incidence.Atom) (inside : atom ∈ oldA) :
      ∃ current : N.data.incidence.Atom,
        trace.retainedAtomEmbedding current = atom :=
    trace.retainedLayerAtom_survives_of_completed_not_mem selected
      actual.completed one absent atom
      ((M.data.layers.mem_atomsAt one atom).mp inside)
  have noDeleted : oldA \ q1217ActualPrefixDeletedAtoms trace = oldA := by
    ext atom
    constructor
    · intro inside
      exact (Finset.mem_sdiff.mp inside).1
    · intro inside
      refine Finset.mem_sdiff.mpr ⟨inside, ?_⟩
      intro missing
      obtain ⟨current, read⟩ := survives atom inside
      change atom ∈ Finset.univ \ Finset.univ.map trace.retainedAtomEmbedding at missing
      exact (Finset.mem_sdiff.mp missing).2
        (Finset.mem_map.mpr ⟨current, Finset.mem_univ _, read⟩)
  have layerRead (atom : N.data.incidence.Atom) :
      N.data.layers.atomLayer atom = AtomLayer.cast trace.bounds_eq
        (M.data.layers.atomLayer (trace.retainedAtomEmbedding atom)) := by
    obtain ⟨_, reader⟩ := trace.atomLayer_retainedAtomEmbedding
    exact reader atom
  let retainedRegion := Finset.univ.filter
    (fun atom : N.data.incidence.Atom => trace.retainedAtomEmbedding atom ∈ oldA)
  have regionEq : retainedRegion = A := by
    ext atom
    rw [Aphysical]
    change (atom ∈ Finset.univ.filter
      (fun atom : N.data.incidence.Atom =>
        trace.retainedAtomEmbedding atom ∈ M.data.layers.atomsAt one)) ↔
      atom ∈ N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq one)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      M.data.layers.mem_atomsAt, N.data.layers.mem_atomsAt]
    rw [layerRead atom]
    constructor
    · intro same
      exact congrArg (AtomLayer.cast trace.bounds_eq) same
    · intro same
      apply Subtype.ext
      simpa only [AtomLayer.val_cast] using congrArg Subtype.val same
  have retainedConvex : N.data.incidence.r105LineConvex retainedRegion := by
    simpa only [regionEq] using convexA
  have remark105 : N.data.incidence.c1215Remark105 A :=
    N.data.incidence.r105Remark105i N.wellFormed.linePathWellFormed convexA
  intro component
  let representative : N.data.incidence.AtomIn B := Quotient.out component
  let representativeA : N.data.incidence.AtomIn A :=
    ⟨representative.val, Bsubset representative.property⟩
  have oldInside : trace.retainedAtomEmbedding representative.val ∈ oldA :=
    (Finset.mem_filter.mp
      (show representative.val ∈ retainedRegion from
        regionEq.symm ▸ representativeA.property)).2
  have oldLayer : M.data.layers.atomLayer
      (trace.retainedAtomEmbedding representative.val) = one :=
    (M.data.layers.mem_atomsAt one _).mp oldInside
  let oldLine := M.data.incidence.lineOfAtom M.wellFormed.atomsHaveTwoBottomPorts
    (trace.retainedAtomEmbedding representative.val)
  have oldOn : M.data.incidence.AtomOnLine
      (trace.retainedAtomEmbedding representative.val) oldLine :=
    (M.data.incidence.mem_linesAtAtom _ oldLine).mp
      (M.data.incidence.lineOfAtom_mem_linesAtAtom
        M.wellFormed.atomsHaveTwoBottomPorts _)
  let anchor : M.data.ExactLayerLine one :=
    M.data.exactLayerLineOfAtomOnLine M.wellFormed one
      (trace.retainedAtomEmbedding representative.val) oldLayer oldLine oldOn
  have representativeOn : N.data.incidence.AtomOnLine representative.val
      (trace.lineEquiv anchor.val) :=
    (trace.atomOnLine_retainedAtomEmbedding_iff representative.val anchor.val).mpr oldOn
  have rooted : ∃ root : M.data.ExactLayerLine one,
      root.val ∈ M.data.layers.linesCrossingAt one ∧
      (anchor.val = root.val ∨ N.data.incidence.LinesConnectedVia A
        (trace.lineEquiv anchor.val) (trace.lineEquiv root.val)) := by
    rcases clauseB.1 anchor.val anchor.property with
      ⟨root, crossing, connection⟩ | crossing
    · let rootLine : M.data.ExactLayerLine one :=
        ⟨root, M.data.layers.linesCrossingAt_subset_linesOccurringAt one crossing⟩
      have oldGraph := q129_line_graph_same_of_lines_connected
        M.data M.wellFormed oldA connection
      have deletedGraph :
          ((M.data.incidence.lineCollisionGraph
            trace.source_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
              (oldA \ q1217ActualPrefixDeletedAtoms trace)).SameComponent
            anchor.val root := by
        exact noDeleted.symm ▸ oldGraph
      have transported : anchor.val = root ∨
          N.data.incidence.LinesConnectedVia retainedRegion
            (trace.lineEquiv anchor.val) (trace.lineEquiv root) :=
        (q129_actual_prefix_line_connection_iff trace oldA retainedConvex
          anchor.val root).mp deletedGraph
      refine ⟨rootLine, crossing, ?_⟩
      simpa only [regionEq] using transported
    · exact ⟨anchor, crossing, Or.inl rfl⟩
  obtain ⟨root, crossing, either⟩ := rooted
  have currentCrossing : trace.lineEquiv root.val ∈
      N.data.layers.linesCrossingAt (AtomLayer.cast trace.bounds_eq one) := by
    rw [← q1213_actual_prefix_crossing_lines trace one]
    exact Finset.mem_map.mpr ⟨root.val, crossing, rfl⟩
  refine ⟨root, crossing, currentCrossing, ?_⟩
  rcases either with same | connection
  · refine ⟨representative, ?_, ?_⟩
    · exact Quotient.out_eq component
    · simpa only [same] using representativeOn
  · obtain ⟨first, second, firstInside, secondInside,
      firstOn, secondOn, connected⟩ := connection
    have firstJoined : N.data.incidence.SameBondComponentWithin A
        representativeA ⟨first, firstInside⟩ :=
      remark105 (trace.lineEquiv anchor.val) representativeA
        ⟨first, firstInside⟩ representativeOn firstOn
    have ambientJoined : N.data.incidence.SameBondComponentWithin A
        representativeA ⟨second, secondInside⟩ :=
      Relation.EqvGen.trans _ _ _ firstJoined connected
    obtain ⟨secondInB, joinedB⟩ :=
      (N.data.incidence.p1211_same_of_closed Bclosed ambientJoined).1
        representative.property
    refine ⟨⟨second, secondInB⟩, ?_, secondOn⟩
    calc
      N.data.incidence.atomBondComponent B ⟨second, secondInB⟩ =
          N.data.incidence.atomBondComponent B representative :=
        (N.data.incidence.bondComponentMk_eq_iff B _ _).mpr
          (Relation.EqvGen.symm _ _ joinedB)
      _ = component := Quotient.out_eq component

/-- The same geometry from the only source fact it reads: Clause B at `one`. -/
theorem c12_recLarge_same_owner_complement_geometry_of_clauseB
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (clauseB : source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed one)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      L parameters.recollisionCap K indices) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let t := AtomLayer.cast trace.bounds_eq one
    let bot : ThinLayer N.data.layers.bounds := ⟨t, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot bot
    let Y := M.p1211MarkedUnion A X
    let D := R.atomsThinIio bot
    let U := (Finset.univ \ Y) \ D
    let B := A \ Y
    A = N.data.layers.atomsAt t ∧
      R.atomsAtThin bot = A ∧
      D = N.data.layers.atomsIio t.val ∧
      U = N.data.layers.atomsIoi t.val ∪ B ∧
      Y ⊆ A ∧
      p1211ClosedIn M Y A ∧
      p1211ClosedIn M B A ∧
      (∀ component : M.BondComponent B,
        ∃ root : source.molecule.data.ExactLayerLine one,
          root.val ∈ source.molecule.data.layers.linesCrossingAt one ∧
          trace.lineEquiv root.val ∈ N.data.layers.linesCrossingAt t ∧
          ∃ atom : M.AtomIn B,
            M.atomBondComponent B atom = component ∧
            M.AtomOnLine atom.val (trace.lineEquiv root.val)) ∧
      M.r105LineConvex U ∧ M.b1213Remark105 U := by
  intro M R t bot X A Y D U B
  have thinBand : R.atomsAtThin bot = A := (thin_interval_self N.data R bot).symm
  have band : A = N.data.layers.atomsAt t :=
    (thin_interval_self N.data R bot).trans (actual.unrefined one (Nat.le_refl _)).2.1
  have allSurvive : R.survivors = Finset.univ := by
    ext atom
    simp only [R.mem_survivors, Finset.mem_univ, iff_true]
    rw [actual.empty]
    exact Finset.notMem_empty atom
  have down : D = N.data.layers.atomsIio t.val := by
    change R.atomsThinIio bot = _
    rw [R.atomsThinIio_of_index_eq_zero (show bot.index = 0 from rfl), allSurvive]
    exact Finset.univ_inter _
  have marked : Y ⊆ A := M.p1211_markedUnion_subset A X
  have markedClosed : p1211ClosedIn M Y A := M.p1211_markedUnion_closed A X
  have remainingClosed : p1211ClosedIn M B A := complement_closed M A Y markedClosed
  have partition : U = N.data.layers.atomsIoi t.val ∪ B :=
    complement_physical_partition N.data t A Y D band down marked
  have convexA : M.r105LineConvex A := band_line_convex N R actual.empty actual.ordered bot
  have roots := q97_original_bottom_remaining_component_roots source.molecule N trace
    one clauseB L K indices actual A B band Finset.sdiff_subset convexA remainingClosed
  have convexU : M.r105LineConvex U :=
    complement_line_convex N R actual.empty actual.ordered bot Y marked markedClosed
  exact ⟨band, thinBand, down, partition, marked, markedClosed, remainingClosed,
    roots, convexU, M.r105Remark105i_b1213 N.wellFormed.linePathWellFormed convexU⟩


/-- The original selected band and its literal complement produce their own
component roots and line geometry on the same actual prefix. -/
theorem c12_recLarge_same_owner_complement_geometry
    {parameters : MoleculeData.Definition320Parameters}
    {family : Family}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (member : QualifiedMember parameters family source)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      L parameters.recollisionCap K indices) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let t := AtomLayer.cast trace.bounds_eq one
    let bot : ThinLayer N.data.layers.bounds := ⟨t, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot bot
    let Y := M.p1211MarkedUnion A X
    let D := R.atomsThinIio bot
    let U := (Finset.univ \ Y) \ D
    let B := A \ Y
    A = N.data.layers.atomsAt t ∧
      R.atomsAtThin bot = A ∧
      D = N.data.layers.atomsIio t.val ∧
      U = N.data.layers.atomsIoi t.val ∪ B ∧
      Y ⊆ A ∧
      p1211ClosedIn M Y A ∧
      p1211ClosedIn M B A ∧
      (∀ component : M.BondComponent B,
        ∃ root : source.molecule.data.ExactLayerLine one,
          root.val ∈ source.molecule.data.layers.linesCrossingAt one ∧
          trace.lineEquiv root.val ∈ N.data.layers.linesCrossingAt t ∧
          ∃ atom : M.AtomIn B,
            M.atomBondComponent B atom = component ∧
            M.AtomOnLine atom.val (trace.lineEquiv root.val)) ∧
      M.r105LineConvex U ∧ M.b1213Remark105 U := by
  have clauseB : source.molecule.data.Definition320ClauseBAt
      source.molecule.wellFormed one := by
    have bounded := member.1
    cases family with
    | regular => exact bounded.2.2.2.2.1 one
    | error => exact bounded.1.2.2.2.2.2.1 one
  exact c12_recLarge_same_owner_complement_geometry_of_clauseB source N trace one clauseB
    L K indices actual

end

end Boltzmann.HardSphere.Proposition97Qualified
