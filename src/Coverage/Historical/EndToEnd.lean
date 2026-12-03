import Coverage.Historical.UnifiedEntry
import Coverage.Historical.EarlyTrees
import Coverage.Historical.AdaptiveTrees
import Coverage.Historical.HybridTrees
import Coverage.Historical.LateReuse
import Coverage.Historical.Snapshots.depth3View
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View
import Coverage.Historical.Snapshots.fifth0View
import Coverage.Historical.Snapshots.firstAdaptiveView
import Coverage.Historical.Snapshots.tailAdaptiveView
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView

namespace WormCoverage.Historical.Upstream

open WormCoverage.Historical.Later
open FifthStrict MoserWorm

def slotTree (bank : Array String) (i : SourceId) : Tree :=
  stageTree bank i.1 i.2.1 i.2.2.1

/-- Numerical area semantics are separate from exact ID and coordinate binding. -/
structure IndexedEvidence (bank : Array String) (a b : Snapshot)
    (x : Nat → ℝ) (excluded : Prop) : Prop where
  routes : ∀ id root, a.lookup id = some root →
    (inBox nativeReal x 0 root → excluded) ∨
    ((∀ i c, At (slotTree bank id) root 0 i c .highCut →
       inBox nativeReal x 0 c → excluded) ∧
     (∀ i c tag, At (slotTree bank id) root 0 i c tag → tag ≠ .highCut →
       ∃ newId, b.lookup newId = some c))

theorem indexed_transfer (bank : Array String) (a b : Snapshot) (x : Nat → ℝ)
    (exc : Prop) (evidence : IndexedEvidence bank a b x exc)
    (mem : a.has x) : exc ∨ b.has x := by
  obtain ⟨id,root,key,inside⟩ := mem
  rcases evidence.routes id root key with no | ⟨cuts, links⟩
  · exact .inl (no inside)
  · rcases replay_conservative_tree bank id.1 id.2.1 id.2.2.1 root x inside exc cuts
      with bad | h
    · exact .inl bad
    · obtain ⟨ord,c,tag,located,keep,found⟩ := h
      obtain ⟨j,bound⟩ := links ord c tag located keep
      exact .inr ⟨j,c,bound,found⟩

structure DepthEvidence (x : Nat → ℝ) (excluded : Prop) : Prop where
  geometry : ∀ p leaf sourceKind b, OnArchive p → p.at leaf b sourceKind →
    ExactAllowed sourceKind → ∀ i c,
      At (stageTree depth3Bank p.id leaf 0) b 0 i c .highCut →
      inBox nativeReal x 0 c → excluded
  outputBinding : ∀ p leaf sourceKind b, OnArchive p → p.at leaf b sourceKind →
    ExactAllowed sourceKind → ∀ i c tag,
      At (stageTree depth3Bank p.id leaf 0) b 0 i c tag → tag ≠ .highCut →
      ∃ id, depth3View.lookup id = some c

theorem depth_transfer (x : Nat → ℝ) (exc : Prop) (e : DepthEvidence x exc)
    (h : HistoricalExactCandidate x) : exc ∨ depth3View.has x := by
  rcases from_actual_depth3 x h exc e.geometry with bad | rest
  · exact .inl bad
  · obtain ⟨p,i,b,k,own,src,allowed,kept⟩ := rest
    obtain ⟨j,c,t,r,keep,inside⟩ := kept
    obtain ⟨id,matchBox⟩ := e.outputBinding p i k b own src allowed j c t r keep
    exact .inr ⟨id,c,matchBox,inside⟩

/-- A hybrid case is either intentionally retained exactly, or handled using
a decoded common-scale tree. Contractions keep the point by semantic
implication for the same placement. -/
structure HybridEvidence (x : Nat → ℝ) (exc : Prop) : Prop where
  route : ∀ id root, depth3View.lookup id = some root →
    (∃ nextId, hybridView.lookup nextId = some root) ∨
    ∃ archive r t, hybridArchive = some archive ∧ r ∈ archive ∧ r.raw = root ∧
      r.shardLeafSeed = (id.1,id.2.1,id.2.2.1) ∧
      tightDecode r.wire = some t ∧ rootChecks r = true ∧
      (inBox nativeReal x 0 root → inBox hybridReal x 0 r.grid) ∧
      t.facts hybridReal x exc r.grid ∧
      (TightRemainder hybridReal x r.grid t → ∃ nextId, hybridView.lookup nextId = some root)

theorem hybrid_transfer (x : Nat → ℝ) (exc : Prop) (e : HybridEvidence x exc)
    (h : depth3View.has x) : exc ∨ hybridView.has x := by
  obtain ⟨id,b,k,inside⟩ := h
  rcases e.route id b k with ⟨j,kept⟩ | ⟨archive,r,t,bound,listed,_,_,code,ok,rescale,meaning,out⟩
  · exact .inr ⟨j,b,kept,inside⟩
  · rcases archived_hybrid_tree archive r bound listed t code ok x exc meaning
        (rescale inside) with bad | kept
    · exact .inl bad
    · obtain ⟨j,s⟩ := out kept
      exact .inr ⟨j,b,s,inside⟩

/-- A stationary contractor's survivor may be a smaller closed box with
the same pose. Its pruning gets only the implication explicitly stated here. -/
structure LocalReduction (a b : Snapshot) (x : Nat → ℝ) (excluded : Prop) : Prop where
  rows : ∀ i src, a.lookup i = some src →
    (inBox nativeReal x 0 src → excluded) ∨
    ∃ j dst, b.lookup j = some dst ∧
      (inBox nativeReal x 0 src → inBox nativeReal x 0 dst)

theorem local_transfer (a b : Snapshot) (x : Nat → ℝ) (exc : Prop)
    (rule : LocalReduction a b x exc) (h : a.has x) : exc ∨ b.has x := by
  obtain ⟨i,s,id,inside⟩ := h
  rcases rule.rows i s id with bad | ⟨j,d,q,kept⟩
  · exact .inl (bad inside)
  · exact .inr ⟨j,d,q,kept inside⟩

def lateResult : Ledger := applyTimeline archivedFiveAreaTimeline stationaryView.lookup

def StepSemantics (point : Nat → ℝ) (excepted : Prop) : List Edits → Ledger → Prop
  | [], _ => True
  | head :: rest, before =>
      Links point excepted before (applyEdits head before) ∧
      StepSemantics point excepted rest (applyEdits head before)

theorem step_semantics_compose (point : Nat → ℝ) (exc : Prop)
    (edits : List Edits) (before : Ledger)
    (passed : StepSemantics point exc edits before) :
    Links point exc before (applyTimeline edits before) := by
  induction edits generalizing before with
  | nil => exact fun inside => .inr inside
  | cons rest more ih =>
    exact compose_links point exc before (applyEdits rest before)
      (applyTimeline more (applyEdits rest before)) passed.1 (ih _ passed.2)

structure EarlyAndLateEvidence (p : Placement) (w : ℂ ≃ᵢ ℂ) : Prop where
  depth3 : DepthEvidence (nativeCoord p) (U4 < normArea5 p w)
  hybrid : HybridEvidence (nativeCoord p) (U4 < normArea5 p w)
  native3 : IndexedEvidence native3Bank hybridView native3View (nativeCoord p) (U4 < normArea5 p w)
  fifth0 : IndexedEvidence fifth0Bank native3View fifth0View (nativeCoord p) (U4 < normArea5 p w)
  adaptiveFirst : IndexedEvidence firstAdaptiveBank fifth0View firstAdaptiveView (nativeCoord p) (U4 < normArea5 p w)
  adaptiveTail : IndexedEvidence tailAdaptiveBank firstAdaptiveView tailAdaptiveView (nativeCoord p) (U4 < normArea5 p w)
  mixed : LocalReduction tailAdaptiveView mixedView (nativeCoord p) (U4 < normArea5 p w)
  stationary : LocalReduction mixedView stationaryView (nativeCoord p) (U4 < normArea5 p w)
  lateProofs : StepSemantics (nativeCoord p) (U4 < normArea5 p w) archivedFiveAreaTimeline stationaryView.lookup
  lateBinding : member (nativeCoord p) lateResult →
    WormCoverage.GlobalData.FrozenFiveAreaContains (nativeCoord p)

theorem exact_candidate_to_frozen_chain
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (e : EarlyAndLateEvidence p w)
    (small : normArea5 p w ≤ U4) (h : HistoricalExactCandidate (nativeCoord p)) :
    WormCoverage.GlobalData.FrozenFiveAreaContains (nativeCoord p) := by
  let point := nativeCoord p
  have no : ¬ U4 < normArea5 p w := not_lt_of_ge small
  have z0 := (depth_transfer point _ e.depth3 h).resolve_left no
  have z1 := (hybrid_transfer point _ e.hybrid z0).resolve_left no
  have z2 := (indexed_transfer native3Bank hybridView native3View point _ e.native3 z1).resolve_left no
  have z3 := (indexed_transfer fifth0Bank native3View fifth0View point _ e.fifth0 z2).resolve_left no
  have z4 := (indexed_transfer firstAdaptiveBank fifth0View firstAdaptiveView point _ e.adaptiveFirst z3).resolve_left no
  have z5 := (indexed_transfer tailAdaptiveBank firstAdaptiveView tailAdaptiveView point _ e.adaptiveTail z4).resolve_left no
  have z6 := (local_transfer tailAdaptiveView mixedView point _ e.mixed z5).resolve_left no
  have z7 := (local_transfer mixedView stationaryView point _ e.stationary z6).resolve_left no
  exact e.lateBinding ((step_semantics_compose point _ archivedFiveAreaTimeline stationaryView.lookup e.lateProofs z7).resolve_left no)

theorem historical_area_reduction_from_partition
    (first : FirstAreaSemantics) (all : ∀ p w, EarlyAndLateEvidence p w) :
    ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Partition.inPart (nativeCoord p) →
      normArea5 p w ≤ U4 → WormCoverage.GlobalData.FrozenFiveAreaContains (nativeCoord p) :=
  historical_area_from_first_and_tail first
    (fun p w q m => exact_candidate_to_frozen_chain p w (all p w) m q)

#print axioms exact_candidate_to_frozen_chain
#print axioms historical_area_reduction_from_partition
end WormCoverage.Historical.Upstream
