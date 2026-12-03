import Dec03.CheckpointGeometry
import Dec03.LinkedGap
import Dec03.CrossPairs
import Dec03.UDiagonals
import Dec03.CrownExtension
open MoserWorm MoserWorm.GlobalStrict.Four WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint

def window (v : Interval) (l h : Int) : Bool :=
  decide (l*72057594037927936 ≤ 1000*v.1 ∧ 1000*v.2 ≤ h*72057594037927936)

theorem window_mem (v : Interval) (l h : Int) (x : ℝ) (check : window v l h = true)
    (lo : nativeReal v.1 ≤ x) (hi : x ≤ nativeReal v.2) : (l:ℝ)/1000 ≤ x ∧ x ≤ (h:ℝ)/1000 := by
  obtain ⟨hl,hh⟩ := of_decide_eq_true check
  have al : (l:ℝ)*72057594037927936 ≤ 1000*(v.1:ℝ) := by exact_mod_cast hl
  have ah : 1000*(v.2:ℝ) ≤ (h:ℝ)*72057594037927936 := by exact_mod_cast hh
  norm_num [nativeReal,nativeScale] at lo hi
  constructor <;> linarith

def extraAngles : Box → Bool
  | _ :: u :: c :: _ => window u 562 1139 || window u 2264 2841 || window u 3704 4281 ||
      window u 5406 5983 || window c 580 2719
  | _ => false

theorem extraAngles_bound (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : extraAngles b = true)
    (inside : NativeInside p b) : (479/2000:ℝ) ≤ normArea5 p w := by
  unfold extraAngles at h
  split at h
  · rename_i t u c rest
    have uBound := fun l hi h => window_mem u l hi (p.angle 1) h inside.2.2.1 inside.2.2.2.1
    have cBound := fun l hi h => window_mem c l hi (p.angle 2) h inside.2.2.2.2.1 inside.2.2.2.2.2.1
    simp only [Bool.or_eq_true] at h
    rcases h with (((ha|hb)|hc)|hd)|he
    · exact UDiagonals.band_lower p w (.inl (uBound _ _ ha))
    · exact UDiagonals.band_lower p w (.inr (.inl (uBound _ _ hb)))
    · exact UDiagonals.band_lower p w (.inr (.inr (.inl (uBound _ _ hc))))
    · exact UDiagonals.band_lower p w (.inr (.inr (.inr (uBound _ _ hd))))
    · have bound := cBound _ _ he
      by_cases x : p.angle 2 ≤ 64/25
      · exact CrownBand.band_lower p w (by norm_num at bound ⊢; linarith [bound.1]) x
      · exact CrownExtension.band_lower p w (by linarith) bound.2
  · contradiction

def fast (b : Box) : Prop := ProjectionBands.accepted b = true ∨ extraAngles b = true ∨
  VerticalPairs.rawCheck b = true ∨ ∃ k, CrossPairs.rawCheck k b = true

theorem fast_lower (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : fast b)
    (inside : NativeInside p b) : nativeReal screenCutoff ≤ normArea5 p w := by
  have high : nativeReal screenCutoff ≤ (479/2000:ℝ) := by norm_num [nativeReal,nativeScale,screenCutoff]
  rcases h with a|e|v|⟨k,q⟩
  · exact high.trans (ProjectionBands.lower b a p w inside)
  · exact high.trans (extraAngles_bound b p w e inside)
  · exact VerticalPairs.raw_lower b p w v inside
  · exact CrossPairs.raw_lower b k p w q inside

theorem fast_strict (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : fast b)
    (inside : NativeInside p b) : U4 < normArea5 p w :=
  (screen_above_exact _ le_rfl).trans_le (fast_lower b p w h inside)

def EarlyRest (p : Placement) (w : ℂ ≃ᵢ ℂ) : Prop :=
  ∀ part i b tag, OnArchive part → part.at i b tag →
    (tag = .highCut ∨ tag = .prior2483 ∨ tag = .prior4052) → ¬fast b →
    NativeInside p b → U4 < normArea5 p w

theorem early_from_rest (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : EarlyRest p w) : EarlyCutsAt p w := by
  have f (part i b t) (a : OnArchive part) (loc : part.at i b t)
      (type : t = .highCut ∨ t = .prior2483 ∨ t = .prior4052) (hit : NativeInside p b) : U4 < normArea5 p w := by
    by_cases good : fast b
    · exact fast_strict b p w good hit
    · exact h part i b t a loc type good hit
  exact ⟨fun part i b a loc _ => f part i b _ a loc (.inl rfl),
    fun part i b a loc => f part i b _ a loc (.inr (.inl rfl)),
    fun part i b a loc => f part i b _ a loc (.inr (.inr rfl))⟩

def LocalRest (rows : List Row) (p : Placement) (w : ℂ ≃ᵢ ℂ) : Prop :=
  (∀ r ∈ FrozenFiveAreaOrdinary, r ∉ Ordinary.localRows → r ∉ rows →
    ∀ (i : Nat) (b : Box), r.cuts[i]? = some b → ¬fast b → NativeInside p b → U4 < normArea5 p w) ∧
  (∀ r ∈ FrozenFiveAreaExceptional, ∀ b ∈ r.tree.proofBoxes, ¬fast b → NativeInside p b → U4 < normArea5 p w)

theorem local_from_rest (rows : List Row) (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : LocalRest rows p w) :
    RestRows rows p w := by
  constructor
  · intro r listed noOld noNew inside
    obtain ⟨i,b,found,hit⟩ := inside
    by_cases good : fast b
    · exact fast_strict b p w good hit
    · exact h.1 r listed noOld noNew i b found good hit
  · intro r listed b found hit
    by_cases good : fast b
    · exact fast_strict b p w good hit
    · exact h.2 r listed b found good hit

theorem tail_at (p : Placement) (w : ℂ ≃ᵢ ℂ) (e : LinkedStages p w)
    (h : HistoricalExactCandidate (nativeCoord p)) (small : normArea5 p w ≤ U4) :
    FrozenFiveAreaContains (nativeCoord p) := by
  let point := nativeCoord p
  have no : ¬ U4 < normArea5 p w := not_lt_of_ge small
  have z0 := (depth_transfer point _ e.depth3 h).resolve_left no
  have z1 := (hybrid_transfer point _ e.hybrid z0).resolve_left no
  have z2 := (indexed_transfer native3Bank hybridView native3View point _ e.native3 z1).resolve_left no
  have z3 := (indexed_transfer fifth0Bank native3View fifth0View point _ e.fifth0 z2).resolve_left no
  have z4 := (indexed_transfer firstAdaptiveBank fifth0View firstAdaptiveView point _ e.adaptiveFirst z3).resolve_left no
  have z5 := (indexed_transfer tailAdaptiveBank firstAdaptiveView tailAdaptiveView point _ e.adaptiveTail z4).resolve_left no
  have z6 := (local_transfer tailAdaptiveView mixedView point _ e.mixed z5).resolve_left no
  have z7 := (linked_transfer mixedView linkedStationary point _ e.stationary z6).resolve_left no
  exact linked_to_frozen point ((step_semantics_compose point _ archivedFiveAreaTimeline linkedStationary e.lateProofs z7).resolve_left no)

theorem fast_separation (bs : List Box) (rows : List Row) (hc : AllClear bs) (hr : AllRows rows)
    (old : ∀ p w, ¬ HasClear bs p → EarlyRest p w)
    (stages : ∀ p w, ¬ HasClear bs p → LinkedStages p w)
    (localGeom : ∀ p w, ¬ HasClear bs p → LocalRest rows p w) :
    U4 - Tight.tight ≤ mu5 - mu4 :=
  separation_for_scope bs rows hc hr
    (fun p w h => early_from_rest p w (old p w h))
    (fun p w h => tail_at p w (stages p w h))
    (fun p w h => local_from_rest rows p w (localGeom p w h))
def OutsideFast (p : Placement) : Prop :=
  ∀ b, fast b → ¬ NativeInside p b

theorem outside_of_small (p : Placement) (w : ℂ ≃ᵢ ℂ) (cap : normArea5 p w ≤ U4) : OutsideFast p :=
  fun b proof inside => (not_lt_of_ge cap) (fast_strict b p w proof inside)

theorem separation_outside_fast (bs : List Box) (rows : List Row) (hc : AllClear bs) (hr : AllRows rows)
    (old : ∀ p w, ¬ HasClear bs p → OutsideFast p → EarlyRest p w)
    (stages : ∀ p w, ¬ HasClear bs p → OutsideFast p → LinkedStages p w)
    (localGeom : ∀ p w, ¬ HasClear bs p → OutsideFast p → LocalRest rows p w) :
    U4 - Tight.tight ≤ mu5 - mu4 := by
  apply separation_for_scope bs rows hc hr
  · intro p w openPose
    by_cases small : normArea5 p w ≤ U4
    · exact early_from_rest p w (old p w openPose (outside_of_small p w small))
    · have strict := lt_of_not_ge small
      exact ⟨fun _ _ _ _ _ _ _ => strict,fun _ _ _ _ _ _ => strict,fun _ _ _ _ _ _ => strict⟩
  · intro p w openPose h small
    exact tail_at p w (stages p w openPose (outside_of_small p w small)) h small
  · intro p w openPose
    by_cases small : normArea5 p w ≤ U4
    · exact local_from_rest rows p w (localGeom p w openPose (outside_of_small p w small))
    · have strict := lt_of_not_ge small
      exact ⟨fun _ _ _ _ _ => strict,fun _ _ _ _ _ => strict⟩

theorem rows_of_fast {rows : List Row} (h : ∀ r ∈ rows, ∀ b ∈ r.cuts.toList, fast b) : AllRows rows := by
  intro r listed p w hm
  obtain ⟨i,b,found,hit⟩ := hm
  have row : r.cuts.toList[i]? = some b := by simpa using found
  exact fast_strict b p w (h r listed b (List.mem_of_getElem? row)) hit
#print axioms separation_outside_fast

#print axioms fast_lower
#print axioms fast_separation
end FifthStrict.Endpoint
