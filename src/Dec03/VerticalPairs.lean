import HistoricalFanTree
import Whole15047
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate WormCoverage MeasureTheory
namespace FifthStrict.VerticalPairs
def native (b : PlacementBox) : Box := [(b[0].lo,b[0].hi),(b[1].lo,b[1].hi),(b[2].lo,b[2].hi),(b[3].lo,b[3].hi),(b[4].lo,b[4].hi),(b[5].lo,b[5].hi),(b[6].lo,b[6].hi),(b[7].lo,b[7].hi),(b[8].lo,b[8].hi)]

theorem bridge (b : PlacementBox) (p : Placement)
    (mem : inBox nativeReal (nativeCoord p) 0 (native b)) : b.Mem (placementCoordinates p) := by
  have scale (m : Int) : DIval.val m = nativeReal m := by norm_num [nativeReal,nativeScale,DIval.val,dfxS]
  intro j
  fin_cases j
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.1,mem.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.2.2.1,mem.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.2.2.2.2.1,mem.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.2.2.2.2.2.2.1,mem.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.2.2.2.2.2.2.2.2.1,mem.2.2.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.2.2.2.2.2.2.2.2.2.2.1,mem.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.2.2.2.2.2.2.2.2.2.2.2.2.1,mem.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,mem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · apply DIval.mem_iff_val.mpr
    simp only [scale]
    exact ⟨mem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,mem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

def height (b : PlacementBox) (j : Label) : DIval :=
  (directPosition (liftedBox b) ((rotatedVertices b).getD j.val (.fixed (DIval.ofInt 0,DIval.ofInt 0)))).2

noncomputable def actual (b : PlacementBox) (p : Placement) (j : Label) : ℂ :=
  realize (liftedParameters b p) ((realVertices b).getD j.val (.fixed (0,0)))

theorem actual_mem (b : PlacementBox) (p : Placement) (j : Label) : actual b p j ∈ placementHull p := by
  apply realVertices_mem b p
  rw [List.getD_eq_getElem _ _ (by rw [realVertices_length]; exact j.isLt)]
  exact List.getElem_mem _

theorem enclosed (b : PlacementBox) (j : Label) (p : Placement) (ok : anglesValid b = true)
    (pos : b.Mem (placementCoordinates p)) : (actual b p j).im ∈ height b j :=
  (directPosition_mem (VertexEncloses.getD (realVertices_encloses ok) j.val) (liftedBox_mem ok pos)).2

def check (b : PlacementBox) (low high : Label) : Bool :=
  decide (2*Historical.screenCutoff ≤ (height b high).lo - (height b low).hi)

theorem pair_lower (b : PlacementBox) (low high : Label) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (ok : anglesValid b = true) (cert : check b low high = true) (pos : b.Mem (placementCoordinates p)) :
    nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  have lower := (DIval.mem_iff_val.mp (enclosed b high p ok pos)).1
  have upper := (DIval.mem_iff_val.mp (enclosed b low p ok pos)).2
  have diff : 2*Historical.screenCutoff ≤ (height b high).lo - (height b low).hi := of_decide_eq_true cert
  have hr : (2:ℝ)*(Historical.screenCutoff:ℝ) ≤ ((height b high).lo:ℝ) - ((height b low).hi:ℝ) := by exact_mod_cast diff
  have h := GlobalStrict.Four.placementVerticalQuad p (actual_mem b p low) (actual_mem b p high)
  have sub : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have f := h.trans (measure_mono sub)
  rw [← normArea_volume] at f
  have realBound : ((actual b p high).im-(actual b p low).im)/2 ≤ normArea5 p w :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp f
  have sc (m : Int) : DIval.val m = nativeReal m := by norm_num [nativeReal,nativeScale,DIval.val,dfxS]
  rw [sc] at lower upper
  unfold nativeReal at lower upper ⊢
  norm_num only [nativeScale,Nat.cast_ofNat] at lower upper ⊢
  linarith

def anyPair (b : PlacementBox) : Bool :=
  anglesValid b && (List.finRange 13).any (fun l => (List.finRange 13).any (check b l))

theorem certified (b : PlacementBox) (p : Placement) (w : ℂ ≃ᵢ ℂ) (ok : anyPair b = true)
    (inside : inBox nativeReal (nativeCoord p) 0 (native b)) : nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  obtain ⟨ang,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l,_,hl⟩ := List.any_eq_true.mp h
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp hl
  exact pair_lower b l r p w ang hr (bridge b p inside)

def iv (q : Interval) : DIval := ⟨q.1,q.2⟩
def makeGrid (a b c d e f g h i : Interval) : PlacementBox := #v[iv a,iv b,iv c,iv d,iv e,iv f,iv g,iv h,iv i]
def rawCheck : Box → Bool
  | [a,b,c,d,e,f,g,h,i] => anyPair (makeGrid a b c d e f g h i)
  | _ => false

theorem raw_lower (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ) (ok : rawCheck b = true)
    (inside : inBox nativeReal (nativeCoord p) 0 b) : nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  unfold rawCheck at ok
  split at ok
  · rename_i a b c d e f g h i
    exact certified (makeGrid a b c d e f g h i) p w ok inside
  · contradiction
#print axioms raw_lower
end FifthStrict.VerticalPairs
