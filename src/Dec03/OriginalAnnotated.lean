import Dec03.KellerChordSound
import Dec03.FastScope
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate WormCoverage MeasureTheory
open MoserWorm.LowerBound.Certificate.Chord
namespace FifthStrict.OriginalAnnotated
def accepts (b : PlacementBox) (leaf : AnnotatedLeaf) : Bool :=
  checkAnnotatedLeaf b leaf && decide (Historical.screenCutoff ≤ HistoricalFan.bound b (plainLeaf leaf))

private theorem weight_sum (b : PlacementBox) (f : Leaf) :
    ((realLeaf b f).map Prod.fst).sum = DIval.val ((f.map WeightedFan.weight).sum) := by
  induction f with
  | nil => simp [realLeaf,DIval.val]
  | cons a f ih =>
    change DIval.val a.weight + ((realLeaf b f).map Prod.fst).sum = DIval.val (a.weight + (f.map WeightedFan.weight).sum)
    rw [ih]; simp only [DIval.val,Int.cast_add,add_div]

theorem poly_lower (box : PlacementBox) (f : Leaf) (p : Placement)
    (ok : anglesValid box = true) (inside : box.Mem (placementCoordinates p)) :
    DIval.val (HistoricalFan.bound box f) ≤
      (Corner.weightedShoelacePoly (realLeaf box f)).eval (liftedParameters box p) := by
  have vars := liftedBox_mem ok inside
  have encl := realLeaf_encloses ok f
  have left := (DIval.mem_iff_val.mp (centeredBound_precollect_mem encl
    (fun i j => coordinateCode i ≤ coordinateCode j) vars)).1
  have right := centeredBound_lower encl vars
  rw [HistoricalFan.bound,max_def]
  split <;> first | exact left | exact right

theorem above (b : PlacementBox) (f : AnnotatedLeaf) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hc : accepts b f = true) (hp : b.Mem (placementCoordinates p)) :
    nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  obtain ⟨weak,large⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hw,hf,_⟩ := checkAnnotatedLeaf_evidence weak hp
  have ang : anglesValid b = true := by
    simp only [checkAnnotatedLeaf,Bool.and_eq_true] at weak
    exact weak.1.1.1.2
  have lower := poly_lower b (plainLeaf f) p ang hp
  have span : Historical.screenCutoff ≤ HistoricalFan.bound b (plainLeaf f) := of_decide_eq_true large
  have h0 : nativeReal Historical.screenCutoff ≤ DIval.val (HistoricalFan.bound b (plainLeaf f)) := by
    have s (i : Int) : nativeReal i = DIval.val i := by norm_num [nativeReal,nativeScale,DIval.val,dfxS]
    simpa only [s] using nativeReal_mono span
  have volume : ENNReal.ofReal (nativeReal Historical.screenCutoff) ≤ placementVolume p := by
    apply (ENNReal.ofReal_le_ofReal (h0.trans lower)).trans
    apply weightedShoelacePoly_le_volume_of_bounds (liftedParameters_unit b p) (realLeaf b (plainLeaf f))
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      exact div_nonneg (by exact_mod_cast (hf a ha).1) (by positivity)
    · rw [weight_sum]
      have h : DIval.val ((List.map WeightedFan.weight (plainLeaf f)).sum) ≤ DIval.val dfxOne :=
        div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)
      exact h.trans_eq (by norm_num [DIval.val,dfxOne,dfxS])
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      have hb := (hf a ha).2.2.le_volume (placementHull_convex p) (by
        intro k hk
        exact selectedRealPoints_mem b p a.fan.labels (realLabels b k) (List.mem_map.mpr ⟨k,hk,rfl⟩))
      simpa only [points,selectedRealPoints,realLabels,List.map_map,Function.comp_def] using hb
  have sub : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have h := volume.trans (measure_mono sub)
  rw [← normArea_volume] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

def rawCheck (f : AnnotatedLeaf) : Box → Bool
  | [a,b,c,d,e,g,h,i,j] => accepts (VerticalPairs.makeGrid a b c d e g h i j) f
  | _ => false
theorem raw_lower (b : Box) (f : AnnotatedLeaf) (p : Placement) (w : ℂ ≃ᵢ ℂ) (ok : rawCheck f b = true)
    (inside : inBox nativeReal (nativeCoord p) 0 b) : nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  unfold rawCheck at ok
  split at ok
  · rename_i a b c d e g h i j
    exact above (VerticalPairs.makeGrid a b c d e g h i j) f p w ok (VerticalPairs.bridge _ p inside)
  · contradiction
#print axioms raw_lower
end FifthStrict.OriginalAnnotated
