import Dec03.CornerProof
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate WormCoverage MeasureTheory
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.CornerProof
namespace FifthStrict.CornerGeometric
def shape (box : PlacementBox) (leaf : AnnotatedLeaf) : Bool :=
  let vars := liftedBox box
  box.valid && anglesValid box &&
  decide (((plainLeaf leaf).map WeightedFan.weight).sum ≤ dfxOne) &&
  leaf.all (fun f => decide (0 ≤ f.fan.weight ∧ f.fan.labels.Nodup) &&
    check vars (intervalLabels box) f.fan.labels f.witness)

theorem shape_evidence {box : PlacementBox} {leaf : AnnotatedLeaf}
    (hc : shape box leaf = true) {p : Placement}
    (hp : box.Mem (placementCoordinates p)) :
    (((plainLeaf leaf).map WeightedFan.weight).sum ≤ dfxOne) ∧
    (∀ f ∈ leaf, 0 ≤ f.fan.weight ∧ f.fan.labels.Nodup ∧
      Evidence (fun k => realize (liftedParameters box p) (realLabels box k))
        f.fan.labels f.witness) := by
  simp only [shape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨_, ha⟩, hw⟩, hf⟩ := hc
  have hvars := liftedBox_mem ha hp
  have hunit := liftedParameters_unit box p
  refine ⟨hw, ?_⟩
  intro f hmem
  obtain ⟨⟨hweight,hlabels⟩,hcheck⟩ := hf f hmem
  refine ⟨hweight,hlabels,check_sound ?_ hunit hvars f.witness f.fan.labels hcheck⟩
  intro k
  exact VertexEncloses.getD (realVertices_encloses ha) k.val

def accepts (b : PlacementBox) (f : AnnotatedLeaf) (s : Search) : Bool :=
  shape b f && run Historical.screenCutoff (polynomial b f) (liftedBox b) s

private theorem weight_sum (b : PlacementBox) (f : Leaf) :
    ((realLeaf b f).map Prod.fst).sum = DIval.val ((f.map WeightedFan.weight).sum) := by
  induction f with
  | nil => simp [realLeaf,DIval.val]
  | cons a f ih =>
    change DIval.val a.weight + ((realLeaf b f).map Prod.fst).sum = DIval.val (a.weight + (f.map WeightedFan.weight).sum)
    rw [ih]; simp only [DIval.val,Int.cast_add,add_div]

theorem above (b : PlacementBox) (f : AnnotatedLeaf) (s : Search) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hc : FifthStrict.CornerGeometric.accepts b f s = true) (hp : b.Mem (placementCoordinates p)) :
    nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  obtain ⟨weak,proof⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hw,hf⟩ := shape_evidence weak hp
  have ang : anglesValid b = true := by
    simp only [shape,Bool.and_eq_true] at weak
    exact weak.1.1.2
  have h := throughout Historical.screenCutoff (polynomial b f) _ (realLeaf_encloses ang (plainLeaf f)) s
    (liftedBox b) (liftedParameters b p) proof (liftedBox_mem ang hp)
  have h0 : nativeReal Historical.screenCutoff = DIval.val Historical.screenCutoff := by
    norm_num [nativeReal,nativeScale,DIval.val,dfxS]
  have vol : ENNReal.ofReal (nativeReal Historical.screenCutoff) ≤ placementVolume p := by
    apply (ENNReal.ofReal_le_ofReal (h0.le.trans h)).trans
    apply weightedShoelacePoly_le_volume_of_bounds (liftedParameters_unit b p) (realLeaf b (plainLeaf f))
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      exact div_nonneg (by exact_mod_cast (hf a ha).1) (by positivity)
    · rw [FifthStrict.CornerGeometric.weight_sum]
      have h' : DIval.val ((List.map WeightedFan.weight (plainLeaf f)).sum) ≤ DIval.val dfxOne :=
        div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)
      exact h'.trans_eq (by norm_num [DIval.val,dfxOne,dfxS])
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      have hb := (hf a ha).2.2.le_volume (placementHull_convex p) (by
        intro k hk
        exact selectedRealPoints_mem b p a.fan.labels (realLabels b k) (List.mem_map.mpr ⟨k,hk,rfl⟩))
      simpa only [points,selectedRealPoints,realLabels,List.map_map,Function.comp_def] using hb
  have sub : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have incl := vol.trans (measure_mono sub)
  rw [← normArea_volume] at incl
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp incl

def rawCheck (f : AnnotatedLeaf) (s : Search) : Box → Bool
  | [a,b,c,d,e,g,h,i,j] => FifthStrict.CornerGeometric.accepts (VerticalPairs.makeGrid a b c d e g h i j) f s
  | _ => false
theorem raw_lower (b : Box) (f : AnnotatedLeaf) (s : Search) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (ok : FifthStrict.CornerGeometric.rawCheck f s b = true) (inside : inBox nativeReal (nativeCoord p) 0 b) :
    nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  unfold FifthStrict.CornerGeometric.rawCheck at ok
  split at ok
  · rename_i a b c d e g h i j
    exact FifthStrict.CornerGeometric.above (VerticalPairs.makeGrid a b c d e g h i j) f s p w ok (VerticalPairs.bridge _ p inside)
  · contradiction

#print axioms FifthStrict.CornerGeometric.raw_lower
end FifthStrict.CornerGeometric
