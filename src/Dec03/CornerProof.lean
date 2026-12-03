import Dec03.OriginalAnnotated
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate WormCoverage MeasureTheory
open MoserWorm.LowerBound.Certificate.Chord
namespace FifthStrict.CornerProof
abbrev Vars := Coordinate → DIval
inductive Search where
  | done
  | branch (axis : Coordinate) (left right : Search)
  deriving Repr

def edge (v : DIval) (side : Bool) := if side then v.hi else v.lo
def pin (box : Vars) (axis : Coordinate) (side : Bool) : Vars :=
  Function.update box axis (DIval.pt (edge (box axis) side))

def lower (q : IPoly Coordinate) (v : Vars) : Int :=
  max (centeredBound (collect (sortSupports (fun a b => coordinateCode a ≤ coordinateCode b) q)) v).lo
      (centeredBound q v).lo

def run (target : Int) (q : IPoly Coordinate) (v : Vars) : Search → Bool
  | .done => decide (target ≤ lower q v)
  | .branch i l r => run target q (pin v i false) l && run target q (pin v i true) r

def AtCorner (v : Vars) (y : Coordinate → ℝ) : Prop :=
  ∀ i, y i ∈ v i ∧ (y i = DIval.val (v i).lo ∨ y i = DIval.val (v i).hi)

theorem corner_pin (v : Vars) (y : Coordinate → ℝ) (h : AtCorner v y) (i : Coordinate) (flag : Bool)
    (atEnd : y i = DIval.val (edge (v i) flag)) : AtCorner (pin v i flag) y := by
  intro j
  by_cases same : j=i
  · subst j
    simp [pin,atEnd,DIval.mem_iff_val,DIval.pt]
  · simpa [pin,Function.update_of_ne same] using h j

theorem run_sound (target : Int) (q : IPoly Coordinate) (f : Multiaffine.Polynomial Coordinate ℝ)
    (hq : CoeffEncloses f q) (s : Search) (v : Vars) (y : Coordinate → ℝ)
    (cert : run target q v s = true) (inside : AtCorner v y) :
    DIval.val target ≤ f.eval y := by
  induction s generalizing v with
  | done =>
    have lim : target ≤ lower q v := of_decide_eq_true cert
    have val : DIval.val target ≤ DIval.val (lower q v) :=
      div_le_div_of_nonneg_right (by exact_mod_cast lim) (by positivity)
    have orig := centeredBound_lower hq (fun i => (inside i).1)
    have grouped := (DIval.mem_iff_val.mp (centeredBound_precollect_mem hq
      (fun a b => coordinateCode a ≤ coordinateCode b) (fun i => (inside i).1))).1
    apply val.trans
    unfold lower; rw [max_def]; split <;> first | exact orig | exact grouped
  | branch i l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp cert
    rcases (inside i).2 with lo|hi
    · exact il (pin v i false) hl (corner_pin v y inside i false lo)
    · exact ir (pin v i true) hr (corner_pin v y inside i true hi)

theorem throughout (target : Int) (q : IPoly Coordinate) (f : Multiaffine.Polynomial Coordinate ℝ)
    (hq : CoeffEncloses f q) (s : Search) (v : Vars) (x : Coordinate → ℝ)
    (cert : run target q v s = true) (inside : ∀ i, x i ∈ v i) : DIval.val target ≤ f.eval x := by
  let lo := fun i => DIval.val (v i).lo
  let hi := fun i => DIval.val (v i).hi
  have pos (i) := DIval.mem_iff_val.mp (inside i)
  apply Multiaffine.lower_bound f.separatelyAffine (lo:=lo) (hi:=hi) (fun i => pos i)
  intro y h
  apply run_sound target q f hq s v y cert
  intro i
  refine ⟨?_,h i⟩
  apply DIval.mem_iff_val.mpr
  rcases h i with l|r
  · rw [l]; exact ⟨le_rfl,(pos i).1.trans (pos i).2⟩
  · rw [r]; exact ⟨(pos i).1.trans (pos i).2,le_rfl⟩

def polynomial (b : PlacementBox) (f : AnnotatedLeaf) : IPoly Coordinate :=
  IPoly.sum ((plainLeaf f).map fun a =>
    (shoelacePolynomial (selectedPoints (rotatedVertices b) a.labels)).scale (DIval.pt a.weight))

def accepts (b : PlacementBox) (f : AnnotatedLeaf) (s : Search) : Bool :=
  checkAnnotatedLeaf b f && run Historical.screenCutoff (polynomial b f) (liftedBox b) s

private theorem weight_sum (b : PlacementBox) (f : Leaf) :
    ((realLeaf b f).map Prod.fst).sum = DIval.val ((f.map WeightedFan.weight).sum) := by
  induction f with
  | nil => simp [realLeaf,DIval.val]
  | cons a f ih =>
    change DIval.val a.weight + ((realLeaf b f).map Prod.fst).sum = DIval.val (a.weight + (f.map WeightedFan.weight).sum)
    rw [ih]; simp only [DIval.val,Int.cast_add,add_div]

theorem above (b : PlacementBox) (f : AnnotatedLeaf) (s : Search) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hc : accepts b f s = true) (hp : b.Mem (placementCoordinates p)) :
    nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  obtain ⟨weak,proof⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hw,hf,_⟩ := checkAnnotatedLeaf_evidence weak hp
  have ang : anglesValid b = true := by
    simp only [checkAnnotatedLeaf,Bool.and_eq_true] at weak
    exact weak.1.1.1.2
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
    · rw [weight_sum]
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
  | [a,b,c,d,e,g,h,i,j] => accepts (VerticalPairs.makeGrid a b c d e g h i j) f s
  | _ => false
theorem raw_lower (b : Box) (f : AnnotatedLeaf) (s : Search) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (ok : rawCheck f s b = true) (inside : inBox nativeReal (nativeCoord p) 0 b) :
    nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  unfold rawCheck at ok
  split at ok
  · rename_i a b c d e g h i j
    exact above (VerticalPairs.makeGrid a b c d e g h i j) f s p w ok (VerticalPairs.bridge _ p inside)
  · contradiction
#print axioms throughout
#print axioms raw_lower
end FifthStrict.CornerProof
