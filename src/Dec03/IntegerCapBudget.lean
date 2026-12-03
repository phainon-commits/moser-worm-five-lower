import Dec03.IntegerCapGeometry
import CapGeometry
open MoserWorm Set MeasureTheory Complex
open scoped ENNReal BigOperators
namespace FifthStrict.IntegerCaps

noncomputable def planeG (p : Pt) : ℂ := ⟨(p.1:ℝ)/10000000,(p.2:ℝ)/10000000⟩
def diffG (p q : Pt) : Pt := (p.1-q.1,p.2-q.2)
def atG (l : List Pt) (i : Nat) := l.getD i (0,0)
def twiceArea (l : List Pt) : Int :=
  ∑ i ∈ Finset.range l.length, crossG (atG l i) (atG l ((i+1)%l.length))
def fanAt (l : List Pt) (i : Nat) := diffG (atG l i) (atG l 0)
def validFan (l : List Pt) : Bool :=
  decide (3 ≤ l.length) && (List.range l.length).all fun i => decide
    ((2 ≤ i → 0 < crossG (fanAt l 1) (fanAt l i)) ∧
     (2 ≤ i → i+1 < l.length → 0 < crossG (fanAt l i) (fanAt l (i+1))))

private theorem lift_at (l : List Pt) (i : Nat) :
    (l.map planeG).getD i 0 = planeG (atG l i) := by
  unfold atG
  by_cases h : i<l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h : i < (l.map planeG).length),
        List.getD_eq_getElem _ _ h]
    simp
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : l.length ≤ i),planeG]
    rfl

private theorem cross_scaled (a b : Pt) :
    cross (planeG a) (planeG b) = (crossG a b:ℝ)/100000000000000 := by
  simp [planeG,cross,crossG]
  ring

private theorem diff_scaled (a b : Pt) : planeG a-planeG b=planeG (diffG a b) := by
  apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,planeG,diffG] <;> ring

private theorem fan_real {l : List Pt} (ok : validFan l = true) : FanConditions (l.map planeG) := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  have cert (i) (hi : i < l.length) :=
    of_decide_eq_true ((List.all_eq_true.mp all) i (List.mem_range.mpr hi))
  refine ⟨by simpa using (of_decide_eq_true len : 3 ≤ l.length), ?_, ?_⟩
  · intro i h1 h2
    have cp := (cert i (by simpa using h2)).1 h1
    simp only [lift_at,diff_scaled,cross_scaled]
    exact div_pos (by exact_mod_cast cp) (by norm_num)
  · intro i h1 h2
    have hi : i+1<l.length := by simpa using h2
    have cp := (cert i (by omega)).2 h1 hi
    simp only [lift_at,diff_scaled,cross_scaled]
    exact div_pos (by exact_mod_cast cp) (by norm_num)

private theorem polygon_area (l : List Pt) :
    shoelace (l.map planeG) = (twiceArea l:ℝ)/200000000000000 := by
  simp only [shoelace,List.length_map,lift_at,cross_scaled,twiceArea]
  push_cast
  rw [← Finset.sum_div]
  ring

structure WallProof where
  wall : Wall
  a : Pt
  b : Pt
  chain : List Pt

def wallValid (core : Array Pt) (v : WallProof) : Bool :=
  let u := diffG v.b v.a
  let baseline := crossG u v.a
  let area := twiceArea v.chain
  decide (u ≠ (0,0) ∧ v.wall.nx = -u.2 ∧ v.wall.ny = u.1 ∧
      baseline = crossG u v.b ∧ v.a ∈ v.chain ∧ v.b ∈ v.chain ∧ 0 ≤ area ∧
      baseline + ceilingGrid - area ≤ v.wall.bound) &&
  v.chain.all (fun p => decide (p ∈ core.toList ∧ crossG u p ≤ baseline)) &&
  (decide (area=0) || validFan v.chain)

noncomputable def gridBudget : ℝ := (ceilingGrid:ℝ)/200000000000000

theorem wall_sound {core : Array Pt} {v : WallProof} (ok : wallValid core v = true)
    {H : Set ℂ} (conv : Convex ℝ H) (vertices : ∀ p ∈ core.toList, planeG p ∈ H)
    (upper : volume H ≤ ENNReal.ofReal gridBudget) (x : ℂ) (hx : x ∈ H) : Holds v.wall x := by
  obtain ⟨prev,fan⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numeric,each⟩ := Bool.and_eq_true_iff.mp prev
  obtain ⟨dir,nx,ny,same,memA,memB,nonneg,bound⟩ := of_decide_eq_true numeric
  let u := diffG v.b v.a
  let base := crossG u v.a
  let area := twiceArea v.chain
  have per (p : Pt) (hp : p ∈ v.chain) :
      p ∈ core.toList ∧ crossG u p ≤ base :=
    of_decide_eq_true ((List.all_eq_true.mp each) p hp)
  let K := convexHull ℝ {z | z ∈ v.chain.map planeG}
  have sub : K ⊆ H := by
    apply convexHull_min _ conv
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact vertices p (per p hp).1
  have line : ∀ z ∈ K, cross (planeG v.b-planeG v.a) z ≤ (base:ℝ)/100000000000000 := by
    apply CapGeometry.support_of_vertices
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    rw [diff_scaled,cross_scaled]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (per p hp).2) (by norm_num)
  have mk (p) (hp : p ∈ v.chain) : planeG p ∈ K :=
    subset_convexHull ℝ _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have lower : ENNReal.ofReal ((area:ℝ)/200000000000000) ≤ volume K := by
    rcases Bool.or_eq_true_iff.mp fan with z | f
    · have h : area=0 := of_decide_eq_true z
      simp [h]
    · rw [←polygon_area]
      exact (fan_shoelace_pos_le_volume _ (fan_real f) (convex_convexHull ℝ _)
        (fun p hp => subset_convexHull ℝ _ hp)).2
  have nz : planeG v.b-planeG v.a ≠ 0 := by
    rw [diff_scaled]
    intro zero
    have a := congrArg Complex.re zero
    have b := congrArg Complex.im zero
    simp [planeG] at a b
    apply dir
    exact Prod.ext a b
  have ba : cross (planeG v.b-planeG v.a) (planeG v.a) = (base:ℝ)/100000000000000 := by
    rw [diff_scaled,cross_scaled]
  have bb : cross (planeG v.b-planeG v.a) (planeG v.b) = (base:ℝ)/100000000000000 := by
    rw [diff_scaled,cross_scaled,←same]
  have cap := CapGeometry.straight_cap nz ba bb line sub conv (mk _ memA) (mk _ memB) hx
    (div_nonneg (by exact_mod_cast nonneg) (by norm_num)) lower (by norm_num [gridBudget,ceilingGrid]) upper
  have budget : (base:ℝ)+(ceilingGrid:ℝ)-(area:ℝ) ≤ v.wall.bound := by exact_mod_cast bound
  have scale : (v.wall.nx:ℝ)*(10000000*x.re)+(v.wall.ny:ℝ)*(10000000*x.im) =
      100000000000000*cross (planeG v.b-planeG v.a) x := by
    rw [nx,ny,diff_scaled]
    simp [planeG,cross]
    ring
  change _ ≤ (v.wall.bound:ℝ)
  rw [scale]
  unfold gridBudget at cap
  linarith

def wallCertificates (core : Array Pt) : List WallProof :=
  let slack := ceilingGrid-crossSum core 0 core.size
  (List.range core.size).flatMap fun j =>
    (List.range (core.size-1)).map fun m =>
      let a := cyclic core (j+m+1)
      let b := cyclic core j
      let chain := (List.range (core.size-m)).map fun n => cyclic core (j+m+1+n)
      ⟨⟨a.2-b.2,b.1-a.1,crossSum core j (m+1)+slack⟩,a,b,chain⟩

def provesCore (d : CutData) : Bool :=
  let certs := wallCertificates d.core
  decide (certs.map WallProof.wall = coreWalls d.core) && certs.all (wallValid d.core)

theorem from_core (d : CutData) (angular : boundCheck d = true) (proof : provesCore d = true)
    (K : Set ℂ) (g : ℂ ≃ᵢ ℂ) (conv : Convex ℝ K)
    (worm : ∀ z ∈ wormVertices, g z ∈ K) (core : ∀ p ∈ d.core.toList, planeG p ∈ K)
    (upper : volume K ≤ ENNReal.ofReal gridBudget) : False := by
  obtain ⟨mapped,valid⟩ := Bool.and_eq_true_iff.mp proof
  apply ruled_out d angular K g conv worm
  intro wall hwall z hz
  rw [←of_decide_eq_true mapped] at hwall
  obtain ⟨cert,hc,rfl⟩ := List.mem_map.mp hwall
  exact wall_sound ((List.all_eq_true.mp valid) cert hc) conv core upper z hz
#print axioms wall_sound
#print axioms from_core
end FifthStrict.IntegerCaps
