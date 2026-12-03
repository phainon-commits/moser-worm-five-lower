import ActualHulls
import AngularSound
import CapBounds
import GridRigid
import InnerHull
import Late768FastAngles
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import OrdinaryAreaBridge
import WideRectBinding

section
open Set Complex MoserWorm FifthStrict.Inner
namespace FifthLate768A307001
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30631, 2, 0], SHA256 318c28a45cafffc06aefec975ec69a62b0906e5bc2102b319634300ac12263b2
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-58731664512219/281474976710656), (-3709467019361965/18014398509481984), (-14150845645270059/36028797018963968), (-28097421321826391/72057594037927936)⟩, ⟨(1202925968744315/18014398509481984), (1241787184026357/18014398509481984), (437418730974971/18014398509481984), (2017688855804887/72057594037927936)⟩, ⟨(-7789514207219253/18014398509481984), (-30994800973600033/72057594037927936), (970035183072539/18014398509481984), (2071823687444405/36028797018963968)⟩, ⟨(-28799754173386709/72057594037927936), (-28464579360877847/72057594037927936), (942596025246649/18014398509481984), (3988593606140051/72057594037927936)⟩, ⟨(-27073821019868455/72057594037927936), (-26744537692548921/72057594037927936), (-10091875841708237/36028797018963968), (-9985935144494073/36028797018963968)⟩, ⟨(-774796846292433/18014398509481984), (-2764697718211263/72057594037927936), (-21599978913623983/72057594037927936), (-2674157409644255/9007199254740992)⟩, ⟨(1440080514067353/72057594037927936), (1768689240913421/72057594037927936), (989306092423577/36028797018963968), (1100991411986903/36028797018963968)⟩, ⟨(-17449864749910747/36028797018963968), (-8652036910078363/18014398509481984), (-682560684700295/18014398509481984), (-1332999221809229/36028797018963968)⟩, ⟨(6117980696367975/18014398509481984), (24770390924103925/72057594037927936), (-6170692638610109/72057594037927936), (-3056810292388669/36028797018963968)⟩, ⟨(3507793413780521/9007199254740992), (14176964584876105/36028797018963968), (605499817720825/72057594037927936), (669744112903547/72057594037927936)⟩, ⟨(-31316191254173209/72057594037927936), (-484651923680331/1125899906842624), (4053121958879705/72057594037927936), (1027548503178119/18014398509481984)⟩]
def points : Fin 6 → PQ := ![((-1/2), (0)), ((-3711549/10000000), (-2771653/10000000)), ((-1035699/5000000), (-3890953/10000000)), ((4999999/10000000), (0)), ((3894431/10000000), (8403/1000000)), ((-4307347/10000000), (560239/10000000))]
def triangles : Fin 6 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,11,3⟩, ⟨0,1,11⟩, ⟨0,11,3⟩, ⟨0,1,11⟩], ![⟨0,11,12⟩, ⟨0,1,4⟩, ⟨0,1,12⟩, ⟨0,1,4⟩]]
def cert (j : Fin 6) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A307001
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A307001
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71331897332953441),(344604553604916212,344869090411386463),(3742001265713952,3886116453789807),(-13768465309176073,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-8983794948197474,-8818526913611285),(-3417015353110497,-3128784976958787),(-1030890002543833,-1029608623353800)]
def sourceAngles : Fin 3 → Angle := ![Late768FastAngles.a3,Late768FastAngles.a5,Late768FastAngles.a2]
theorem angleChecks : ∀ i, AngleCheck sourceBox (sourceAngles i) i := by
  intro i
  fin_cases i
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t3⟩ <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t5⟩ <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t2⟩ <;> decide +kernel
theorem enclosures : ∀ j, Encloses (rect (index j)) (output sourceBox sourceAngles j) := by decide +kernel
theorem actual_inside (p : Placement) (h : InRaw sourceBox p) (i : Fin 13) : insideRect (rect i) (labeledVertex p i) := by
  by_cases h0 : i=0
  · subst i
    norm_num [rect,insideRect,labeledVertex,labeledVertices,Complex.div_ofNat_re,Complex.div_ofNat_im]
  by_cases h1 : i=1
  · subst i
    norm_num [rect,insideRect,labeledVertex,labeledVertices,Complex.div_ofNat_re,Complex.div_ofNat_im]
  have eq : ∃ j : Fin 11, index j=i := by
    have n0 : i.val ≠ 0 := fun e => h0 (Fin.ext e)
    have n1 : i.val ≠ 1 := fun e => h1 (Fin.ext e)
    refine ⟨⟨i.val-2,by omega⟩,Fin.ext ?_⟩
    change i.val-2+2=i.val
    omega
  obtain ⟨j,rfl⟩ := eq
  exact inside_of_encloses (enclosures j) (output_sound p h angleChecks j)
theorem actual_core (p : Placement) (h : InRaw sourceBox p) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ placementHull p :=
 inner (placementHull_convex p) (placementHull_compact p).isClosed (labeledVertex p) (labeledVertex_mem_hull p) (actual_inside p h)
#print axioms actual_core
end FifthLate768A307001
end

section
open FifthStrict FifthStrict.Inner FifthLate768A307001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A307001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def budget : ℝ := 2394390297/10000000000
theorem budget_pos : 0 ≤ budget := by norm_num [budget,U4,U4Q]
def qcross (u v : PQ) := u.1*v.2-u.2*v.1
theorem cross_plane (u v : PQ) : cross (plane u) (plane v) = (qcross u v : ℝ) := by simp [plane,cross,qcross]

noncomputable def core0 (j : Fin 6) := plane (points j)
theorem core0_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i)) (j : Fin 6) :
    core0 j ∈ convexHull ℝ (range vtx) :=
  inner (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core0_val0 : core0 0 = (⟨(-1/2),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 0 = ((-1/2),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val1 : core0 1 = (⟨(-3711549/10000000),(-2771653/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-3711549/10000000),(-2771653/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-1035699/5000000),(-3890953/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-1035699/5000000),(-3890953/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(3894431/10000000),(8403/1000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((3894431/10000000),(8403/1000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(-4307347/10000000),(560239/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((-4307347/10000000),(560239/10000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A307001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A307001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A307001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A307001Cap00_u_eq : (core0 0-core0 1) = plane ((-1288451/10000000),(2771653/10000000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A307001Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A307001Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A307001Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (2771653/20000000) := by
  rw [Late768A307001Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A307001Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (2771653/20000000) := by
  rw [Late768A307001Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A307001Cap00_scale (x : ℂ) : (-2771653:ℝ)*(10000000*x.re)+(-1288451:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A307001Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A307001Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 0]
private theorem Late768A307001Cap00_cond : FanConditions Late768A307001Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A307001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A307001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A307001Cap00_area_val : shoelace Late768A307001Cap00_chain = (47778395757739/200000000000000) := by
  norm_num [shoelace,Late768A307001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A307001Cap00_in_half : ∀ p ∈ Late768A307001Cap00_chain, cross (core0 0-core0 1) p ≤ (2771653/20000000) := by
  intro p hp; simp only [Late768A307001Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A307001Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2771653:ℝ)*(10000000*x.re)+(-1288451:ℝ)*(10000000*x.im) ≤ (13967675182261) := by
  let K := convexHull ℝ {x | x ∈ Late768A307001Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A307001Cap00_chain at hp
    simp only [Late768A307001Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A307001Cap00_chain Late768A307001Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A307001Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A307001Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap00_chain])
  have g := CapGeometry.straight_cap Late768A307001Cap00_dir Late768A307001Cap00_base_a Late768A307001Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A307001Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47778395757739/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A307001Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A307001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A307001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A307001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A307001Cap01_u_eq : (core0 0-core0 2) = plane ((-1464301/5000000),(3890953/10000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A307001Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A307001Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A307001Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (3890953/20000000) := by
  rw [Late768A307001Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A307001Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (3890953/20000000) := by
  rw [Late768A307001Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A307001Cap01_scale (x : ℂ) : (-3890953:ℝ)*(10000000*x.re)+(-2928602:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A307001Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A307001Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 0]
private theorem Late768A307001Cap01_cond : FanConditions Late768A307001Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A307001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A307001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A307001Cap01_area_val : shoelace Late768A307001Cap01_chain = (11168657380609/50000000000000) := by
  norm_num [shoelace,Late768A307001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A307001Cap01_in_half : ∀ p ∈ Late768A307001Cap01_chain, cross (core0 0-core0 2) p ≤ (3890953/20000000) := by
  intro p hp; simp only [Late768A307001Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A307001Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3890953:ℝ)*(10000000*x.re)+(-2928602:ℝ)*(10000000*x.im) ≤ (22667941417564) := by
  let K := convexHull ℝ {x | x ∈ Late768A307001Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A307001Cap01_chain at hp
    simp only [Late768A307001Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A307001Cap01_chain Late768A307001Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A307001Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A307001Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap01_chain])
  have g := CapGeometry.straight_cap Late768A307001Cap01_dir Late768A307001Cap01_base_a Late768A307001Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A307001Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((11168657380609/50000000000000):ℝ)) flo budget_pos upper
  rw [Late768A307001Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A307001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A307001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A307001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A307001Cap02_u_eq : (core0 1-core0 2) = plane ((-1640151/10000000),(11193/100000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A307001Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A307001Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A307001Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (8700266235303/100000000000000) := by
  rw [Late768A307001Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A307001Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (8700266235303/100000000000000) := by
  rw [Late768A307001Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A307001Cap02_scale (x : ℂ) : (-1119300:ℝ)*(10000000*x.re)+(-1640151:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A307001Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A307001Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 0,core0 1]
private theorem Late768A307001Cap02_cond : FanConditions Late768A307001Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A307001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A307001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A307001Cap02_area_val : shoelace Late768A307001Cap02_chain = (47778395757739/200000000000000) := by
  norm_num [shoelace,Late768A307001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A307001Cap02_in_half : ∀ p ∈ Late768A307001Cap02_chain, cross (core0 1-core0 2) p ≤ (8700266235303/100000000000000) := by
  intro p hp; simp only [Late768A307001Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A307001Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1119300:ℝ)*(10000000*x.re)+(-1640151:ℝ)*(10000000*x.im) ≤ (8809676417564) := by
  let K := convexHull ℝ {x | x ∈ Late768A307001Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A307001Cap02_chain at hp
    simp only [Late768A307001Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A307001Cap02_chain Late768A307001Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A307001Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A307001Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap02_chain])
  have g := CapGeometry.straight_cap Late768A307001Cap02_dir Late768A307001Cap02_base_a Late768A307001Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A307001Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47778395757739/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A307001Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A307001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A307001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A307001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A307001Cap03_u_eq : (core0 1-core0 3) = plane ((-2177887/2500000),(-2771653/10000000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A307001Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A307001Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A307001Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (13858262228347/100000000000000) := by
  rw [Late768A307001Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A307001Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (13858262228347/100000000000000) := by
  rw [Late768A307001Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A307001Cap03_scale (x : ℂ) : (2771653:ℝ)*(10000000*x.re)+(-8711548:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A307001Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A307001Cap03_chain := [core0 3,core0 4,core0 5,core0 0,core0 1]
private theorem Late768A307001Cap03_cond : FanConditions Late768A307001Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A307001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A307001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A307001Cap03_area_val : shoelace Late768A307001Cap03_chain = (4185203830217/25000000000000) := by
  norm_num [shoelace,Late768A307001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A307001Cap03_in_half : ∀ p ∈ Late768A307001Cap03_chain, cross (core0 1-core0 3) p ≤ (13858262228347/100000000000000) := by
  intro p hp; simp only [Late768A307001Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A307001Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (2771653:ℝ)*(10000000*x.re)+(-8711548:ℝ)*(10000000*x.im) ≤ (28264437526611) := by
  let K := convexHull ℝ {x | x ∈ Late768A307001Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A307001Cap03_chain at hp
    simp only [Late768A307001Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A307001Cap03_chain Late768A307001Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A307001Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A307001Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap03_chain])
  have g := CapGeometry.straight_cap Late768A307001Cap03_dir Late768A307001Cap03_base_a Late768A307001Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A307001Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((4185203830217/25000000000000):ℝ)) flo budget_pos upper
  rw [Late768A307001Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A307001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A307001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A307001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A307001Cap04_u_eq : (core0 2-core0 3) = plane ((-7071397/10000000),(-3890953/10000000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A307001Cap04_dir : (core0 2-core0 3) ≠ 0 := by
  rw [Late768A307001Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A307001Cap04_base_a : cross (core0 2-core0 3) (core0 3) = (19454761109047/100000000000000) := by
  rw [Late768A307001Cap04_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A307001Cap04_base_b : cross (core0 2-core0 3) (core0 2) = (19454761109047/100000000000000) := by
  rw [Late768A307001Cap04_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A307001Cap04_scale (x : ℂ) : (3890953:ℝ)*(10000000*x.re)+(-7071397:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [Late768A307001Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A307001Cap04_chain := [core0 3,core0 4,core0 5,core0 0,core0 1,core0 2]
private theorem Late768A307001Cap04_cond : FanConditions Late768A307001Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A307001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A307001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A307001Cap04_area_val : shoelace Late768A307001Cap04_chain = (47778395757739/200000000000000) := by
  norm_num [shoelace,Late768A307001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A307001Cap04_in_half : ∀ p ∈ Late768A307001Cap04_chain, cross (core0 2-core0 3) p ≤ (19454761109047/100000000000000) := by
  intro p hp; simp only [Late768A307001Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A307001Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3890953:ℝ)*(10000000*x.re)+(-7071397:ℝ)*(10000000*x.im) ≤ (19564171291308) := by
  let K := convexHull ℝ {x | x ∈ Late768A307001Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A307001Cap04_chain at hp
    simp only [Late768A307001Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A307001Cap04_chain Late768A307001Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A307001Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A307001Cap04_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap04_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap04_chain])
  have g := CapGeometry.straight_cap Late768A307001Cap04_dir Late768A307001Cap04_base_a Late768A307001Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A307001Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47778395757739/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A307001Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A307001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A307001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A307001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A307001Cap05_u_eq : (core0 4-core0 5) = plane ((4100889/5000000),(-476209/10000000)) := by
  rw [core0_val4,core0_val5]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A307001Cap05_dir : (core0 4-core0 5) ≠ 0 := by
  rw [Late768A307001Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A307001Cap05_base_a : cross (core0 4-core0 5) (core0 5) = (2543758497419/100000000000000) := by
  rw [Late768A307001Cap05_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A307001Cap05_base_b : cross (core0 4-core0 5) (core0 4) = (2543758497419/100000000000000) := by
  rw [Late768A307001Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A307001Cap05_scale (x : ℂ) : (476209:ℝ)*(10000000*x.re)+(8201778:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 4-core0 5) x := by
  rw [Late768A307001Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A307001Cap05_chain := [core0 5,core0 0,core0 1,core0 2,core0 3,core0 4]
private theorem Late768A307001Cap05_cond : FanConditions Late768A307001Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A307001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A307001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A307001Cap05_area_val : shoelace Late768A307001Cap05_chain = (47778395757739/200000000000000) := by
  norm_num [shoelace,Late768A307001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A307001Cap05_in_half : ∀ p ∈ Late768A307001Cap05_chain, cross (core0 4-core0 5) p ≤ (2543758497419/100000000000000) := by
  intro p hp; simp only [Late768A307001Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A307001Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (476209:ℝ)*(10000000*x.re)+(8201778:ℝ)*(10000000*x.im) ≤ (2653168679680) := by
  let K := convexHull ℝ {x | x ∈ Late768A307001Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A307001Cap05_chain at hp
    simp only [Late768A307001Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A307001Cap05_chain Late768A307001Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A307001Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A307001Cap05_area_val] at flo
  have memA : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap05_chain])
  have memB : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A307001Cap05_chain])
  have g := CapGeometry.straight_cap Late768A307001Cap05_dir Late768A307001Cap05_base_a Late768A307001Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A307001Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47778395757739/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A307001Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A307001Caps
end

section
namespace Late768A307001OuterData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
structure Row where
  n1x : Int
  n1y : Int
  n2x : Int
  n2y : Int
  n3x : Int
  n3y : Int
  p1x : Int
  p1y : Int
  p2x : Int
  p2y : Int
  p3x : Int
  p3y : Int
  h1 : Int
  h2 : Int
  h3 : Int
  den : Int
  i : Int
  z : Int

def valid (r : Row) : Bool := Id.run do
 let x := r.n2x*r.n3y-r.n2y*r.n3x
 let y := r.n3x*r.n1y-r.n3y*r.n1x
 let z := r.n1x*r.n2y-r.n1y*r.n2x
 let sign := if x+y+z < 0 then (-1:Int) else 1
 let w1 := sign*x
 let w2 := sign*y
 let w3 := sign*z
 let P := r.den*(w1*(r.n1x*r.p1x+r.n1y*r.p1y)+w2*(r.n2x*r.p2x+r.n2y*r.p2y)+w3*(r.n3x*r.p3x+r.n3y*r.p3y))
 let V := r.den*(w1*(-r.n1x*r.p1y+r.n1y*r.p1x)+w2*(-r.n2x*r.p2y+r.n2y*r.p2x)+w3*(-r.n3x*r.p3y+r.n3y*r.p3x))
 let H := w1*r.h1+w2*r.h2+w3*r.h3
 let A := P-H
 let B := 2*V
 let C := -P-H
 let L := A*r.z*r.z+B*r.i*r.z+C*r.i*r.i
 let T := r.i+1
 let R := A*r.z*r.z+B*T*r.z+C*T*T
 let M := 2*L+B*r.z+2*C*r.i
 return decide (r.den>0 ∧ r.z>0 ∧ 0≤r.i ∧ r.i<r.z ∧ 0≤w1 ∧ 0≤w2 ∧ 0≤w3 ∧ 0<w1+w2+w3 ∧ w1*r.n1x+w2*r.n2x+w3*r.n3x=0 ∧ w1*r.n1y+w2*r.n2y+w3*r.n3y=0 ∧ 0<L ∧ 0<R ∧ 0<M)

def contiguous : List (Nat × Nat) → Nat → Nat → Bool
 | [], current, total => decide (current = total)
 | (lo, hi)::xs, current, total => decide (lo = current ∧ lo < hi) && contiguous xs hi total
-- source cell 270, route 8951-0-8, SHA256 318c28a45cafffc06aefec975ec69a62b0906e5bc2102b319634300ac12263b2, outer precision 32
def data_0_0 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 8809676417564, 19564171291308, 2653168679680, 1, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 8809676417564, 19564171291308, 2653168679680, 1, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1506509, -2531385, -1163425, -2527714, 2467707, 447488, 8809676417564, 19564171291308, 2653168679680, 1, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-1119300, -1640151, 2771653, -8711548, 476209, 8201778, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8809676417564, 28264437526611, 2653168679680, 1, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 13967675182261, 19564171291308, 2653168679680, 1, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 8809676417564, 19564171291308, 2653168679680, 1, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-1119300, -1640151, 2771653, -8711548, 476209, 8201778, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 8809676417564, 28264437526611, 2653168679680, 1, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 13967675182261, 19564171291308, 2653168679680, 1, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 13967675182261, 19564171291308, 2653168679680, 1, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 8809676417564, 19564171291308, 2653168679680, 1, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 8809676417564, 19564171291308, 2653168679680, 1, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1619156, -2323265, 447488, -2467707, -2531385, 1506509, 8809676417564, 19564171291308, 2653168679680, 1, 0, 128⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8809676417564, 19564171291308, 2653168679680, 1, 1, 128⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8809676417564, 19564171291308, 2653168679680, 1, 1, 64⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8809676417564, 19564171291308, 2653168679680, 1, 1, 32⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8809676417564, 19564171291308, 2653168679680, 1, 1, 16⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8809676417564, 19564171291308, 2653168679680, 1, 1, 8⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 13967675182261, 19564171291308, 2653168679680, 1, 1, 4⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-3890953, -2928602, 3890953, -7071397, 476209, 8201778, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 22667941417564, 19564171291308, 2653168679680, 1, 1, 2⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 8809676417564, 19564171291308, 2653168679680, 1, 0, 8⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-1119300, -1640151, 2771653, -8711548, 476209, 8201778, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 8809676417564, 28264437526611, 2653168679680, 1, 1, 8⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13967675182261, 19564171291308, 2653168679680, 1, 1, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13967675182261, 19564171291308, 2653168679680, 1, 1, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 8809676417564, 19564171291308, 2653168679680, 1, 0, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-1119300, -1640151, 2771653, -8711548, 476209, 8201778, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 8809676417564, 28264437526611, 2653168679680, 1, 1, 4⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 13967675182261, 19564171291308, 2653168679680, 1, 2, 4⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 13967675182261, 19564171291308, 2653168679680, 1, 3, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 8809676417564, 19564171291308, 2653168679680, 1, 0, 2⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8809676417564, 19564171291308, 2653168679680, 1, 2, 4⟩
theorem row_0_28 : valid data_0_28 = true := by decide +kernel
def data_0_29 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8809676417564, 19564171291308, 2653168679680, 1, 6, 8⟩
theorem row_0_29 : valid data_0_29 = true := by decide +kernel
def data_0_30 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8809676417564, 19564171291308, 2653168679680, 1, 7, 8⟩
theorem row_0_30 : valid data_0_30 = true := by decide +kernel
def data_0_31 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 8809676417564, 19564171291308, 2653168679680, 1, 0, 4⟩
theorem row_0_31 : valid data_0_31 = true := by decide +kernel
def data_0_32 : Row := ⟨-2771653, -1288451, 3890953, -7071397, 476209, 8201778, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 13967675182261, 19564171291308, 2653168679680, 1, 1, 4⟩
theorem row_0_32 : valid data_0_32 = true := by decide +kernel
def data_0_33 : Row := ⟨-1119300, -1640151, 3890953, -7071397, 476209, 8201778, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 8809676417564, 19564171291308, 2653168679680, 1, 1, 2⟩
theorem row_0_33 : valid data_0_33 = true := by decide +kernel
theorem cover_0_0_0 : contiguous [(0, 2), (2, 3), (3, 4), (4, 8), (8, 16)] 0 16 = true := by decide +kernel
theorem cover_0_0_1 : contiguous [(0, 1), (1, 2), (2, 3), (3, 4)] 0 4 = true := by decide +kernel
theorem cover_0_0_2 : contiguous [(0, 1), (1, 2)] 0 2 = true := by decide +kernel
theorem cover_0_0_3 : contiguous [(0, 1), (1, 2), (2, 4), (4, 8), (8, 16), (16, 32), (32, 64), (64, 128)] 0 128 = true := by decide +kernel
theorem cover_0_1_0 : contiguous [(0, 1), (1, 2), (2, 4), (4, 8)] 0 8 = true := by decide +kernel
theorem cover_0_1_1 : contiguous [(0, 1), (1, 2), (2, 3), (3, 4)] 0 4 = true := by decide +kernel
theorem cover_0_1_2 : contiguous [(0, 4), (4, 6), (6, 7), (7, 8)] 0 8 = true := by decide +kernel
theorem cover_0_1_3 : contiguous [(0, 1), (1, 2), (2, 4)] 0 4 = true := by decide +kernel
#print axioms row_0_0
#print axioms cover_0_0_0
end Late768A307001OuterData
end

section
namespace FifthLate768A307001AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (74401720192595328982908751:ℝ)+(-427131869612654939457606798:ℝ)*t+(-1100525990463964607063799983:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (74401720192595328982908751:ℝ) (-427131869612654939457606798:ℝ) (-1100525990463964607063799983:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (16752547330633439420987143:ℝ)+(178853750006452894194810978:ℝ)*t+(-1042876817602002717501878375:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (16752547330633439420987143:ℝ) (178853750006452894194810978:ℝ) (-1042876817602002717501878375:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-125711084294261728527613337:ℝ)+(850468292187575551198263444:ℝ)*t+(-900413185977107549553277895:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-125711084294261728527613337:ℝ) (850468292187575551198263444:ℝ) (-900413185977107549553277895:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-135786376472742072556899101:ℝ)+(891462528577153552530453546:ℝ)*t+(-888499978789039114866095129:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-135786376472742072556899101:ℝ) (891462528577153552530453546:ℝ) (-888499978789039114866095129:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-573699696905013767264237521:ℝ)+(2369849838936815781723012324:ℝ)*t+(-1407944854469095310647094173:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-573699696905013767264237521:ℝ) (2369849838936815781723012324:ℝ) (-1407944854469095310647094173:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (86246034229899440937874729:ℝ)+(269080663830256781142194796:ℝ)*t+(-1112370304501268719018765961:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (86246034229899440937874729:ℝ) (269080663830256781142194796:ℝ) (-1112370304501268719018765961:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-75401547473024718051593636:ℝ)+(773215695581586056183424336:ℝ)*t+(-948884807788756469371400594:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-75401547473024718051593636:ℝ) (773215695581586056183424336:ℝ) (-948884807788756469371400594:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-545883465890571448322389542:ℝ)+(1917593991911725958816051430:ℝ)*t+(-1435761085483537629588942152:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-545883465890571448322389542:ℝ) (1917593991911725958816051430:ℝ) (-1435761085483537629588942152:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1239086959944099969461884254:ℝ)+(2366146014326687404930716822:ℝ)*t+(-742557591430009108449447440:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1239086959944099969461884254:ℝ) (2366146014326687404930716822:ℝ) (-742557591430009108449447440:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (68315718647948696717892715:ℝ)+(549801724520789450202830556:ℝ)*t+(-1094439988919317974798783947:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (68315718647948696717892715:ℝ) (549801724520789450202830556:ℝ) (-1094439988919317974798783947:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-261995263025797358839614110:ℝ)+(1037966217793502262697286358:ℝ)*t+(-764129007245571919241277122:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-261995263025797358839614110:ℝ) (1037966217793502262697286358:ℝ) (-764129007245571919241277122:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (1:ℝ)) : 0 < (5920973761066492308197563:ℝ)+(-502133744219774560401663012:ℝ)*t+(-1032045244032435770389088795:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (5920973761066492308197563:ℝ) (-502133744219774560401663012:ℝ) (-1032045244032435770389088795:ℝ) (0:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (2:ℝ)) : 0 < (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-201776592899685064409891:ℝ) (537163981891067336520596892:ℝ) (-1025922493678469593016481341:ℝ) (1:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (2:ℝ)) : 0 < (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-201776592899685064409891:ℝ) (537163981891067336520596892:ℝ) (-1025922493678469593016481341:ℝ) (1:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (1:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (2:ℝ)) : 0 < (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-201776592899685064409891:ℝ) (537163981891067336520596892:ℝ) (-1025922493678469593016481341:ℝ) (1:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (2:ℝ)) : 0 < (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-201776592899685064409891:ℝ) (537163981891067336520596892:ℝ) (-1025922493678469593016481341:ℝ) (1:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-201776592899685064409891:ℝ) (537163981891067336520596892:ℝ) (-1025922493678469593016481341:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-323832144876953546406602714:ℝ)+(2163057198347471668916425542:ℝ)*t+(-1657812406497155531504728980:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-323832144876953546406602714:ℝ) (2163057198347471668916425542:ℝ) (-1657812406497155531504728980:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-581878804883903643999691442:ℝ)+(3344313711648472639667763984:ℝ)*t+(-2418169991498135628684795030:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-581878804883903643999691442:ℝ) (3344313711648472639667763984:ℝ) (-2418169991498135628684795030:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (23386499789984151841676344:ℝ)+(36805031031838954652545152:ℝ)*t+(-1049510770061353429922567576:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (23386499789984151841676344:ℝ) (36805031031838954652545152:ℝ) (-1049510770061353429922567576:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-77587697097040443510327287:ℝ)+(778127017457622204026116482:ℝ)*t+(-946698658164740743912666943:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-77587697097040443510327287:ℝ) (778127017457622204026116482:ℝ) (-946698658164740743912666943:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-413177206003280913745003921:ℝ)+(2230826567746904513646856404:ℝ)*t+(-1568467345370828164166327773:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-413177206003280913745003921:ℝ) (2230826567746904513646856404:ℝ) (-1568467345370828164166327773:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-413177206003280913745003921:ℝ)+(2230826567746904513646856404:ℝ)*t+(-1568467345370828164166327773:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-413177206003280913745003921:ℝ) (2230826567746904513646856404:ℝ) (-1568467345370828164166327773:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (99153256495840548836031829:ℝ)+(100022666712152986422421032:ℝ)*t+(-1125277526767209826916923061:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (99153256495840548836031829:ℝ) (100022666712152986422421032:ℝ) (-1125277526767209826916923061:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-25850099747804760109451600:ℝ)+(644483806298598128785254300:ℝ)*t+(-998436255513976427313542630:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-25850099747804760109451600:ℝ) (644483806298598128785254300:ℝ) (-998436255513976427313542630:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-833353807036948077610309576:ℝ)+(2256004003790434635866710714:ℝ)*t+(-1148290744337161000301022118:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-833353807036948077610309576:ℝ) (2256004003790434635866710714:ℝ) (-1148290744337161000301022118:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1140107726814100287139203940:ℝ)+(2440802992455351523718397538:ℝ)*t+(-841536824560008790772127754:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1140107726814100287139203940:ℝ) (2440802992455351523718397538:ℝ) (-841536824560008790772127754:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (100834680443992853785687147:ℝ)+(382820358435033536922173520:ℝ)*t+(-1126958950715362131866578379:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (100834680443992853785687147:ℝ) (382820358435033536922173520:ℝ) (-1126958950715362131866578379:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-192388807857399693603933896:ℝ)+(958063164235243488930021270:ℝ)*t+(-833735462413969584476957336:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-192388807857399693603933896:ℝ) (958063164235243488930021270:ℝ) (-833735462413969584476957336:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_29 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-192388807857399693603933896:ℝ)+(958063164235243488930021270:ℝ)*t+(-833735462413969584476957336:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-192388807857399693603933896:ℝ) (958063164235243488930021270:ℝ) (-833735462413969584476957336:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_30 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-707837199625562497107728912:ℝ)+(1090507633660028212744348986:ℝ)*t+(-318287070645806780973162320:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-707837199625562497107728912:ℝ) (1090507633660028212744348986:ℝ) (-318287070645806780973162320:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_31 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (32191681694329467331728877:ℝ)+(389550128979755716134566592:ℝ)*t+(-1058315951965698745412620109:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (32191681694329467331728877:ℝ) (389550128979755716134566592:ℝ) (-1058315951965698745412620109:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_32 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-179964947591251774074213688:ℝ)+(1956869444553879501405327386:ℝ)*t+(-1801679603782857303837118006:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-179964947591251774074213688:ℝ) (1956869444553879501405327386:ℝ) (-1801679603782857303837118006:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_33 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-182224996110486862077007325:ℝ)+(1100051991360377562545370342:ℝ)*t+(-843899274160882416003883907:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-182224996110486862077007325:ℝ) (1100051991360377562545370342:ℝ) (-843899274160882416003883907:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A307001AngularRows
end

section
namespace Late768A307001Charts
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def hand_0 : Nat → Nat
 | 0 => 0
 | 1 => 0
 | 2 => 0
 | 3 => 0
 | 4 => 0
 | 5 => 0
 | 6 => 0
 | 7 => 0
 | 8 => 0
 | 9 => 0
 | 10 => 0
 | 11 => 0
 | 12 => 0
 | 13 => 0
 | 14 => 0
 | 15 => 0
 | 16 => 0
 | 17 => 0
 | 18 => 0
 | 19 => 1
 | 20 => 1
 | 21 => 1
 | 22 => 1
 | 23 => 1
 | 24 => 1
 | 25 => 1
 | 26 => 1
 | 27 => 1
 | 28 => 1
 | 29 => 1
 | 30 => 1
 | 31 => 1
 | 32 => 1
 | 33 => 1
 | _ => 99
def quarter_0 : Nat → Nat
 | 0 => 0
 | 1 => 0
 | 2 => 0
 | 3 => 0
 | 4 => 0
 | 5 => 1
 | 6 => 1
 | 7 => 1
 | 8 => 1
 | 9 => 2
 | 10 => 2
 | 11 => 3
 | 12 => 3
 | 13 => 3
 | 14 => 3
 | 15 => 3
 | 16 => 3
 | 17 => 3
 | 18 => 3
 | 19 => 0
 | 20 => 0
 | 21 => 0
 | 22 => 0
 | 23 => 1
 | 24 => 1
 | 25 => 1
 | 26 => 1
 | 27 => 2
 | 28 => 2
 | 29 => 2
 | 30 => 2
 | 31 => 3
 | 32 => 3
 | 33 => 3
 | _ => 99
def poly_0 (j : Nat) (t : ℝ) : ℝ :=
 match j with
 | 0 => (74401720192595328982908751:ℝ)+(-427131869612654939457606798:ℝ)*t+(-1100525990463964607063799983:ℝ)*t^2
 | 1 => (16752547330633439420987143:ℝ)+(178853750006452894194810978:ℝ)*t+(-1042876817602002717501878375:ℝ)*t^2
 | 2 => (-125711084294261728527613337:ℝ)+(850468292187575551198263444:ℝ)*t+(-900413185977107549553277895:ℝ)*t^2
 | 3 => (-135786376472742072556899101:ℝ)+(891462528577153552530453546:ℝ)*t+(-888499978789039114866095129:ℝ)*t^2
 | 4 => (-573699696905013767264237521:ℝ)+(2369849838936815781723012324:ℝ)*t+(-1407944854469095310647094173:ℝ)*t^2
 | 5 => (86246034229899440937874729:ℝ)+(269080663830256781142194796:ℝ)*t+(-1112370304501268719018765961:ℝ)*t^2
 | 6 => (-75401547473024718051593636:ℝ)+(773215695581586056183424336:ℝ)*t+(-948884807788756469371400594:ℝ)*t^2
 | 7 => (-545883465890571448322389542:ℝ)+(1917593991911725958816051430:ℝ)*t+(-1435761085483537629588942152:ℝ)*t^2
 | 8 => (-1239086959944099969461884254:ℝ)+(2366146014326687404930716822:ℝ)*t+(-742557591430009108449447440:ℝ)*t^2
 | 9 => (68315718647948696717892715:ℝ)+(549801724520789450202830556:ℝ)*t+(-1094439988919317974798783947:ℝ)*t^2
 | 10 => (-261995263025797358839614110:ℝ)+(1037966217793502262697286358:ℝ)*t+(-764129007245571919241277122:ℝ)*t^2
 | 11 => (5920973761066492308197563:ℝ)+(-502133744219774560401663012:ℝ)*t+(-1032045244032435770389088795:ℝ)*t^2
 | 12 => (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2
 | 13 => (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2
 | 14 => (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2
 | 15 => (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2
 | 16 => (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2
 | 17 => (-323832144876953546406602714:ℝ)+(2163057198347471668916425542:ℝ)*t+(-1657812406497155531504728980:ℝ)*t^2
 | 18 => (-581878804883903643999691442:ℝ)+(3344313711648472639667763984:ℝ)*t+(-2418169991498135628684795030:ℝ)*t^2
 | 19 => (23386499789984151841676344:ℝ)+(36805031031838954652545152:ℝ)*t+(-1049510770061353429922567576:ℝ)*t^2
 | 20 => (-77587697097040443510327287:ℝ)+(778127017457622204026116482:ℝ)*t+(-946698658164740743912666943:ℝ)*t^2
 | 21 => (-413177206003280913745003921:ℝ)+(2230826567746904513646856404:ℝ)*t+(-1568467345370828164166327773:ℝ)*t^2
 | 22 => (-413177206003280913745003921:ℝ)+(2230826567746904513646856404:ℝ)*t+(-1568467345370828164166327773:ℝ)*t^2
 | 23 => (99153256495840548836031829:ℝ)+(100022666712152986422421032:ℝ)*t+(-1125277526767209826916923061:ℝ)*t^2
 | 24 => (-25850099747804760109451600:ℝ)+(644483806298598128785254300:ℝ)*t+(-998436255513976427313542630:ℝ)*t^2
 | 25 => (-833353807036948077610309576:ℝ)+(2256004003790434635866710714:ℝ)*t+(-1148290744337161000301022118:ℝ)*t^2
 | 26 => (-1140107726814100287139203940:ℝ)+(2440802992455351523718397538:ℝ)*t+(-841536824560008790772127754:ℝ)*t^2
 | 27 => (100834680443992853785687147:ℝ)+(382820358435033536922173520:ℝ)*t+(-1126958950715362131866578379:ℝ)*t^2
 | 28 => (-192388807857399693603933896:ℝ)+(958063164235243488930021270:ℝ)*t+(-833735462413969584476957336:ℝ)*t^2
 | 29 => (-192388807857399693603933896:ℝ)+(958063164235243488930021270:ℝ)*t+(-833735462413969584476957336:ℝ)*t^2
 | 30 => (-707837199625562497107728912:ℝ)+(1090507633660028212744348986:ℝ)*t+(-318287070645806780973162320:ℝ)*t^2
 | 31 => (32191681694329467331728877:ℝ)+(389550128979755716134566592:ℝ)*t+(-1058315951965698745412620109:ℝ)*t^2
 | 32 => (-179964947591251774074213688:ℝ)+(1956869444553879501405327386:ℝ)*t+(-1801679603782857303837118006:ℝ)*t^2
 | 33 => (-182224996110486862077007325:ℝ)+(1100051991360377562545370342:ℝ)*t+(-843899274160882416003883907:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (74401720192595328982908751:ℝ)+(-427131869612654939457606798:ℝ)*t+(-1100525990463964607063799983:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (16752547330633439420987143:ℝ)+(178853750006452894194810978:ℝ)*t+(-1042876817602002717501878375:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A307001AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-125711084294261728527613337:ℝ)+(850468292187575551198263444:ℝ)*t+(-900413185977107549553277895:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-135786376472742072556899101:ℝ)+(891462528577153552530453546:ℝ)*t+(-888499978789039114866095129:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A307001AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-573699696905013767264237521:ℝ)+(2369849838936815781723012324:ℝ)*t+(-1407944854469095310647094173:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A307001AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (86246034229899440937874729:ℝ)+(269080663830256781142194796:ℝ)*t+(-1112370304501268719018765961:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-75401547473024718051593636:ℝ)+(773215695581586056183424336:ℝ)*t+(-948884807788756469371400594:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A307001AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-545883465890571448322389542:ℝ)+(1917593991911725958816051430:ℝ)*t+(-1435761085483537629588942152:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-1239086959944099969461884254:ℝ)+(2366146014326687404930716822:ℝ)*t+(-742557591430009108449447440:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (68315718647948696717892715:ℝ)+(549801724520789450202830556:ℝ)*t+(-1094439988919317974798783947:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-261995263025797358839614110:ℝ)+(1037966217793502262697286358:ℝ)*t+(-764129007245571919241277122:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/128
  ·
    have bad := hs 11 (by decide) (by decide)
    change (5920973761066492308197563:ℝ)+(-502133744219774560401663012:ℝ)*t+(-1032045244032435770389088795:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/64
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A307001AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/32
      ·
        have bad := hs 13 (by decide) (by decide)
        change (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_13 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/16
        ·
          have bad := hs 14 (by decide) (by decide)
          change (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A307001AngularRows.row_0_14 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/8
          ·
            have bad := hs 15 (by decide) (by decide)
            change (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A307001AngularRows.row_0_15 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (1:ℝ)/4
            ·
              have bad := hs 16 (by decide) (by decide)
              change (-201776592899685064409891:ℝ)+(537163981891067336520596892:ℝ)*t+(-1025922493678469593016481341:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A307001AngularRows.row_0_16 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (1:ℝ)/2
              ·
                have bad := hs 17 (by decide) (by decide)
                change (-323832144876953546406602714:ℝ)+(2163057198347471668916425542:ℝ)*t+(-1657812406497155531504728980:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A307001AngularRows.row_0_17 t (by linarith) (by linarith)
                linarith
              ·
                have bad := hs 18 (by decide) (by decide)
                change (-581878804883903643999691442:ℝ)+(3344313711648472639667763984:ℝ)*t+(-2418169991498135628684795030:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A307001AngularRows.row_0_18 t (by linarith) (by linarith)
                linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 19 (by decide) (by decide)
    change (23386499789984151841676344:ℝ)+(36805031031838954652545152:ℝ)*t+(-1049510770061353429922567576:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_19 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 20 (by decide) (by decide)
      change (-77587697097040443510327287:ℝ)+(778127017457622204026116482:ℝ)*t+(-946698658164740743912666943:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A307001AngularRows.row_0_20 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-413177206003280913745003921:ℝ)+(2230826567746904513646856404:ℝ)*t+(-1568467345370828164166327773:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 22 (by decide) (by decide)
        change (-413177206003280913745003921:ℝ)+(2230826567746904513646856404:ℝ)*t+(-1568467345370828164166327773:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_22 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 23 (by decide) (by decide)
    change (99153256495840548836031829:ℝ)+(100022666712152986422421032:ℝ)*t+(-1125277526767209826916923061:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_23 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 24 (by decide) (by decide)
      change (-25850099747804760109451600:ℝ)+(644483806298598128785254300:ℝ)*t+(-998436255513976427313542630:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A307001AngularRows.row_0_24 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-833353807036948077610309576:ℝ)+(2256004003790434635866710714:ℝ)*t+(-1148290744337161000301022118:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 26 (by decide) (by decide)
        change (-1140107726814100287139203940:ℝ)+(2440802992455351523718397538:ℝ)*t+(-841536824560008790772127754:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_26 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 27 (by decide) (by decide)
    change (100834680443992853785687147:ℝ)+(382820358435033536922173520:ℝ)*t+(-1126958950715362131866578379:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_27 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-192388807857399693603933896:ℝ)+(958063164235243488930021270:ℝ)*t+(-833735462413969584476957336:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A307001AngularRows.row_0_28 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 29 (by decide) (by decide)
        change (-192388807857399693603933896:ℝ)+(958063164235243488930021270:ℝ)*t+(-833735462413969584476957336:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_29 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 30 (by decide) (by decide)
        change (-707837199625562497107728912:ℝ)+(1090507633660028212744348986:ℝ)*t+(-318287070645806780973162320:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A307001AngularRows.row_0_30 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 31 (by decide) (by decide)
    change (32191681694329467331728877:ℝ)+(389550128979755716134566592:ℝ)*t+(-1058315951965698745412620109:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A307001AngularRows.row_0_31 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 32 (by decide) (by decide)
      change (-179964947591251774074213688:ℝ)+(1956869444553879501405327386:ℝ)*t+(-1801679603782857303837118006:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A307001AngularRows.row_0_32 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 33 (by decide) (by decide)
      change (-182224996110486862077007325:ℝ)+(1100051991360377562545370342:ℝ)*t+(-843899274160882416003883907:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A307001AngularRows.row_0_33 t (by linarith) (by linarith)
      linarith
theorem terminal_0 (hand quarter : Nat) (t : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = hand → quarter_0 j = quarter → poly_0 j t ≤ 0) : False := by
  interval_cases hand <;> interval_cases quarter
  case «0».«0» => exact chart_0_0_0 t ht0 ht1 hs
  case «0».«1» => exact chart_0_0_1 t ht0 ht1 hs
  case «0».«2» => exact chart_0_0_2 t ht0 ht1 hs
  case «0».«3» => exact chart_0_0_3 t ht0 ht1 hs
  case «1».«0» => exact chart_0_1_0 t ht0 ht1 hs
  case «1».«1» => exact chart_0_1_1 t ht0 ht1 hs
  case «1».«2» => exact chart_0_1_2 t ht0 ht1 hs
  case «1».«3» => exact chart_0_1_3 t ht0 ht1 hs
#print axioms terminal_0
end Late768A307001Charts
end

section
namespace Late768A307001Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1506509:ℝ)+(-1640151:ℝ)*(-2531385:ℝ))+2*t*(-(-1119300:ℝ)*(-2531385:ℝ)+(-1640151:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(2323265:ℝ)+(-7071397:ℝ)*(-1619156:ℝ))+2*t*(-(3890953:ℝ)*(-1619156:ℝ)+(-7071397:ℝ)*(2323265:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(-880095:ℝ)+(8201778:ℝ)*(1836895:ℝ))+2*t*(-(476209:ℝ)*(1836895:ℝ)+(8201778:ℝ)*(-880095:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 1 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1506509:ℝ)+(-1640151:ℝ)*(-2531385:ℝ))+2*t*(-(-1119300:ℝ)*(-2531385:ℝ)+(-1640151:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(89255:ℝ)+(-7071397:ℝ)*(-2374877:ℝ))+2*t*(-(3890953:ℝ)*(-2374877:ℝ)+(-7071397:ℝ)*(89255:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(342930:ℝ)+(8201778:ℝ)*(1514090:ℝ))+2*t*(-(476209:ℝ)*(1514090:ℝ)+(8201778:ℝ)*(342930:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 2 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1506509:ℝ)+(-1640151:ℝ)*(-2531385:ℝ))+2*t*(-(-1119300:ℝ)*(-2531385:ℝ)+(-1640151:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-1163425:ℝ)+(-7071397:ℝ)*(-2527714:ℝ))+2*t*(-(3890953:ℝ)*(-2527714:ℝ)+(-7071397:ℝ)*(-1163425:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2467707:ℝ)+(8201778:ℝ)*(447488:ℝ))+2*t*(-(476209:ℝ)*(447488:ℝ)+(8201778:ℝ)*(2467707:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 3 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1506509:ℝ)+(-1640151:ℝ)*(-2531385:ℝ))+2*t*(-(-1119300:ℝ)*(-2531385:ℝ)+(-1640151:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1506509:ℝ)+(-8711548:ℝ)*(-2531385:ℝ))+2*t*(-(2771653:ℝ)*(-2531385:ℝ)+(-8711548:ℝ)*(-1506509:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28264437526611:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2467707:ℝ)+(8201778:ℝ)*(447488:ℝ))+2*t*(-(476209:ℝ)*(447488:ℝ)+(8201778:ℝ)*(2467707:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 4 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1198025:ℝ)+(-1288451:ℝ)*(1882341:ℝ))+2*t*(-(-2771653:ℝ)*(1882341:ℝ)+(-1288451:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-1506509:ℝ)+(-7071397:ℝ)*(-2531385:ℝ))+2*t*(-(3890953:ℝ)*(-2531385:ℝ)+(-7071397:ℝ)*(-1506509:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2467707:ℝ)+(8201778:ℝ)*(447488:ℝ))+2*t*(-(476209:ℝ)*(447488:ℝ)+(8201778:ℝ)*(2467707:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 5 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1882341:ℝ)+(-1640151:ℝ)*(-1198025:ℝ))+2*t*(-(-1119300:ℝ)*(-1198025:ℝ)+(-1640151:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(2531385:ℝ)+(-7071397:ℝ)*(-1506509:ℝ))+2*t*(-(3890953:ℝ)*(-1506509:ℝ)+(-7071397:ℝ)*(2531385:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1619156:ℝ)+(8201778:ℝ)*(2323265:ℝ))+2*t*(-(476209:ℝ)*(2323265:ℝ)+(8201778:ℝ)*(1619156:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 6 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1882341:ℝ)+(-1640151:ℝ)*(-1198025:ℝ))+2*t*(-(-1119300:ℝ)*(-1198025:ℝ)+(-1640151:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1882341:ℝ)+(-8711548:ℝ)*(-1198025:ℝ))+2*t*(-(2771653:ℝ)*(-1198025:ℝ)+(-8711548:ℝ)*(-1882341:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28264437526611:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1619156:ℝ)+(8201778:ℝ)*(2323265:ℝ))+2*t*(-(476209:ℝ)*(2323265:ℝ)+(8201778:ℝ)*(1619156:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 7 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-447488:ℝ)+(-1288451:ℝ)*(2467707:ℝ))+2*t*(-(-2771653:ℝ)*(2467707:ℝ)+(-1288451:ℝ)*(-447488:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-1882341:ℝ)+(-7071397:ℝ)*(-1198025:ℝ))+2*t*(-(3890953:ℝ)*(-1198025:ℝ)+(-7071397:ℝ)*(-1882341:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1619156:ℝ)+(8201778:ℝ)*(2323265:ℝ))+2*t*(-(476209:ℝ)*(2323265:ℝ)+(8201778:ℝ)*(1619156:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 8 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-447488:ℝ)+(-1288451:ℝ)*(2467707:ℝ))+2*t*(-(-2771653:ℝ)*(2467707:ℝ)+(-1288451:ℝ)*(-447488:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-1882341:ℝ)+(-7071397:ℝ)*(-1198025:ℝ))+2*t*(-(3890953:ℝ)*(-1198025:ℝ)+(-7071397:ℝ)*(-1882341:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2527714:ℝ)+(8201778:ℝ)*(-1163425:ℝ))+2*t*(-(476209:ℝ)*(-1163425:ℝ)+(8201778:ℝ)*(2527714:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 9 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-2467707:ℝ)+(-1640151:ℝ)*(-447488:ℝ))+2*t*(-(-1119300:ℝ)*(-447488:ℝ)+(-1640151:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(1198025:ℝ)+(-7071397:ℝ)*(-1882341:ℝ))+2*t*(-(3890953:ℝ)*(-1882341:ℝ)+(-7071397:ℝ)*(1198025:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1506509:ℝ)+(8201778:ℝ)*(2531385:ℝ))+2*t*(-(476209:ℝ)*(2531385:ℝ)+(8201778:ℝ)*(1506509:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 10 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-2323265:ℝ)+(-1640151:ℝ)*(1619156:ℝ))+2*t*(-(-1119300:ℝ)*(1619156:ℝ)+(-1640151:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(-447488:ℝ))+2*t*(-(3890953:ℝ)*(-447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1506509:ℝ)+(8201778:ℝ)*(2531385:ℝ))+2*t*(-(476209:ℝ)*(2531385:ℝ)+(8201778:ℝ)*(1506509:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 11 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1619156:ℝ)+(-1640151:ℝ)*(-2323265:ℝ))+2*t*(-(-1119300:ℝ)*(-2323265:ℝ)+(-1640151:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+2*t*(-(3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(447488:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(-2531385:ℝ)+(8201778:ℝ)*(1506509:ℝ))+2*t*(-(476209:ℝ)*(1506509:ℝ)+(8201778:ℝ)*(-2531385:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 12 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1619156:ℝ)+(-1640151:ℝ)*(-2323265:ℝ))+2*t*(-(-1119300:ℝ)*(-2323265:ℝ)+(-1640151:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+2*t*(-(3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(447488:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+2*t*(-(476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 13 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1619156:ℝ)+(-1640151:ℝ)*(-2323265:ℝ))+2*t*(-(-1119300:ℝ)*(-2323265:ℝ)+(-1640151:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+2*t*(-(3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(447488:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+2*t*(-(476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 14 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1619156:ℝ)+(-1640151:ℝ)*(-2323265:ℝ))+2*t*(-(-1119300:ℝ)*(-2323265:ℝ)+(-1640151:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+2*t*(-(3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(447488:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+2*t*(-(476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 15 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1619156:ℝ)+(-1640151:ℝ)*(-2323265:ℝ))+2*t*(-(-1119300:ℝ)*(-2323265:ℝ)+(-1640151:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+2*t*(-(3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(447488:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+2*t*(-(476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 16 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1619156:ℝ)+(-1640151:ℝ)*(-2323265:ℝ))+2*t*(-(-1119300:ℝ)*(-2323265:ℝ)+(-1640151:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+2*t*(-(3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(447488:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+2*t*(-(476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 17 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-2531385:ℝ)+(-1288451:ℝ)*(1506509:ℝ))+2*t*(-(-2771653:ℝ)*(1506509:ℝ)+(-1288451:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-1619156:ℝ)+(-7071397:ℝ)*(-2323265:ℝ))+2*t*(-(3890953:ℝ)*(-2323265:ℝ)+(-7071397:ℝ)*(-1619156:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+2*t*(-(476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 18 => ((1:ℝ)*((1-t^2)*((-3890953:ℝ)*(-2531385:ℝ)+(-2928602:ℝ)*(1506509:ℝ))+2*t*(-(-3890953:ℝ)*(1506509:ℝ)+(-2928602:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3890953:ℝ)*tx+(-2928602:ℝ)*ty)) ≤ (22667941417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-1619156:ℝ)+(-7071397:ℝ)*(-2323265:ℝ))+2*t*(-(3890953:ℝ)*(-2323265:ℝ)+(-7071397:ℝ)*(-1619156:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+2*t*(-(476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 19 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1198025:ℝ)+(-1640151:ℝ)*(-1882341:ℝ))+2*t*(-(-1119300:ℝ)*(-1882341:ℝ)+(-1640151:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(342930:ℝ)+(-7071397:ℝ)*(-1514090:ℝ))+2*t*(-(3890953:ℝ)*(-1514090:ℝ)+(-7071397:ℝ)*(342930:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(89255:ℝ)+(8201778:ℝ)*(2374877:ℝ))+2*t*(-(476209:ℝ)*(2374877:ℝ)+(8201778:ℝ)*(89255:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 20 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1198025:ℝ)+(-1640151:ℝ)*(-1882341:ℝ))+2*t*(-(-1119300:ℝ)*(-1882341:ℝ)+(-1640151:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1198025:ℝ)+(-8711548:ℝ)*(-1882341:ℝ))+2*t*(-(2771653:ℝ)*(-1882341:ℝ)+(-8711548:ℝ)*(-1198025:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28264437526611:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2323265:ℝ)+(8201778:ℝ)*(1619156:ℝ))+2*t*(-(476209:ℝ)*(1619156:ℝ)+(8201778:ℝ)*(2323265:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 21 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1506509:ℝ)+(-1288451:ℝ)*(2531385:ℝ))+2*t*(-(-2771653:ℝ)*(2531385:ℝ)+(-1288451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-1198025:ℝ)+(-7071397:ℝ)*(-1882341:ℝ))+2*t*(-(3890953:ℝ)*(-1882341:ℝ)+(-7071397:ℝ)*(-1198025:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2323265:ℝ)+(8201778:ℝ)*(1619156:ℝ))+2*t*(-(476209:ℝ)*(1619156:ℝ)+(8201778:ℝ)*(2323265:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 22 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1506509:ℝ)+(-1288451:ℝ)*(2531385:ℝ))+2*t*(-(-2771653:ℝ)*(2531385:ℝ)+(-1288451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-1198025:ℝ)+(-7071397:ℝ)*(-1882341:ℝ))+2*t*(-(3890953:ℝ)*(-1882341:ℝ)+(-7071397:ℝ)*(-1198025:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2323265:ℝ)+(8201778:ℝ)*(1619156:ℝ))+2*t*(-(476209:ℝ)*(1619156:ℝ)+(8201778:ℝ)*(2323265:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 23 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-2531385:ℝ)+(-1640151:ℝ)*(-1506509:ℝ))+2*t*(-(-1119300:ℝ)*(-1506509:ℝ)+(-1640151:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(1882341:ℝ)+(-7071397:ℝ)*(-1198025:ℝ))+2*t*(-(3890953:ℝ)*(-1198025:ℝ)+(-7071397:ℝ)*(1882341:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(447488:ℝ)+(8201778:ℝ)*(2467707:ℝ))+2*t*(-(476209:ℝ)*(2467707:ℝ)+(8201778:ℝ)*(447488:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 24 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-2531385:ℝ)+(-1640151:ℝ)*(-1506509:ℝ))+2*t*(-(-1119300:ℝ)*(-1506509:ℝ)+(-1640151:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-2531385:ℝ)+(-8711548:ℝ)*(-1506509:ℝ))+2*t*(-(2771653:ℝ)*(-1506509:ℝ)+(-8711548:ℝ)*(-2531385:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28264437526611:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(447488:ℝ)+(8201778:ℝ)*(2467707:ℝ))+2*t*(-(476209:ℝ)*(2467707:ℝ)+(8201778:ℝ)*(447488:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 25 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1619156:ℝ)+(-1288451:ℝ)*(2323265:ℝ))+2*t*(-(-2771653:ℝ)*(2323265:ℝ)+(-1288451:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-2531385:ℝ)+(-7071397:ℝ)*(-1506509:ℝ))+2*t*(-(3890953:ℝ)*(-1506509:ℝ)+(-7071397:ℝ)*(-2531385:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1514090:ℝ)+(8201778:ℝ)*(342930:ℝ))+2*t*(-(476209:ℝ)*(342930:ℝ)+(8201778:ℝ)*(1514090:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 26 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1619156:ℝ)+(-1288451:ℝ)*(2323265:ℝ))+2*t*(-(-2771653:ℝ)*(2323265:ℝ)+(-1288451:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-2531385:ℝ)+(-7071397:ℝ)*(-1506509:ℝ))+2*t*(-(3890953:ℝ)*(-1506509:ℝ)+(-7071397:ℝ)*(-2531385:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(-1198025:ℝ))+2*t*(-(476209:ℝ)*(-1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 27 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-2323265:ℝ)+(-1640151:ℝ)*(-1619156:ℝ))+2*t*(-(-1119300:ℝ)*(-1619156:ℝ)+(-1640151:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(1506509:ℝ)+(-7071397:ℝ)*(-2531385:ℝ))+2*t*(-(3890953:ℝ)*(-2531385:ℝ)+(-7071397:ℝ)*(1506509:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+2*t*(-(476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 28 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-2467707:ℝ)+(-1640151:ℝ)*(447488:ℝ))+2*t*(-(-1119300:ℝ)*(447488:ℝ)+(-1640151:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-2323265:ℝ)+(-7071397:ℝ)*(-1619156:ℝ))+2*t*(-(3890953:ℝ)*(-1619156:ℝ)+(-7071397:ℝ)*(-2323265:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+2*t*(-(476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 29 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-2467707:ℝ)+(-1640151:ℝ)*(447488:ℝ))+2*t*(-(-1119300:ℝ)*(447488:ℝ)+(-1640151:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-2323265:ℝ)+(-7071397:ℝ)*(-1619156:ℝ))+2*t*(-(3890953:ℝ)*(-1619156:ℝ)+(-7071397:ℝ)*(-2323265:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1198025:ℝ)+(8201778:ℝ)*(1882341:ℝ))+2*t*(-(476209:ℝ)*(1882341:ℝ)+(8201778:ℝ)*(1198025:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 30 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-2467707:ℝ)+(-1640151:ℝ)*(447488:ℝ))+2*t*(-(-1119300:ℝ)*(447488:ℝ)+(-1640151:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-2323265:ℝ)+(-7071397:ℝ)*(-1619156:ℝ))+2*t*(-(3890953:ℝ)*(-1619156:ℝ)+(-7071397:ℝ)*(-2323265:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(1506509:ℝ)+(8201778:ℝ)*(-2531385:ℝ))+2*t*(-(476209:ℝ)*(-2531385:ℝ)+(8201778:ℝ)*(1506509:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 31 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-447488:ℝ)+(-1640151:ℝ)*(-2467707:ℝ))+2*t*(-(-1119300:ℝ)*(-2467707:ℝ)+(-1640151:ℝ)*(-447488:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(1619156:ℝ)+(-7071397:ℝ)*(-2323265:ℝ))+2*t*(-(3890953:ℝ)*(-2323265:ℝ)+(-7071397:ℝ)*(1619156:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2531385:ℝ)+(8201778:ℝ)*(1506509:ℝ))+2*t*(-(476209:ℝ)*(1506509:ℝ)+(8201778:ℝ)*(2531385:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 32 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1882341:ℝ)+(-1288451:ℝ)*(1198025:ℝ))+2*t*(-(-2771653:ℝ)*(1198025:ℝ)+(-1288451:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13967675182261:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+2*t*(-(3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(-447488:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2531385:ℝ)+(8201778:ℝ)*(1506509:ℝ))+2*t*(-(476209:ℝ)*(1506509:ℝ)+(8201778:ℝ)*(2531385:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | 33 => ((1:ℝ)*((1-t^2)*((-1119300:ℝ)*(-1882341:ℝ)+(-1640151:ℝ)*(1198025:ℝ))+2*t*(-(-1119300:ℝ)*(1198025:ℝ)+(-1640151:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1119300:ℝ)*tx+(-1640151:ℝ)*ty)) ≤ (8809676417564:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3890953:ℝ)*(-447488:ℝ)+(-7071397:ℝ)*(-2467707:ℝ))+2*t*(-(3890953:ℝ)*(-2467707:ℝ)+(-7071397:ℝ)*(-447488:ℝ))+(1+t^2)*((3890953:ℝ)*tx+(-7071397:ℝ)*ty)) ≤ (19564171291308:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((476209:ℝ)*(2531385:ℝ)+(8201778:ℝ)*(1506509:ℝ))+2*t*(-(476209:ℝ)*(1506509:ℝ)+(8201778:ℝ)*(2531385:ℝ))+(1+t^2)*((476209:ℝ)*tx+(8201778:ℝ)*ty)) ≤ (2653168679680:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A307001Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A307001Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A307001Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1163425:ℝ) (-2527714:ℝ) (2467707:ℝ) (447488:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A307001Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26881000160566:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (2771653:ℝ) (-8711548:ℝ) (476209:ℝ) (8201778:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8809676417564:ℝ) (28264437526611:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A307001Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A307001Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A307001Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26881000160566:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (2771653:ℝ) (-8711548:ℝ) (476209:ℝ) (8201778:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (8809676417564:ℝ) (28264437526611:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A307001Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A307001Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A307001Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A307001Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A307001Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (-2531385:ℝ) (1506509:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A307001Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A307001Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A307001Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A307001Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A307001Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A307001Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A307001Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (30518106084616:ℝ) (38909526109047:ℝ) (-3890953:ℝ) (-2928602:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (22667941417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A307001Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A307001Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26881000160566:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (2771653:ℝ) (-8711548:ℝ) (476209:ℝ) (8201778:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (8809676417564:ℝ) (28264437526611:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A307001Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A307001Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A307001Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A307001Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26881000160566:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (2771653:ℝ) (-8711548:ℝ) (476209:ℝ) (8201778:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (8809676417564:ℝ) (28264437526611:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A307001Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A307001Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A307001Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A307001Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_29 (t tx ty : ℝ) (h : support_0 29 t tx ty) : Late768A307001Charts.poly_0 29 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_30 (t tx ty : ℝ) (h : support_0 30 t tx ty) : Late768A307001Charts.poly_0 30 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_31 (t tx ty : ℝ) (h : support_0 31 t tx ty) : Late768A307001Charts.poly_0 31 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_32 (t tx ty : ℝ) (h : support_0 32 t tx ty) : Late768A307001Charts.poly_0 32 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (22118910636775:ℝ) (24612760993044:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (13967675182261:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_33 (t tx ty : ℝ) (h : support_0 33 t tx ty) : Late768A307001Charts.poly_0 33 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35280195608407:ℝ) (8399195447841:ℝ) (14296765116003:ℝ) (-1119300:ℝ) (-1640151:ℝ) (3890953:ℝ) (-7071397:ℝ) (476209:ℝ) (8201778:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (8809676417564:ℝ) (19564171291308:ℝ) (2653168679680:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A307001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
#print axioms row_0_0
end Late768A307001Raw
end

section
namespace Late768A307001CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2771653:ℝ)*x+(-1288451:ℝ)*y ≤ (13967675182261:ℝ)/1
def cap_1 (x y : ℝ) : Prop := (-3890953:ℝ)*x+(-2928602:ℝ)*y ≤ (22667941417564:ℝ)/1
def cap_2 (x y : ℝ) : Prop := (-1119300:ℝ)*x+(-1640151:ℝ)*y ≤ (8809676417564:ℝ)/1
def cap_3 (x y : ℝ) : Prop := (2771653:ℝ)*x+(-8711548:ℝ)*y ≤ (28264437526611:ℝ)/1
def cap_4 (x y : ℝ) : Prop := (3890953:ℝ)*x+(-7071397:ℝ)*y ≤ (19564171291308:ℝ)/1
def cap_5 (x y : ℝ) : Prop := (476209:ℝ)*x+(8201778:ℝ)*y ≤ (2653168679680:ℝ)/1
def cap (j : Nat) (x y : ℝ) : Prop :=
 match j with
 | 0 => cap_0 x y
 | 1 => cap_1 x y
 | 2 => cap_2 x y
 | 3 => cap_3 x y
 | 4 => cap_4 x y
 | 5 => cap_5 x y
 | _ => True
def xx (h k i : Nat) (t tx : ℝ) : ℝ := let p := coord h k i; ((1-t^2)*(p.1:ℝ)-2*t*(p.2:ℝ))/(1+t^2)+tx
def yy (h k i : Nat) (t ty : ℝ) : ℝ := let p := coord h k i; (2*t*(p.1:ℝ)+(1-t^2)*(p.2:ℝ))/(1+t^2)+ty
def caps (ids : List Nat) (h k : Nat) (t tx ty : ℝ) : Prop := ∀ c ∈ ids, ∀ i : Fin 10, cap c (xx h k i t tx) (yy h k i t ty)
def ids_0 : List Nat := [0, 1, 2, 3, 4, 5]
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A307001Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A307001Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A307001Raw.support_0 2 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A307001Raw.support_0 3 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A307001Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A307001Raw.support_0 5 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A307001Raw.support_0 6 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A307001Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A307001Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A307001Raw.support_0 9 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A307001Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A307001Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A307001Raw.support_0 12 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A307001Raw.support_0 13 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A307001Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A307001Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A307001Raw.support_0 16 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A307001Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A307001Raw.support_0 18 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A307001Raw.support_0 19 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A307001Raw.support_0 20 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A307001Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A307001Raw.support_0 22 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A307001Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A307001Raw.support_0 24 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A307001Raw.support_0 25 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A307001Raw.support_0 26 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A307001Raw.support_0 27 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A307001Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_29 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A307001Raw.support_0 29 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_30 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A307001Raw.support_0 30 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_31 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A307001Raw.support_0 31 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_32 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A307001Raw.support_0 32 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
theorem row_0_33 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A307001Raw.support_0 33 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A307001Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      first | exact aux | linarith only [aux] | nlinarith [aux]
end
end Late768A307001CapRows
end

section
namespace Late768A307001Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A307001CapRows
set_option maxHeartbeats 0
theorem position_x (h k i : Nat) (t : ℝ) (b : ℂ) :
 xx h k i t (10000000*b.re) = 10000000*(unitParam t * (chartComplex h k i / 10000000) + b).re := by
  have hn : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  simp only [xx,chartComplex,unitParam,Complex.add_re,Complex.mul_re,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  norm_num
  field_simp
  ring
theorem position_y (h k i : Nat) (t : ℝ) (b : ℂ) :
 yy h k i t (10000000*b.im) = 10000000*(unitParam t * (chartComplex h k i / 10000000) + b).im := by
  have hn : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  simp only [yy,chartComplex,unitParam,Complex.add_im,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  norm_num
  field_simp
  ring
end Late768A307001Position
end

section
namespace Late768A307001Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A307001CapRows Late768A307001Position
noncomputable def containerCaps (ids : List Nat) (H : Set ℂ) : Prop :=
 ∀ c ∈ ids, ∀ z ∈ H, cap c (10000000*z.re) (10000000*z.im)
theorem caps_from_container (ids : List Nat) (H : Set ℂ) (g : ℂ ≃ᵢ ℂ)
 (h : Fin 2) (k : Fin 4) (t : ℝ) (b : ℂ)
 (hc : Convex ℝ H) (hv : ∀ z ∈ wormVertices, g z ∈ H)
 (hcap : containerCaps ids H)
 (hg : ∀ z, g z = unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) z) + b) :
 caps ids h k t (10000000*(unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b).re)
 (10000000*(unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b).im) := by
  intro c cid i
  have hvtx := in_convex_container g H hc hv i
  have ht := hcap c cid (g (FifthGridPlaced.point i)) hvtx
  rw [hg,placed_point_chart] at ht
  rw [position_x,position_y]
  exact ht
end Late768A307001Container

end

section
namespace Late768A307001Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A307001Charts.hand_0 j = hand → Late768A307001Charts.quarter_0 j = quarter → Late768A307001Raw.support_0 j t tx ty) : False := by
  apply Late768A307001Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 34 := by
    by_contra hn
    have hout : Late768A307001Charts.hand_0 j = 99 := by
      unfold Late768A307001Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A307001Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A307001Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A307001Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A307001Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A307001Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A307001Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A307001Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A307001Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A307001Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A307001Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A307001Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A307001Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A307001Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A307001Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A307001Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A307001Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A307001Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A307001Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A307001Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A307001Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A307001Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A307001Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A307001Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A307001Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A307001Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A307001Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A307001Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A307001Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A307001Raw.row_0_28 t tx ty (hs 28 hj hk)
  case «29» => exact Late768A307001Raw.row_0_29 t tx ty (hs 29 hj hk)
  case «30» => exact Late768A307001Raw.row_0_30 t tx ty (hs 30 hj hk)
  case «31» => exact Late768A307001Raw.row_0_31 t tx ty (hs 31 hj hk)
  case «32» => exact Late768A307001Raw.row_0_32 t tx ty (hs 32 hj hk)
  case «33» => exact Late768A307001Raw.row_0_33 t tx ty (hs 33 hj hk)
end Late768A307001Terminal
end

section
namespace Late768A307001Exclusion
open FifthStrict FifthStrict.CircleChart Late768A307001CapRows Late768A307001Container
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem no_pose (H : Set ℂ) (g : ℂ ≃ᵢ ℂ) (hc : Convex ℝ H) (hv : ∀ z ∈ wormVertices, g z ∈ H) (hcap : containerCaps ids_0 H) : False := by
  obtain ⟨hand,k,t,b,t0,t1,hg⟩ := all_rigid_motions g
  let h : Fin 2 := ⟨if hand then 1 else 0,by cases hand <;> decide⟩
  have hh : (decide (h.val=1)) = hand := by cases hand <;> simp [h]
  have hg' : ∀ z, g z = unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) z) + b := by simpa [hh] using hg
  let B := unitParam t * (FifthStrict.CircleChart.turn k * FifthStrict.CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b
  have caph : caps ids_0 h k t (10000000*B.re) (10000000*B.im) := by
    simpa [B] using caps_from_container ids_0 H g h k t b hc hv hcap hg'
  apply Late768A307001Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A307001Charts.hand_0 j) (Late768A307001Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 34 := by
    by_contra hn
    have hout : Late768A307001Charts.hand_0 j = 99 := by
      unfold Late768A307001Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «29» => exact row_0_29 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «30» => exact row_0_30 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «31» => exact row_0_31 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «32» => exact row_0_32 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
  case «33» => exact row_0_33 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A307001Charts.hand_0,Late768A307001Charts.quarter_0] using hrow)
end Late768A307001Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A307001CapRows Late768A307001Container
open scoped ENNReal
namespace FifthLate768A307001
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A307001Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans (by norm_num [FifthLate768A307001Caps.budget,U4,U4Q])
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [cap,cap_0,div_one] using FifthLate768A307001Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_1,div_one] using FifthLate768A307001Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_2,div_one] using FifthLate768A307001Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_3,div_one] using FifthLate768A307001Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_4,div_one] using FifthLate768A307001Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_5,div_one] using FifthLate768A307001Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A307001
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A307001
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A307001Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A307001
end
