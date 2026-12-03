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
namespace FifthLate768A309007
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30640, 4, 0], SHA256 709a956f5284db6e9fdbef102bb9424d04bb46702281fe8d80fc43353eb5d210
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-15202332714839303/72057594037927936), (-3707759870452877/18014398509481984), (-28202226148386571/72057594037927936), (-3512177665228299/9007199254740992)⟩, ⟨(2320800712436093/36028797018963968), (620894324594739/9007199254740992), (924768489788465/36028797018963968), (31621886254075/1125899906842624)⟩, ⟨(-31328840892718513/72057594037927936), (-15497400486800017/36028797018963968), (993571058413193/18014398509481984), (4143650978270827/72057594037927936)⟩, ⟨(-28803923059939135/72057594037927936), (-28511499512362975/72057594037927936), (3786788708939987/72057594037927936), (1967826153955817/36028797018963968)⟩, ⟨(-6758192059982073/18014398509481984), (-6685213576874785/18014398509481984), (-20166746100231275/72057594037927936), (-10009232409755737/36028797018963968)⟩, ⟨(-1526473553348267/36028797018963968), (-2760582436857557/72057594037927936), (-21537374635150503/72057594037927936), (-10694770117701929/36028797018963968)⟩, ⟨(179556995556615/9007199254740992), (1728311103748559/72057594037927936), (2057849118571733/72057594037927936), (1103579796840027/36028797018963968)⟩, ⟨(-17442796132716969/36028797018963968), (-34608147640313453/72057594037927936), (-664276937941839/18014398509481984), (-153627271465081/4503599627370496)⟩, ⟨(12239490842815731/36028797018963968), (24770432754930775/72057594037927936), (-3076665247935679/36028797018963968), (-1492156778053545/18014398509481984)⟩, ⟨(28079741581568575/72057594037927936), (7089296551672265/18014398509481984), (307834307991709/36028797018963968), (407370012154739/36028797018963968)⟩, ⟨(-31298838813675653/72057594037927936), (-7751846936094085/18014398509481984), (2063129692378151/36028797018963968), (538870346051685/9007199254740992)⟩]
def points : Fin 6 → PQ := ![((-1/2), (0)), ((-3711039/10000000), (-69453/250000)), ((-260157/1250000), (-1941837/5000000)), ((4999999/10000000), (0)), ((1948423/5000000), (85441/10000000)), ((-4305853/10000000), (285201/5000000))]
def triangles : Fin 6 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,6,2⟩, ⟨0,6,2⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,11⟩, ⟨0,1,11⟩, ⟨0,11,3⟩, ⟨0,1,11⟩], ![⟨0,11,12⟩, ⟨0,1,4⟩, ⟨0,1,12⟩, ⟨0,1,4⟩]]
def cert (j : Fin 6) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A309007
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A309007
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7434660120913795,-7334798065236749),(-14361341137461124,-14073110761309414),(-8962642101687140,-8818526913611285),(-3399621081786091,-3128784976958787),(-957752576667237,-884615150790641)]
def sourceAngles : Fin 3 → Angle := ![Late768FastAngles.a4,Late768FastAngles.a6,Late768FastAngles.a1]
theorem angleChecks : ∀ i, AngleCheck sourceBox (sourceAngles i) i := by
  intro i
  fin_cases i
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t4⟩ <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t6⟩ <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t1⟩ <;> decide +kernel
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
end FifthLate768A309007
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309007 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309007Caps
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
theorem core0_val1 : core0 1 = (⟨(-3711039/10000000),(-69453/250000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-3711039/10000000),(-69453/250000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-260157/1250000),(-1941837/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-260157/1250000),(-1941837/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(1948423/5000000),(85441/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((1948423/5000000),(85441/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(-4305853/10000000),(285201/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((-4305853/10000000),(285201/5000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A309007Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309007 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309007Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309007Cap00_u_eq : (core0 0-core0 1) = plane ((-1288961/10000000),(69453/250000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309007Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A309007Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309007Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (69453/500000) := by
  rw [Late768A309007Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A309007Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (69453/500000) := by
  rw [Late768A309007Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A309007Cap00_scale (x : ℂ) : (-2778120:ℝ)*(10000000*x.re)+(-1288961:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A309007Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309007Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 0]
private theorem Late768A309007Cap00_cond : FanConditions Late768A309007Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A309007Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A309007Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A309007Cap00_area_val : shoelace Late768A309007Cap00_chain = (11952333231929/50000000000000) := by
  norm_num [shoelace,Late768A309007Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A309007Cap00_in_half : ∀ p ∈ Late768A309007Cap00_chain, cross (core0 0-core0 1) p ≤ (69453/500000) := by
  intro p hp; simp only [Late768A309007Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309007Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2778120:ℝ)*(10000000*x.re)+(-1288961:ℝ)*(10000000*x.im) ≤ (13969073012284) := by
  let K := convexHull ℝ {x | x ∈ Late768A309007Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309007Cap00_chain at hp
    simp only [Late768A309007Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309007Cap00_chain Late768A309007Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A309007Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309007Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap00_chain])
  have g := CapGeometry.straight_cap Late768A309007Cap00_dir Late768A309007Cap00_base_a Late768A309007Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A309007Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((11952333231929/50000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309007Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A309007Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309007 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309007Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309007Cap01_u_eq : (core0 0-core0 2) = plane ((-364843/1250000),(1941837/5000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309007Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A309007Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309007Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (1941837/10000000) := by
  rw [Late768A309007Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A309007Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (1941837/10000000) := by
  rw [Late768A309007Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A309007Cap01_scale (x : ℂ) : (-3883674:ℝ)*(10000000*x.re)+(-2918744:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A309007Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309007Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 0]
private theorem Late768A309007Cap01_cond : FanConditions Late768A309007Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A309007Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A309007Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A309007Cap01_area_val : shoelace Late768A309007Cap01_chain = (894132323383/4000000000000) := by
  norm_num [shoelace,Late768A309007Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A309007Cap01_in_half : ∀ p ∈ Late768A309007Cap01_chain, cross (core0 0-core0 2) p ≤ (1941837/10000000) := by
  intro p hp; simp only [Late768A309007Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309007Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3883674:ℝ)*(10000000*x.re)+(-2918744:ℝ)*(10000000*x.im) ≤ (22599559770850) := by
  let K := convexHull ℝ {x | x ∈ Late768A309007Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309007Cap01_chain at hp
    simp only [Late768A309007Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309007Cap01_chain Late768A309007Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A309007Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309007Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap01_chain])
  have g := CapGeometry.straight_cap Late768A309007Cap01_dir Late768A309007Cap01_base_a Late768A309007Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A309007Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((894132323383/4000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309007Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A309007Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309007 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309007Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309007Cap02_u_eq : (core0 1-core0 2) = plane ((-1629783/10000000),(552777/5000000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309007Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A309007Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309007Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (4315243379283/50000000000000) := by
  rw [Late768A309007Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A309007Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (4315243379283/50000000000000) := by
  rw [Late768A309007Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A309007Cap02_scale (x : ℂ) : (-1105554:ℝ)*(10000000*x.re)+(-1629783:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A309007Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309007Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 0,core0 1]
private theorem Late768A309007Cap02_cond : FanConditions Late768A309007Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A309007Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A309007Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A309007Cap02_area_val : shoelace Late768A309007Cap02_chain = (11952333231929/50000000000000) := by
  norm_num [shoelace,Late768A309007Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A309007Cap02_in_half : ∀ p ∈ Late768A309007Cap02_chain, cross (core0 1-core0 2) p ≤ (4315243379283/50000000000000) := by
  intro p hp; simp only [Late768A309007Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309007Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1105554:ℝ)*(10000000*x.re)+(-1629783:ℝ)*(10000000*x.im) ≤ (8708959770850) := by
  let K := convexHull ℝ {x | x ∈ Late768A309007Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309007Cap02_chain at hp
    simp only [Late768A309007Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309007Cap02_chain Late768A309007Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A309007Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309007Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap02_chain])
  have g := CapGeometry.straight_cap Late768A309007Cap02_dir Late768A309007Cap02_base_a Late768A309007Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A309007Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((11952333231929/50000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309007Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A309007Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309007 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309007Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309007Cap03_u_eq : (core0 1-core0 3) = plane ((-4355519/5000000),(-69453/250000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309007Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A309007Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309007Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (347264930547/2500000000000) := by
  rw [Late768A309007Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A309007Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (347264930547/2500000000000) := by
  rw [Late768A309007Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A309007Cap03_scale (x : ℂ) : (2778120:ℝ)*(10000000*x.re)+(-8711038:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A309007Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309007Cap03_chain := [core0 3,core0 4,core0 5,core0 0,core0 1]
private theorem Late768A309007Cap03_cond : FanConditions Late768A309007Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A309007Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A309007Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A309007Cap03_area_val : shoelace Late768A309007Cap03_chain = (2103192329669/12500000000000) := by
  norm_num [shoelace,Late768A309007Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A309007Cap03_in_half : ∀ p ∈ Late768A309007Cap03_chain, cross (core0 1-core0 3) p ≤ (347264930547/2500000000000) := by
  intro p hp; simp only [Late768A309007Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309007Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (2778120:ℝ)*(10000000*x.re)+(-8711038:ℝ)*(10000000*x.im) ≤ (28127325887176) := by
  let K := convexHull ℝ {x | x ∈ Late768A309007Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309007Cap03_chain at hp
    simp only [Late768A309007Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309007Cap03_chain Late768A309007Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A309007Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309007Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap03_chain])
  have g := CapGeometry.straight_cap Late768A309007Cap03_dir Late768A309007Cap03_base_a Late768A309007Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A309007Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((2103192329669/12500000000000):ℝ)) flo budget_pos upper
  rw [Late768A309007Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A309007Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309007 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309007Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309007Cap04_u_eq : (core0 2-core0 3) = plane ((-1416251/2000000),(-1941837/5000000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309007Cap04_dir : (core0 2-core0 3) ≠ 0 := by
  rw [Late768A309007Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309007Cap04_base_a : cross (core0 2-core0 3) (core0 3) = (9709183058163/50000000000000) := by
  rw [Late768A309007Cap04_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A309007Cap04_base_b : cross (core0 2-core0 3) (core0 2) = (9709183058163/50000000000000) := by
  rw [Late768A309007Cap04_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A309007Cap04_scale (x : ℂ) : (3883674:ℝ)*(10000000*x.re)+(-7081255:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [Late768A309007Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309007Cap04_chain := [core0 3,core0 4,core0 5,core0 0,core0 1,core0 2]
private theorem Late768A309007Cap04_cond : FanConditions Late768A309007Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A309007Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A309007Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A309007Cap04_area_val : shoelace Late768A309007Cap04_chain = (11952333231929/50000000000000) := by
  norm_num [shoelace,Late768A309007Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A309007Cap04_in_half : ∀ p ∈ Late768A309007Cap04_chain, cross (core0 2-core0 3) p ≤ (9709183058163/50000000000000) := by
  intro p hp; simp only [Late768A309007Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309007Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3883674:ℝ)*(10000000*x.re)+(-7081255:ℝ)*(10000000*x.im) ≤ (19496839128610) := by
  let K := convexHull ℝ {x | x ∈ Late768A309007Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309007Cap04_chain at hp
    simp only [Late768A309007Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309007Cap04_chain Late768A309007Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A309007Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309007Cap04_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap04_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap04_chain])
  have g := CapGeometry.straight_cap Late768A309007Cap04_dir Late768A309007Cap04_base_a Late768A309007Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A309007Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((11952333231929/50000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309007Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A309007Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309007 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309007Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309007Cap05_u_eq : (core0 4-core0 5) = plane ((8202699/10000000),(-484961/10000000)) := by
  rw [core0_val4,core0_val5]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309007Cap05_dir : (core0 4-core0 5) ≠ 0 := by
  rw [Late768A309007Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309007Cap05_base_a : cross (core0 4-core0 5) (core0 5) = (518133027653/20000000000000) := by
  rw [Late768A309007Cap05_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A309007Cap05_base_b : cross (core0 4-core0 5) (core0 4) = (518133027653/20000000000000) := by
  rw [Late768A309007Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A309007Cap05_scale (x : ℂ) : (484961:ℝ)*(10000000*x.re)+(8202699:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 4-core0 5) x := by
  rw [Late768A309007Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309007Cap05_chain := [core0 5,core0 0,core0 1,core0 2,core0 3,core0 4]
private theorem Late768A309007Cap05_cond : FanConditions Late768A309007Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A309007Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A309007Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A309007Cap05_area_val : shoelace Late768A309007Cap05_chain = (11952333231929/50000000000000) := by
  norm_num [shoelace,Late768A309007Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A309007Cap05_in_half : ∀ p ∈ Late768A309007Cap05_chain, cross (core0 4-core0 5) p ≤ (518133027653/20000000000000) := by
  intro p hp; simp only [Late768A309007Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309007Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (484961:ℝ)*(10000000*x.re)+(8202699:ℝ)*(10000000*x.im) ≤ (2669138150549) := by
  let K := convexHull ℝ {x | x ∈ Late768A309007Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309007Cap05_chain at hp
    simp only [Late768A309007Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309007Cap05_chain Late768A309007Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A309007Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309007Cap05_area_val] at flo
  have memA : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap05_chain])
  have memB : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309007Cap05_chain])
  have g := CapGeometry.straight_cap Late768A309007Cap05_dir Late768A309007Cap05_base_a Late768A309007Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A309007Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((11952333231929/50000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309007Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A309007Caps
end

section
namespace Late768A309007OuterData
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
-- source cell 270, route 8951-0-8, SHA256 709a956f5284db6e9fdbef102bb9424d04bb46702281fe8d80fc43353eb5d210, outer precision 32
def data_0_0 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 8708959770850, 19496839128610, 2669138150549, 1, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 8708959770850, 19496839128610, 2669138150549, 1, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -1506509, -2531385, -1163425, -2527714, 2467707, 447488, 8708959770850, 19496839128610, 2669138150549, 1, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-1105554, -1629783, 2778120, -8711038, 484961, 8202699, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8708959770850, 28127325887176, 2669138150549, 1, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 13969073012284, 19496839128610, 2669138150549, 1, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 8708959770850, 19496839128610, 2669138150549, 1, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-1105554, -1629783, 2778120, -8711038, 484961, 8202699, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 8708959770850, 28127325887176, 2669138150549, 1, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 13969073012284, 19496839128610, 2669138150549, 1, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 13969073012284, 19496839128610, 2669138150549, 1, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 8708959770850, 19496839128610, 2669138150549, 1, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 8708959770850, 19496839128610, 2669138150549, 1, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8708959770850, 19496839128610, 2669138150549, 1, 0, 4⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 13969073012284, 19496839128610, 2669138150549, 1, 1, 4⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-3883674, -2918744, 3883674, -7081255, 484961, 8202699, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 22599559770850, 19496839128610, 2669138150549, 1, 1, 2⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 8708959770850, 19496839128610, 2669138150549, 1, 0, 8⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1105554, -1629783, 2778120, -8711038, 484961, 8202699, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 8708959770850, 28127325887176, 2669138150549, 1, 1, 8⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13969073012284, 19496839128610, 2669138150549, 1, 1, 4⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13969073012284, 19496839128610, 2669138150549, 1, 1, 2⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 8708959770850, 19496839128610, 2669138150549, 1, 0, 4⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1105554, -1629783, 2778120, -8711038, 484961, 8202699, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 8708959770850, 28127325887176, 2669138150549, 1, 1, 4⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 13969073012284, 19496839128610, 2669138150549, 1, 2, 4⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 13969073012284, 19496839128610, 2669138150549, 1, 3, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 8708959770850, 19496839128610, 2669138150549, 1, 0, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8708959770850, 19496839128610, 2669138150549, 1, 2, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8708959770850, 19496839128610, 2669138150549, 1, 6, 8⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8708959770850, 19496839128610, 2669138150549, 1, 7, 8⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 8708959770850, 19496839128610, 2669138150549, 1, 0, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 484961, 8202699, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 13969073012284, 19496839128610, 2669138150549, 1, 1, 4⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 484961, 8202699, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 8708959770850, 19496839128610, 2669138150549, 1, 1, 2⟩
theorem row_0_28 : valid data_0_28 = true := by decide +kernel
theorem cover_0_0_0 : contiguous [(0, 2), (2, 3), (3, 4), (4, 8), (8, 16)] 0 16 = true := by decide +kernel
theorem cover_0_0_1 : contiguous [(0, 1), (1, 2), (2, 3), (3, 4)] 0 4 = true := by decide +kernel
theorem cover_0_0_2 : contiguous [(0, 1), (1, 2)] 0 2 = true := by decide +kernel
theorem cover_0_0_3 : contiguous [(0, 1), (1, 2), (2, 4)] 0 4 = true := by decide +kernel
theorem cover_0_1_0 : contiguous [(0, 1), (1, 2), (2, 4), (4, 8)] 0 8 = true := by decide +kernel
theorem cover_0_1_1 : contiguous [(0, 1), (1, 2), (2, 3), (3, 4)] 0 4 = true := by decide +kernel
theorem cover_0_1_2 : contiguous [(0, 4), (4, 6), (6, 7), (7, 8)] 0 8 = true := by decide +kernel
theorem cover_0_1_3 : contiguous [(0, 1), (1, 2), (2, 4)] 0 4 = true := by decide +kernel
#print axioms row_0_0
#print axioms cover_0_0_0
end Late768A309007OuterData
end

section
namespace FifthLate768A309007AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (74732817369747401567185843:ℝ)+(-422144386816935887847063912:ℝ)*t+(-1087800133320173598444763979:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (74732817369747401567185843:ℝ) (-422144386816935887847063912:ℝ) (-1087800133320173598444763979:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (18118639973166888205052848:ℝ)+(176868836378405045482141272:ℝ)*t+(-1031185955923593085082630984:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (18118639973166888205052848:ℝ) (176868836378405045482141272:ℝ) (-1031185955923593085082630984:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-122476936821630130584139319:ℝ)+(841732316080980961851481260:ℝ)*t+(-890590379128796066293438817:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-122476936821630130584139319:ℝ) (841732316080980961851481260:ℝ) (-890590379128796066293438817:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-132642152730322078868822060:ℝ)+(882191292886485779979606744:ℝ)*t+(-879125941193588534725791332:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-132642152730322078868822060:ℝ) (882191292886485779979606744:ℝ) (-879125941193588534725791332:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-571397527411096578086537284:ℝ)+(2375094767322791547036688020:ℝ)*t+(-1410517263111618023138026276:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-571397527411096578086537284:ℝ) (2375094767322791547036688020:ℝ) (-1410517263111618023138026276:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (86439377532506174572336408:ℝ)+(267316359739797128224465788:ℝ)*t+(-1099506693482932371449914544:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (86439377532506174572336408:ℝ) (267316359739797128224465788:ℝ) (-1099506693482932371449914544:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-72893845172297375597395772:ℝ)+(764943301708277341184075112:ℝ)*t+(-938874248751613237997217620:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-72893845172297375597395772:ℝ) (764943301708277341184075112:ℝ) (-938874248751613237997217620:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-543659853667491775483357074:ℝ)+(1921583261208361455842284498:ℝ)*t+(-1438254936855222825741206486:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-543659853667491775483357074:ℝ) (1921583261208361455842284498:ℝ) (-1438254936855222825741206486:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1238597309461292672178035682:ℝ)+(2372880433347793804027875394:ℝ)*t+(-743317481061421929046527878:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1238597309461292672178035682:ℝ) (2372880433347793804027875394:ℝ) (-743317481061421929046527878:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (68670715185486038581891957:ℝ)+(544683324762006393889497036:ℝ)*t+(-1081738031135912235459470093:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (68670715185486038581891957:ℝ) (544683324762006393889497036:ℝ) (-1081738031135912235459470093:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-257792900431234286523075152:ℝ)+(1026839390100965403675304524:ℝ)*t+(-755274415519191910354502984:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-257792900431234286523075152:ℝ) (1026839390100965403675304524:ℝ) (-755274415519191910354502984:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (1365500666207934121389634:ℝ)+(531938878186604730404894520:ℝ)*t+(-1014432816616634130998967770:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (1365500666207934121389634:ℝ) (531938878186604730404894520:ℝ) (-1014432816616634130998967770:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-321009447629848618273189556:ℝ)+(2167279203872656256549481302:ℝ)*t+(-1660905342892865982951374004:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-321009447629848618273189556:ℝ) (2167279203872656256549481302:ℝ) (-1660905342892865982951374004:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-576466410306729016233099152:ℝ)+(3336002036558542826789767700:ℝ)*t+(-2412976954608698909348339736:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-576466410306729016233099152:ℝ) (3336002036558542826789767700:ℝ) (-2412976954608698909348339736:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (24675317774243413745026171:ℝ)+(36198259041194288938802694:ℝ)*t+(-1037742633724669610622604307:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (24675317774243413745026171:ℝ) (36198259041194288938802694:ℝ) (-1037742633724669610622604307:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-75056620496149624270456580:ℝ)+(769812463286454321720860232:ℝ)*t+(-936711473427760989324156812:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-75056620496149624270456580:ℝ) (769812463286454321720860232:ℝ) (-936711473427760989324156812:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-410534614367022960495463264:ℝ)+(2235343141687022162469300732:ℝ)*t+(-1571380176155691640729100296:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-410534614367022960495463264:ℝ) (2235343141687022162469300732:ℝ) (-1571380176155691640729100296:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-410534614367022960495463264:ℝ)+(2235343141687022162469300732:ℝ)*t+(-1571380176155691640729100296:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-410534614367022960495463264:ℝ) (2235343141687022162469300732:ℝ) (-1571380176155691640729100296:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (99285454721815776661322008:ℝ)+(100035198397754769674599788:ℝ)*t+(-1112352770672241973538900144:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (99285454721815776661322008:ℝ) (100035198397754769674599788:ℝ) (-1112352770672241973538900144:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-23881314091961610471390452:ℝ)+(637332711938301556343709624:ℝ)*t+(-987886779831949003123222940:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-23881314091961610471390452:ℝ) (637332711938301556343709624:ℝ) (-987886779831949003123222940:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-831805462891799945193265490:ℝ)+(2261548747340874985783585270:ℝ)*t+(-1150109327630914656031298070:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-831805462891799945193265490:ℝ) (2261548747340874985783585270:ℝ) (-1150109327630914656031298070:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1139333945089055591536508366:ℝ)+(2447523564288988104832053382:ℝ)*t+(-842580845433659009688055194:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1139333945089055591536508366:ℝ) (2447523564288988104832053382:ℝ) (-842580845433659009688055194:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (100894094362399145874023641:ℝ)+(379467998527363175065872648:ℝ)*t+(-1113961410312825342751601777:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (100894094362399145874023641:ℝ) (379467998527363175065872648:ℝ) (-1113961410312825342751601777:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-188936321978859151623023456:ℝ)+(947691609402463891326252276:ℝ)*t+(-824130993971567045254554680:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-188936321978859151623023456:ℝ) (947691609402463891326252276:ℝ) (-824130993971567045254554680:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-188936321978859151623023456:ℝ)+(947691609402463891326252276:ℝ)*t+(-824130993971567045254554680:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-188936321978859151623023456:ℝ) (947691609402463891326252276:ℝ) (-824130993971567045254554680:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-699410291811818762920221656:ℝ)+(1079954816192728458759816324:ℝ)*t+(-313657024138607433957356480:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-699410291811818762920221656:ℝ) (1079954816192728458759816324:ℝ) (-313657024138607433957356480:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (33443750121151130941119094:ℝ)+(385753267673211328962865176:ℝ)*t+(-1046511066071577327818697230:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (33443750121151130941119094:ℝ) (385753267673211328962865176:ℝ) (-1046511066071577327818697230:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-176877323662461521517827214:ℝ)+(1960228834194848308115952254:ℝ)*t+(-1805037466860253079706736346:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-176877323662461521517827214:ℝ) (1960228834194848308115952254:ℝ) (-1805037466860253079706736346:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-179388117599870595674310338:ℝ)+(1088430522134075786878056198:ℝ)*t+(-833679198350555601203267798:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-179388117599870595674310338:ℝ) (1088430522134075786878056198:ℝ) (-833679198350555601203267798:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A309007AngularRows
end

section
namespace Late768A309007Charts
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
 | 14 => 1
 | 15 => 1
 | 16 => 1
 | 17 => 1
 | 18 => 1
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
 | 14 => 0
 | 15 => 0
 | 16 => 0
 | 17 => 0
 | 18 => 1
 | 19 => 1
 | 20 => 1
 | 21 => 1
 | 22 => 2
 | 23 => 2
 | 24 => 2
 | 25 => 2
 | 26 => 3
 | 27 => 3
 | 28 => 3
 | _ => 99
def poly_0 (j : Nat) (t : ℝ) : ℝ :=
 match j with
 | 0 => (74732817369747401567185843:ℝ)+(-422144386816935887847063912:ℝ)*t+(-1087800133320173598444763979:ℝ)*t^2
 | 1 => (18118639973166888205052848:ℝ)+(176868836378405045482141272:ℝ)*t+(-1031185955923593085082630984:ℝ)*t^2
 | 2 => (-122476936821630130584139319:ℝ)+(841732316080980961851481260:ℝ)*t+(-890590379128796066293438817:ℝ)*t^2
 | 3 => (-132642152730322078868822060:ℝ)+(882191292886485779979606744:ℝ)*t+(-879125941193588534725791332:ℝ)*t^2
 | 4 => (-571397527411096578086537284:ℝ)+(2375094767322791547036688020:ℝ)*t+(-1410517263111618023138026276:ℝ)*t^2
 | 5 => (86439377532506174572336408:ℝ)+(267316359739797128224465788:ℝ)*t+(-1099506693482932371449914544:ℝ)*t^2
 | 6 => (-72893845172297375597395772:ℝ)+(764943301708277341184075112:ℝ)*t+(-938874248751613237997217620:ℝ)*t^2
 | 7 => (-543659853667491775483357074:ℝ)+(1921583261208361455842284498:ℝ)*t+(-1438254936855222825741206486:ℝ)*t^2
 | 8 => (-1238597309461292672178035682:ℝ)+(2372880433347793804027875394:ℝ)*t+(-743317481061421929046527878:ℝ)*t^2
 | 9 => (68670715185486038581891957:ℝ)+(544683324762006393889497036:ℝ)*t+(-1081738031135912235459470093:ℝ)*t^2
 | 10 => (-257792900431234286523075152:ℝ)+(1026839390100965403675304524:ℝ)*t+(-755274415519191910354502984:ℝ)*t^2
 | 11 => (1365500666207934121389634:ℝ)+(531938878186604730404894520:ℝ)*t+(-1014432816616634130998967770:ℝ)*t^2
 | 12 => (-321009447629848618273189556:ℝ)+(2167279203872656256549481302:ℝ)*t+(-1660905342892865982951374004:ℝ)*t^2
 | 13 => (-576466410306729016233099152:ℝ)+(3336002036558542826789767700:ℝ)*t+(-2412976954608698909348339736:ℝ)*t^2
 | 14 => (24675317774243413745026171:ℝ)+(36198259041194288938802694:ℝ)*t+(-1037742633724669610622604307:ℝ)*t^2
 | 15 => (-75056620496149624270456580:ℝ)+(769812463286454321720860232:ℝ)*t+(-936711473427760989324156812:ℝ)*t^2
 | 16 => (-410534614367022960495463264:ℝ)+(2235343141687022162469300732:ℝ)*t+(-1571380176155691640729100296:ℝ)*t^2
 | 17 => (-410534614367022960495463264:ℝ)+(2235343141687022162469300732:ℝ)*t+(-1571380176155691640729100296:ℝ)*t^2
 | 18 => (99285454721815776661322008:ℝ)+(100035198397754769674599788:ℝ)*t+(-1112352770672241973538900144:ℝ)*t^2
 | 19 => (-23881314091961610471390452:ℝ)+(637332711938301556343709624:ℝ)*t+(-987886779831949003123222940:ℝ)*t^2
 | 20 => (-831805462891799945193265490:ℝ)+(2261548747340874985783585270:ℝ)*t+(-1150109327630914656031298070:ℝ)*t^2
 | 21 => (-1139333945089055591536508366:ℝ)+(2447523564288988104832053382:ℝ)*t+(-842580845433659009688055194:ℝ)*t^2
 | 22 => (100894094362399145874023641:ℝ)+(379467998527363175065872648:ℝ)*t+(-1113961410312825342751601777:ℝ)*t^2
 | 23 => (-188936321978859151623023456:ℝ)+(947691609402463891326252276:ℝ)*t+(-824130993971567045254554680:ℝ)*t^2
 | 24 => (-188936321978859151623023456:ℝ)+(947691609402463891326252276:ℝ)*t+(-824130993971567045254554680:ℝ)*t^2
 | 25 => (-699410291811818762920221656:ℝ)+(1079954816192728458759816324:ℝ)*t+(-313657024138607433957356480:ℝ)*t^2
 | 26 => (33443750121151130941119094:ℝ)+(385753267673211328962865176:ℝ)*t+(-1046511066071577327818697230:ℝ)*t^2
 | 27 => (-176877323662461521517827214:ℝ)+(1960228834194848308115952254:ℝ)*t+(-1805037466860253079706736346:ℝ)*t^2
 | 28 => (-179388117599870595674310338:ℝ)+(1088430522134075786878056198:ℝ)*t+(-833679198350555601203267798:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (74732817369747401567185843:ℝ)+(-422144386816935887847063912:ℝ)*t+(-1087800133320173598444763979:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (18118639973166888205052848:ℝ)+(176868836378405045482141272:ℝ)*t+(-1031185955923593085082630984:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-122476936821630130584139319:ℝ)+(841732316080980961851481260:ℝ)*t+(-890590379128796066293438817:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-132642152730322078868822060:ℝ)+(882191292886485779979606744:ℝ)*t+(-879125941193588534725791332:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A309007AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-571397527411096578086537284:ℝ)+(2375094767322791547036688020:ℝ)*t+(-1410517263111618023138026276:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A309007AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (86439377532506174572336408:ℝ)+(267316359739797128224465788:ℝ)*t+(-1099506693482932371449914544:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-72893845172297375597395772:ℝ)+(764943301708277341184075112:ℝ)*t+(-938874248751613237997217620:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-543659853667491775483357074:ℝ)+(1921583261208361455842284498:ℝ)*t+(-1438254936855222825741206486:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-1238597309461292672178035682:ℝ)+(2372880433347793804027875394:ℝ)*t+(-743317481061421929046527878:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (68670715185486038581891957:ℝ)+(544683324762006393889497036:ℝ)*t+(-1081738031135912235459470093:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-257792900431234286523075152:ℝ)+(1026839390100965403675304524:ℝ)*t+(-755274415519191910354502984:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 11 (by decide) (by decide)
    change (1365500666207934121389634:ℝ)+(531938878186604730404894520:ℝ)*t+(-1014432816616634130998967770:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-321009447629848618273189556:ℝ)+(2167279203872656256549481302:ℝ)*t+(-1660905342892865982951374004:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 13 (by decide) (by decide)
      change (-576466410306729016233099152:ℝ)+(3336002036558542826789767700:ℝ)*t+(-2412976954608698909348339736:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_13 t (by linarith) (by linarith)
      linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 14 (by decide) (by decide)
    change (24675317774243413745026171:ℝ)+(36198259041194288938802694:ℝ)*t+(-1037742633724669610622604307:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_14 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 15 (by decide) (by decide)
      change (-75056620496149624270456580:ℝ)+(769812463286454321720860232:ℝ)*t+(-936711473427760989324156812:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_15 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 16 (by decide) (by decide)
        change (-410534614367022960495463264:ℝ)+(2235343141687022162469300732:ℝ)*t+(-1571380176155691640729100296:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_16 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 17 (by decide) (by decide)
        change (-410534614367022960495463264:ℝ)+(2235343141687022162469300732:ℝ)*t+(-1571380176155691640729100296:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_17 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 18 (by decide) (by decide)
    change (99285454721815776661322008:ℝ)+(100035198397754769674599788:ℝ)*t+(-1112352770672241973538900144:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_18 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 19 (by decide) (by decide)
      change (-23881314091961610471390452:ℝ)+(637332711938301556343709624:ℝ)*t+(-987886779831949003123222940:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_19 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 20 (by decide) (by decide)
        change (-831805462891799945193265490:ℝ)+(2261548747340874985783585270:ℝ)*t+(-1150109327630914656031298070:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_20 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-1139333945089055591536508366:ℝ)+(2447523564288988104832053382:ℝ)*t+(-842580845433659009688055194:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 22 (by decide) (by decide)
    change (100894094362399145874023641:ℝ)+(379467998527363175065872648:ℝ)*t+(-1113961410312825342751601777:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_22 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 23 (by decide) (by decide)
      change (-188936321978859151623023456:ℝ)+(947691609402463891326252276:ℝ)*t+(-824130993971567045254554680:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_23 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 24 (by decide) (by decide)
        change (-188936321978859151623023456:ℝ)+(947691609402463891326252276:ℝ)*t+(-824130993971567045254554680:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_24 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-699410291811818762920221656:ℝ)+(1079954816192728458759816324:ℝ)*t+(-313657024138607433957356480:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309007AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 26 (by decide) (by decide)
    change (33443750121151130941119094:ℝ)+(385753267673211328962865176:ℝ)*t+(-1046511066071577327818697230:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309007AngularRows.row_0_26 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 27 (by decide) (by decide)
      change (-176877323662461521517827214:ℝ)+(1960228834194848308115952254:ℝ)*t+(-1805037466860253079706736346:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_27 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-179388117599870595674310338:ℝ)+(1088430522134075786878056198:ℝ)*t+(-833679198350555601203267798:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309007AngularRows.row_0_28 t (by linarith) (by linarith)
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
end Late768A309007Charts
end

section
namespace Late768A309007Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+2*t*(-(-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+2*t*(-(3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(2323265:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(-880095:ℝ)+(8202699:ℝ)*(1836895:ℝ))+2*t*(-(484961:ℝ)*(1836895:ℝ)+(8202699:ℝ)*(-880095:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 1 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+2*t*(-(-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(89255:ℝ)+(-7081255:ℝ)*(-2374877:ℝ))+2*t*(-(3883674:ℝ)*(-2374877:ℝ)+(-7081255:ℝ)*(89255:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(342930:ℝ)+(8202699:ℝ)*(1514090:ℝ))+2*t*(-(484961:ℝ)*(1514090:ℝ)+(8202699:ℝ)*(342930:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 2 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+2*t*(-(-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1163425:ℝ)+(-7081255:ℝ)*(-2527714:ℝ))+2*t*(-(3883674:ℝ)*(-2527714:ℝ)+(-7081255:ℝ)*(-1163425:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2467707:ℝ)+(8202699:ℝ)*(447488:ℝ))+2*t*(-(484961:ℝ)*(447488:ℝ)+(8202699:ℝ)*(2467707:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 3 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+2*t*(-(-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1506509:ℝ)+(-8711038:ℝ)*(-2531385:ℝ))+2*t*(-(2778120:ℝ)*(-2531385:ℝ)+(-8711038:ℝ)*(-1506509:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28127325887176:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2467707:ℝ)+(8202699:ℝ)*(447488:ℝ))+2*t*(-(484961:ℝ)*(447488:ℝ)+(8202699:ℝ)*(2467707:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 4 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1198025:ℝ)+(-1288961:ℝ)*(1882341:ℝ))+2*t*(-(-2778120:ℝ)*(1882341:ℝ)+(-1288961:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1506509:ℝ)+(-7081255:ℝ)*(-2531385:ℝ))+2*t*(-(3883674:ℝ)*(-2531385:ℝ)+(-7081255:ℝ)*(-1506509:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2467707:ℝ)+(8202699:ℝ)*(447488:ℝ))+2*t*(-(484961:ℝ)*(447488:ℝ)+(8202699:ℝ)*(2467707:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 5 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(-1198025:ℝ))+2*t*(-(-1105554:ℝ)*(-1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(2531385:ℝ)+(-7081255:ℝ)*(-1506509:ℝ))+2*t*(-(3883674:ℝ)*(-1506509:ℝ)+(-7081255:ℝ)*(2531385:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1619156:ℝ)+(8202699:ℝ)*(2323265:ℝ))+2*t*(-(484961:ℝ)*(2323265:ℝ)+(8202699:ℝ)*(1619156:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 6 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(-1198025:ℝ))+2*t*(-(-1105554:ℝ)*(-1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1882341:ℝ)+(-8711038:ℝ)*(-1198025:ℝ))+2*t*(-(2778120:ℝ)*(-1198025:ℝ)+(-8711038:ℝ)*(-1882341:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28127325887176:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1619156:ℝ)+(8202699:ℝ)*(2323265:ℝ))+2*t*(-(484961:ℝ)*(2323265:ℝ)+(8202699:ℝ)*(1619156:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 7 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-447488:ℝ)+(-1288961:ℝ)*(2467707:ℝ))+2*t*(-(-2778120:ℝ)*(2467707:ℝ)+(-1288961:ℝ)*(-447488:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+2*t*(-(3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1619156:ℝ)+(8202699:ℝ)*(2323265:ℝ))+2*t*(-(484961:ℝ)*(2323265:ℝ)+(8202699:ℝ)*(1619156:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 8 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-447488:ℝ)+(-1288961:ℝ)*(2467707:ℝ))+2*t*(-(-2778120:ℝ)*(2467707:ℝ)+(-1288961:ℝ)*(-447488:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+2*t*(-(3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2527714:ℝ)+(8202699:ℝ)*(-1163425:ℝ))+2*t*(-(484961:ℝ)*(-1163425:ℝ)+(8202699:ℝ)*(2527714:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 9 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(-447488:ℝ))+2*t*(-(-1105554:ℝ)*(-447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+2*t*(-(3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(1198025:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1506509:ℝ)+(8202699:ℝ)*(2531385:ℝ))+2*t*(-(484961:ℝ)*(2531385:ℝ)+(8202699:ℝ)*(1506509:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 10 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2323265:ℝ)+(-1629783:ℝ)*(1619156:ℝ))+2*t*(-(-1105554:ℝ)*(1619156:ℝ)+(-1629783:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2467707:ℝ)+(-7081255:ℝ)*(-447488:ℝ))+2*t*(-(3883674:ℝ)*(-447488:ℝ)+(-7081255:ℝ)*(-2467707:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1506509:ℝ)+(8202699:ℝ)*(2531385:ℝ))+2*t*(-(484961:ℝ)*(2531385:ℝ)+(8202699:ℝ)*(1506509:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 11 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1619156:ℝ)+(-1629783:ℝ)*(-2323265:ℝ))+2*t*(-(-1105554:ℝ)*(-2323265:ℝ)+(-1629783:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(447488:ℝ)+(-7081255:ℝ)*(-2467707:ℝ))+2*t*(-(3883674:ℝ)*(-2467707:ℝ)+(-7081255:ℝ)*(447488:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1882341:ℝ)+(8202699:ℝ)*(1198025:ℝ))+2*t*(-(484961:ℝ)*(1198025:ℝ)+(8202699:ℝ)*(1882341:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 12 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-2531385:ℝ)+(-1288961:ℝ)*(1506509:ℝ))+2*t*(-(-2778120:ℝ)*(1506509:ℝ)+(-1288961:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+2*t*(-(3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1882341:ℝ)+(8202699:ℝ)*(1198025:ℝ))+2*t*(-(484961:ℝ)*(1198025:ℝ)+(8202699:ℝ)*(1882341:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 13 => ((1:ℝ)*((1-t^2)*((-3883674:ℝ)*(-2531385:ℝ)+(-2918744:ℝ)*(1506509:ℝ))+2*t*(-(-3883674:ℝ)*(1506509:ℝ)+(-2918744:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3883674:ℝ)*tx+(-2918744:ℝ)*ty)) ≤ (22599559770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+2*t*(-(3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1882341:ℝ)+(8202699:ℝ)*(1198025:ℝ))+2*t*(-(484961:ℝ)*(1198025:ℝ)+(8202699:ℝ)*(1882341:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 14 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+2*t*(-(-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(342930:ℝ)+(-7081255:ℝ)*(-1514090:ℝ))+2*t*(-(3883674:ℝ)*(-1514090:ℝ)+(-7081255:ℝ)*(342930:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(89255:ℝ)+(8202699:ℝ)*(2374877:ℝ))+2*t*(-(484961:ℝ)*(2374877:ℝ)+(8202699:ℝ)*(89255:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 15 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+2*t*(-(-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1198025:ℝ)+(-8711038:ℝ)*(-1882341:ℝ))+2*t*(-(2778120:ℝ)*(-1882341:ℝ)+(-8711038:ℝ)*(-1198025:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28127325887176:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2323265:ℝ)+(8202699:ℝ)*(1619156:ℝ))+2*t*(-(484961:ℝ)*(1619156:ℝ)+(8202699:ℝ)*(2323265:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 16 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1506509:ℝ)+(-1288961:ℝ)*(2531385:ℝ))+2*t*(-(-2778120:ℝ)*(2531385:ℝ)+(-1288961:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+2*t*(-(3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2323265:ℝ)+(8202699:ℝ)*(1619156:ℝ))+2*t*(-(484961:ℝ)*(1619156:ℝ)+(8202699:ℝ)*(2323265:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 17 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1506509:ℝ)+(-1288961:ℝ)*(2531385:ℝ))+2*t*(-(-2778120:ℝ)*(2531385:ℝ)+(-1288961:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+2*t*(-(3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2323265:ℝ)+(8202699:ℝ)*(1619156:ℝ))+2*t*(-(484961:ℝ)*(1619156:ℝ)+(8202699:ℝ)*(2323265:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 18 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+2*t*(-(-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+2*t*(-(3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(1882341:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(447488:ℝ)+(8202699:ℝ)*(2467707:ℝ))+2*t*(-(484961:ℝ)*(2467707:ℝ)+(8202699:ℝ)*(447488:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 19 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+2*t*(-(-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-2531385:ℝ)+(-8711038:ℝ)*(-1506509:ℝ))+2*t*(-(2778120:ℝ)*(-1506509:ℝ)+(-8711038:ℝ)*(-2531385:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28127325887176:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(447488:ℝ)+(8202699:ℝ)*(2467707:ℝ))+2*t*(-(484961:ℝ)*(2467707:ℝ)+(8202699:ℝ)*(447488:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 20 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1619156:ℝ)+(-1288961:ℝ)*(2323265:ℝ))+2*t*(-(-2778120:ℝ)*(2323265:ℝ)+(-1288961:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2531385:ℝ)+(-7081255:ℝ)*(-1506509:ℝ))+2*t*(-(3883674:ℝ)*(-1506509:ℝ)+(-7081255:ℝ)*(-2531385:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1514090:ℝ)+(8202699:ℝ)*(342930:ℝ))+2*t*(-(484961:ℝ)*(342930:ℝ)+(8202699:ℝ)*(1514090:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 21 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1619156:ℝ)+(-1288961:ℝ)*(2323265:ℝ))+2*t*(-(-2778120:ℝ)*(2323265:ℝ)+(-1288961:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2531385:ℝ)+(-7081255:ℝ)*(-1506509:ℝ))+2*t*(-(3883674:ℝ)*(-1506509:ℝ)+(-7081255:ℝ)*(-2531385:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1882341:ℝ)+(8202699:ℝ)*(-1198025:ℝ))+2*t*(-(484961:ℝ)*(-1198025:ℝ)+(8202699:ℝ)*(1882341:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 22 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2323265:ℝ)+(-1629783:ℝ)*(-1619156:ℝ))+2*t*(-(-1105554:ℝ)*(-1619156:ℝ)+(-1629783:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(1506509:ℝ)+(-7081255:ℝ)*(-2531385:ℝ))+2*t*(-(3883674:ℝ)*(-2531385:ℝ)+(-7081255:ℝ)*(1506509:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1198025:ℝ)+(8202699:ℝ)*(1882341:ℝ))+2*t*(-(484961:ℝ)*(1882341:ℝ)+(8202699:ℝ)*(1198025:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 23 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(447488:ℝ))+2*t*(-(-1105554:ℝ)*(447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+2*t*(-(3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1198025:ℝ)+(8202699:ℝ)*(1882341:ℝ))+2*t*(-(484961:ℝ)*(1882341:ℝ)+(8202699:ℝ)*(1198025:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 24 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(447488:ℝ))+2*t*(-(-1105554:ℝ)*(447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+2*t*(-(3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1198025:ℝ)+(8202699:ℝ)*(1882341:ℝ))+2*t*(-(484961:ℝ)*(1882341:ℝ)+(8202699:ℝ)*(1198025:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 25 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(447488:ℝ))+2*t*(-(-1105554:ℝ)*(447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+2*t*(-(3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(1506509:ℝ)+(8202699:ℝ)*(-2531385:ℝ))+2*t*(-(484961:ℝ)*(-2531385:ℝ)+(8202699:ℝ)*(1506509:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 26 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+2*t*(-(-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(-447488:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+2*t*(-(3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(1619156:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2531385:ℝ)+(8202699:ℝ)*(1506509:ℝ))+2*t*(-(484961:ℝ)*(1506509:ℝ)+(8202699:ℝ)*(2531385:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 27 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1882341:ℝ)+(-1288961:ℝ)*(1198025:ℝ))+2*t*(-(-2778120:ℝ)*(1198025:ℝ)+(-1288961:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13969073012284:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-447488:ℝ)+(-7081255:ℝ)*(-2467707:ℝ))+2*t*(-(3883674:ℝ)*(-2467707:ℝ)+(-7081255:ℝ)*(-447488:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2531385:ℝ)+(8202699:ℝ)*(1506509:ℝ))+2*t*(-(484961:ℝ)*(1506509:ℝ)+(8202699:ℝ)*(2531385:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | 28 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(1198025:ℝ))+2*t*(-(-1105554:ℝ)*(1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8708959770850:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-447488:ℝ)+(-7081255:ℝ)*(-2467707:ℝ))+2*t*(-(3883674:ℝ)*(-2467707:ℝ)+(-7081255:ℝ)*(-447488:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19496839128610:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484961:ℝ)*(2531385:ℝ)+(8202699:ℝ)*(1506509:ℝ))+2*t*(-(484961:ℝ)*(1506509:ℝ)+(8202699:ℝ)*(2531385:ℝ))+(1+t^2)*((484961:ℝ)*tx+(8202699:ℝ)*ty)) ≤ (2669138150549:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A309007Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A309007Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A309007Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1163425:ℝ) (-2527714:ℝ) (2467707:ℝ) (447488:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A309007Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27012595845398:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (2778120:ℝ) (-8711038:ℝ) (484961:ℝ) (8202699:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8708959770850:ℝ) (28127325887176:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A309007Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A309007Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A309007Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27012595845398:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (2778120:ℝ) (-8711038:ℝ) (484961:ℝ) (8202699:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (8708959770850:ℝ) (28127325887176:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A309007Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A309007Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A309007Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A309007Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A309007Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A309007Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A309007Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (30441131827142:ℝ) (38836736116326:ℝ) (-3883674:ℝ) (-2918744:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (22599559770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A309007Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A309007Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27012595845398:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (2778120:ℝ) (-8711038:ℝ) (484961:ℝ) (8202699:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (8708959770850:ℝ) (28127325887176:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A309007Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A309007Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A309007Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A309007Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27012595845398:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (2778120:ℝ) (-8711038:ℝ) (484961:ℝ) (8202699:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (8708959770850:ℝ) (28127325887176:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A309007Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A309007Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A309007Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A309007Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A309007Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A309007Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A309007Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A309007Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (22162986330359:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (13969073012284:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A309007Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35290741342181:ℝ) (8278145496783:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (484961:ℝ) (8202699:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (8708959770850:ℝ) (19496839128610:ℝ) (2669138150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309007Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
#print axioms row_0_0
end Late768A309007Raw
end

section
namespace Late768A309007CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2778120:ℝ)*x+(-1288961:ℝ)*y ≤ (13969073012284:ℝ)/1
def cap_1 (x y : ℝ) : Prop := (-3883674:ℝ)*x+(-2918744:ℝ)*y ≤ (22599559770850:ℝ)/1
def cap_2 (x y : ℝ) : Prop := (-1105554:ℝ)*x+(-1629783:ℝ)*y ≤ (8708959770850:ℝ)/1
def cap_3 (x y : ℝ) : Prop := (2778120:ℝ)*x+(-8711038:ℝ)*y ≤ (28127325887176:ℝ)/1
def cap_4 (x y : ℝ) : Prop := (3883674:ℝ)*x+(-7081255:ℝ)*y ≤ (19496839128610:ℝ)/1
def cap_5 (x y : ℝ) : Prop := (484961:ℝ)*x+(8202699:ℝ)*y ≤ (2669138150549:ℝ)/1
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
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309007Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309007Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309007Raw.support_0 2 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309007Raw.support_0 3 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309007Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A309007Raw.support_0 5 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A309007Raw.support_0 6 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A309007Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A309007Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A309007Raw.support_0 9 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A309007Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309007Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309007Raw.support_0 12 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309007Raw.support_0 13 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A309007Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A309007Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A309007Raw.support_0 16 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A309007Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A309007Raw.support_0 18 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A309007Raw.support_0 19 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A309007Raw.support_0 20 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A309007Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A309007Raw.support_0 22 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A309007Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A309007Raw.support_0 24 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A309007Raw.support_0 25 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A309007Raw.support_0 26 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A309007Raw.support_0 27 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A309007Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309007Raw.support_0]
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
end Late768A309007CapRows
end

section
namespace Late768A309007Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A309007CapRows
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
end Late768A309007Position
end

section
namespace Late768A309007Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A309007CapRows Late768A309007Position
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
end Late768A309007Container

end

section
namespace Late768A309007Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A309007Charts.hand_0 j = hand → Late768A309007Charts.quarter_0 j = quarter → Late768A309007Raw.support_0 j t tx ty) : False := by
  apply Late768A309007Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 29 := by
    by_contra hn
    have hout : Late768A309007Charts.hand_0 j = 99 := by
      unfold Late768A309007Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A309007Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A309007Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A309007Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A309007Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A309007Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A309007Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A309007Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A309007Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A309007Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A309007Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A309007Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A309007Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A309007Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A309007Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A309007Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A309007Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A309007Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A309007Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A309007Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A309007Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A309007Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A309007Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A309007Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A309007Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A309007Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A309007Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A309007Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A309007Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A309007Raw.row_0_28 t tx ty (hs 28 hj hk)
end Late768A309007Terminal
end

section
namespace Late768A309007Exclusion
open FifthStrict FifthStrict.CircleChart Late768A309007CapRows Late768A309007Container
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
  apply Late768A309007Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A309007Charts.hand_0 j) (Late768A309007Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 29 := by
    by_contra hn
    have hout : Late768A309007Charts.hand_0 j = 99 := by
      unfold Late768A309007Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309007Charts.hand_0,Late768A309007Charts.quarter_0] using hrow)
end Late768A309007Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A309007CapRows Late768A309007Container
open scoped ENNReal
namespace FifthLate768A309007
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A309007Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans (by norm_num [FifthLate768A309007Caps.budget,U4,U4Q])
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [cap,cap_0,div_one] using FifthLate768A309007Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_1,div_one] using FifthLate768A309007Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_2,div_one] using FifthLate768A309007Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_3,div_one] using FifthLate768A309007Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_4,div_one] using FifthLate768A309007Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_5,div_one] using FifthLate768A309007Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A309007
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A309007
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A309007Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A309007
end
