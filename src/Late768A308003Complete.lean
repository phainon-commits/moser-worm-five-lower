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
namespace FifthLate768A308003
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30640, 4, 0], SHA256 d291e26283f38108fff41b82dc3aa2652ccf55140afb89c3dc94589aca9a57a6
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-15202332714839303/72057594037927936), (-3707759870452877/18014398509481984), (-28302088204063617/72057594037927936), (-3512177665228299/9007199254740992)⟩, ⟨(2320800712436093/36028797018963968), (620894324594739/9007199254740992), (437418730974971/18014398509481984), (31621886254075/1125899906842624)⟩, ⟨(-31328840892718513/72057594037927936), (-15497400486800017/36028797018963968), (1937211088987863/36028797018963968), (4143650978270827/72057594037927936)⟩, ⟨(-28803923059939135/72057594037927936), (-28511499512362975/72057594037927936), (910668380216033/18014398509481984), (1967826153955817/36028797018963968)⟩, ⟨(-6758192059982073/18014398509481984), (-6685213576874785/18014398509481984), (-10155430644153565/36028797018963968), (-10009232409755737/36028797018963968)⟩, ⟨(-1526473553348267/36028797018963968), (-2760582436857557/72057594037927936), (-10840744911613179/36028797018963968), (-10694770117701929/36028797018963968)⟩, ⟨(179556995556615/9007199254740992), (1728311103748559/72057594037927936), (956866965247939/36028797018963968), (1103579796840027/36028797018963968)⟩, ⟨(-4362873317094793/9007199254740992), (-8719745936285189/18014398509481984), (-664276937941839/18014398509481984), (-153627271465081/4503599627370496)⟩, ⟨(1528849213394191/4503599627370496), (1531224790631467/4503599627370496), (-3076665247935679/36028797018963968), (-1492156778053545/18014398509481984)⟩, ⟨(28062347310244169/72057594037927936), (28086350101861757/72057594037927936), (307834307991709/36028797018963968), (407370012154739/36028797018963968)⟩, ⟨(-31316233085000059/72057594037927936), (-31278223849203643/72057594037927936), (2063129692378151/36028797018963968), (538870346051685/9007199254740992)⟩]
def points : Fin 6 → PQ := ![((-1/2), (0)), ((-3711039/10000000), (-69453/250000)), ((-260157/1250000), (-1941837/5000000)), ((4999999/10000000), (0)), ((3894433/10000000), (85441/10000000)), ((-4341061/10000000), (572341/10000000))]
def triangles : Fin 6 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,11⟩, ⟨0,1,11⟩, ⟨0,11,3⟩, ⟨0,1,11⟩], ![⟨0,11,12⟩, ⟨0,1,4⟩, ⟨0,1,12⟩, ⟨0,1,12⟩]]
def cert (j : Fin 6) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A308003
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A308003
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-3417015353110497,-3399621081786090),(-957752576667237,-884615150790641)]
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
end FifthLate768A308003
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308003 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308003Caps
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
theorem core0_val4 : core0 4 = (⟨(3894433/10000000),(85441/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((3894433/10000000),(85441/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(-4341061/10000000),(572341/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((-4341061/10000000),(572341/10000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A308003Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308003 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308003Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308003Cap00_u_eq : (core0 0-core0 1) = plane ((-1288961/10000000),(69453/250000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308003Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A308003Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308003Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (69453/500000) := by
  rw [Late768A308003Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A308003Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (69453/500000) := by
  rw [Late768A308003Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A308003Cap00_scale (x : ℂ) : (-2778120:ℝ)*(10000000*x.re)+(-1288961:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A308003Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308003Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 0]
private theorem Late768A308003Cap00_cond : FanConditions Late768A308003Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A308003Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A308003Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A308003Cap00_area_val : shoelace Late768A308003Cap00_chain = (9565642212001/40000000000000) := by
  norm_num [shoelace,Late768A308003Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A308003Cap00_in_half : ∀ p ∈ Late768A308003Cap00_chain, cross (core0 0-core0 1) p ≤ (69453/500000) := by
  intro p hp; simp only [Late768A308003Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308003Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2778120:ℝ)*(10000000*x.re)+(-1288961:ℝ)*(10000000*x.im) ≤ (13950194879995) := by
  let K := convexHull ℝ {x | x ∈ Late768A308003Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308003Cap00_chain at hp
    simp only [Late768A308003Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308003Cap00_chain Late768A308003Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A308003Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308003Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap00_chain])
  have g := CapGeometry.straight_cap Late768A308003Cap00_dir Late768A308003Cap00_base_a Late768A308003Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A308003Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9565642212001/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308003Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A308003Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308003 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308003Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308003Cap01_u_eq : (core0 0-core0 2) = plane ((-364843/1250000),(1941837/5000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308003Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A308003Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308003Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (1941837/10000000) := by
  rw [Late768A308003Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A308003Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (1941837/10000000) := by
  rw [Late768A308003Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A308003Cap01_scale (x : ℂ) : (-3883674:ℝ)*(10000000*x.re)+(-2918744:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A308003Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308003Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 0]
private theorem Late768A308003Cap01_cond : FanConditions Late768A308003Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A308003Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A308003Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A308003Cap01_area_val : shoelace Late768A308003Cap01_chain = (44725494301439/200000000000000) := by
  norm_num [shoelace,Late768A308003Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A308003Cap01_in_half : ∀ p ∈ Late768A308003Cap01_chain, cross (core0 0-core0 2) p ≤ (1941837/10000000) := by
  intro p hp; simp only [Late768A308003Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308003Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3883674:ℝ)*(10000000*x.re)+(-2918744:ℝ)*(10000000*x.im) ≤ (22580681638561) := by
  let K := convexHull ℝ {x | x ∈ Late768A308003Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308003Cap01_chain at hp
    simp only [Late768A308003Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308003Cap01_chain Late768A308003Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A308003Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308003Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap01_chain])
  have g := CapGeometry.straight_cap Late768A308003Cap01_dir Late768A308003Cap01_base_a Late768A308003Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A308003Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((44725494301439/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308003Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A308003Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308003 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308003Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308003Cap02_u_eq : (core0 1-core0 2) = plane ((-1629783/10000000),(552777/5000000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308003Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A308003Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308003Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (4315243379283/50000000000000) := by
  rw [Late768A308003Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A308003Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (4315243379283/50000000000000) := by
  rw [Late768A308003Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A308003Cap02_scale (x : ℂ) : (-1105554:ℝ)*(10000000*x.re)+(-1629783:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A308003Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308003Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 0,core0 1]
private theorem Late768A308003Cap02_cond : FanConditions Late768A308003Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A308003Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A308003Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A308003Cap02_area_val : shoelace Late768A308003Cap02_chain = (9565642212001/40000000000000) := by
  norm_num [shoelace,Late768A308003Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A308003Cap02_in_half : ∀ p ∈ Late768A308003Cap02_chain, cross (core0 1-core0 2) p ≤ (4315243379283/50000000000000) := by
  intro p hp; simp only [Late768A308003Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308003Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1105554:ℝ)*(10000000*x.re)+(-1629783:ℝ)*(10000000*x.im) ≤ (8690081638561) := by
  let K := convexHull ℝ {x | x ∈ Late768A308003Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308003Cap02_chain at hp
    simp only [Late768A308003Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308003Cap02_chain Late768A308003Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A308003Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308003Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap02_chain])
  have g := CapGeometry.straight_cap Late768A308003Cap02_dir Late768A308003Cap02_base_a Late768A308003Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A308003Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9565642212001/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308003Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A308003Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308003 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308003Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308003Cap03_u_eq : (core0 1-core0 3) = plane ((-4355519/5000000),(-69453/250000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308003Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A308003Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308003Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (347264930547/2500000000000) := by
  rw [Late768A308003Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A308003Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (347264930547/2500000000000) := by
  rw [Late768A308003Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A308003Cap03_scale (x : ℂ) : (2778120:ℝ)*(10000000*x.re)+(-8711038:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A308003Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308003Cap03_chain := [core0 3,core0 4,core0 5,core0 0,core0 1]
private theorem Late768A308003Cap03_cond : FanConditions Late768A308003Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A308003Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A308003Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A308003Cap03_area_val : shoelace Late768A308003Cap03_chain = (33669955406993/200000000000000) := by
  norm_num [shoelace,Late768A308003Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A308003Cap03_in_half : ∀ p ∈ Late768A308003Cap03_chain, cross (core0 1-core0 3) p ≤ (347264930547/2500000000000) := by
  intro p hp; simp only [Late768A308003Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308003Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (2778120:ℝ)*(10000000*x.re)+(-8711038:ℝ)*(10000000*x.im) ≤ (28108447754887) := by
  let K := convexHull ℝ {x | x ∈ Late768A308003Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308003Cap03_chain at hp
    simp only [Late768A308003Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308003Cap03_chain Late768A308003Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A308003Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308003Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap03_chain])
  have g := CapGeometry.straight_cap Late768A308003Cap03_dir Late768A308003Cap03_base_a Late768A308003Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A308003Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((33669955406993/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308003Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A308003Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308003 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308003Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308003Cap04_u_eq : (core0 2-core0 3) = plane ((-1416251/2000000),(-1941837/5000000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308003Cap04_dir : (core0 2-core0 3) ≠ 0 := by
  rw [Late768A308003Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308003Cap04_base_a : cross (core0 2-core0 3) (core0 3) = (9709183058163/50000000000000) := by
  rw [Late768A308003Cap04_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A308003Cap04_base_b : cross (core0 2-core0 3) (core0 2) = (9709183058163/50000000000000) := by
  rw [Late768A308003Cap04_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A308003Cap04_scale (x : ℂ) : (3883674:ℝ)*(10000000*x.re)+(-7081255:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [Late768A308003Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308003Cap04_chain := [core0 3,core0 4,core0 5,core0 0,core0 1,core0 2]
private theorem Late768A308003Cap04_cond : FanConditions Late768A308003Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A308003Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A308003Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A308003Cap04_area_val : shoelace Late768A308003Cap04_chain = (9565642212001/40000000000000) := by
  norm_num [shoelace,Late768A308003Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A308003Cap04_in_half : ∀ p ∈ Late768A308003Cap04_chain, cross (core0 2-core0 3) p ≤ (9709183058163/50000000000000) := by
  intro p hp; simp only [Late768A308003Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308003Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3883674:ℝ)*(10000000*x.re)+(-7081255:ℝ)*(10000000*x.im) ≤ (19477960996321) := by
  let K := convexHull ℝ {x | x ∈ Late768A308003Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308003Cap04_chain at hp
    simp only [Late768A308003Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308003Cap04_chain Late768A308003Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A308003Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308003Cap04_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap04_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap04_chain])
  have g := CapGeometry.straight_cap Late768A308003Cap04_dir Late768A308003Cap04_base_a Late768A308003Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A308003Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9565642212001/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308003Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A308003Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308003 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308003Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308003Cap05_u_eq : (core0 4-core0 5) = plane ((4117747/5000000),(-4869/100000)) := by
  rw [core0_val4,core0_val5]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308003Cap05_dir : (core0 4-core0 5) ≠ 0 := by
  rw [Late768A308003Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308003Cap05_base_a : cross (core0 4-core0 5) (core0 5) = (1299924135277/50000000000000) := by
  rw [Late768A308003Cap05_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A308003Cap05_base_b : cross (core0 4-core0 5) (core0 4) = (1299924135277/50000000000000) := by
  rw [Late768A308003Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A308003Cap05_scale (x : ℂ) : (486900:ℝ)*(10000000*x.re)+(8235494:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 4-core0 5) x := by
  rw [Late768A308003Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308003Cap05_chain := [core0 5,core0 0,core0 1,core0 2,core0 3,core0 4]
private theorem Late768A308003Cap05_cond : FanConditions Late768A308003Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A308003Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A308003Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A308003Cap05_area_val : shoelace Late768A308003Cap05_chain = (9565642212001/40000000000000) := by
  norm_num [shoelace,Late768A308003Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A308003Cap05_in_half : ∀ p ∈ Late768A308003Cap05_chain, cross (core0 4-core0 5) p ≤ (1299924135277/50000000000000) := by
  intro p hp; simp only [Late768A308003Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308003Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (486900:ℝ)*(10000000*x.re)+(8235494:ℝ)*(10000000*x.im) ≤ (2659443150549) := by
  let K := convexHull ℝ {x | x ∈ Late768A308003Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308003Cap05_chain at hp
    simp only [Late768A308003Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308003Cap05_chain Late768A308003Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A308003Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308003Cap05_area_val] at flo
  have memA : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap05_chain])
  have memB : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308003Cap05_chain])
  have g := CapGeometry.straight_cap Late768A308003Cap05_dir Late768A308003Cap05_base_a Late768A308003Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A308003Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9565642212001/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308003Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A308003Caps
end

section
namespace Late768A308003OuterData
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
-- source cell 270, route 8951-0-8, SHA256 d291e26283f38108fff41b82dc3aa2652ccf55140afb89c3dc94589aca9a57a6, outer precision 32
def data_0_0 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 8690081638561, 19477960996321, 2659443150549, 1, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 8690081638561, 19477960996321, 2659443150549, 1, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -1506509, -2531385, -1163425, -2527714, 2467707, 447488, 8690081638561, 19477960996321, 2659443150549, 1, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-1105554, -1629783, 2778120, -8711038, 486900, 8235494, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8690081638561, 28108447754887, 2659443150549, 1, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 13950194879995, 19477960996321, 2659443150549, 1, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 8690081638561, 19477960996321, 2659443150549, 1, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-1105554, -1629783, 2778120, -8711038, 486900, 8235494, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 8690081638561, 28108447754887, 2659443150549, 1, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 13950194879995, 19477960996321, 2659443150549, 1, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 13950194879995, 19477960996321, 2659443150549, 1, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 8690081638561, 19477960996321, 2659443150549, 1, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 8690081638561, 19477960996321, 2659443150549, 1, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8690081638561, 19477960996321, 2659443150549, 1, 0, 4⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 13950194879995, 19477960996321, 2659443150549, 1, 1, 4⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-3883674, -2918744, 3883674, -7081255, 486900, 8235494, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 22580681638561, 19477960996321, 2659443150549, 1, 1, 2⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 8690081638561, 19477960996321, 2659443150549, 1, 0, 8⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1105554, -1629783, 2778120, -8711038, 486900, 8235494, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 8690081638561, 28108447754887, 2659443150549, 1, 1, 8⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13950194879995, 19477960996321, 2659443150549, 1, 1, 4⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13950194879995, 19477960996321, 2659443150549, 1, 1, 2⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 8690081638561, 19477960996321, 2659443150549, 1, 0, 4⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1105554, -1629783, 2778120, -8711038, 486900, 8235494, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 8690081638561, 28108447754887, 2659443150549, 1, 1, 4⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 13950194879995, 19477960996321, 2659443150549, 1, 2, 4⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 13950194879995, 19477960996321, 2659443150549, 1, 3, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 8690081638561, 19477960996321, 2659443150549, 1, 0, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8690081638561, 19477960996321, 2659443150549, 1, 2, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8690081638561, 19477960996321, 2659443150549, 1, 6, 8⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8690081638561, 19477960996321, 2659443150549, 1, 7, 8⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 8690081638561, 19477960996321, 2659443150549, 1, 0, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-2778120, -1288961, 3883674, -7081255, 486900, 8235494, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 13950194879995, 19477960996321, 2659443150549, 1, 1, 4⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1105554, -1629783, 3883674, -7081255, 486900, 8235494, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 8690081638561, 19477960996321, 2659443150549, 1, 1, 2⟩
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
end Late768A308003OuterData
end

section
namespace FifthLate768A308003AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (76145742111180879015988596:ℝ)+(-423832153572348936210145248:ℝ)*t+(-1091035100812076640695409996:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (76145742111180879015988596:ℝ) (-423832153572348936210145248:ℝ) (-1091035100812076640695409996:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (19305219071038228376354796:ℝ)+(177575964317806994431062960:ℝ)*t+(-1034194577771933990055776196:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (19305219071038228376354796:ℝ) (177575964317806994431062960:ℝ) (-1034194577771933990055776196:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-121852466026505162292124020:ℝ)+(845097617548409113639940448:ℝ)*t+(-893036892674390599387297380:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-121852466026505162292124020:ℝ) (845097617548409113639940448:ℝ) (-893036892674390599387297380:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-132215223769486118902635636:ℝ)+(885718351632934756549440096:ℝ)*t+(-881683519993286403590935524:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-132215223769486118902635636:ℝ) (885718351632934756549440096:ℝ) (-881683519993286403590935524:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-572090451574697368644734514:ℝ)+(2384590574541669765009042864:ℝ)*t+(-1414565059617797804118263658:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-572090451574697368644734514:ℝ) (2384590574541669765009042864:ℝ) (-1414565059617797804118263658:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (87899108031696504507310164:ℝ)+(268385110249284357324128304:ℝ)*t+(-1102788466732592266186731564:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (87899108031696504507310164:ℝ) (268385110249284357324128304:ℝ) (-1102788466732592266186731564:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-72228038640644068714426860:ℝ)+(768001592894663823348912432:ℝ)*t+(-941670705122128453779144300:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-72228038640644068714426860:ℝ) (768001592894663823348912432:ℝ) (-941670705122128453779144300:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-544241882977637001283237518:ℝ)+(1929265888832813718349902888:ℝ)*t+(-1442413628214858171479760654:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-544241882977637001283237518:ℝ) (1929265888832813718349902888:ℝ) (-1442413628214858171479760654:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1241957748332688648713800758:ℝ)+(2382367396064319247945768344:ℝ)*t+(-744697762859806524049197414:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1241957748332688648713800758:ℝ) (2382367396064319247945768344:ℝ) (-744697762859806524049197414:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (70059405111226384198535052:ℝ)+(546861007550825246229383520:ℝ)*t+(-1084948763812122145877956452:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (70059405111226384198535052:ℝ) (546861007550825246229383520:ℝ) (-1084948763812122145877956452:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-257709434965851045487879476:ℝ)+(1030944765295415422230677376:ℝ)*t+(-757179923735044716191541924:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-257709434965851045487879476:ℝ) (1030944765295415422230677376:ℝ) (-757179923735044716191541924:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (2485100990979895168839636:ℝ)+(534065604501000838111407408:ℝ)*t+(-1017374459691875656848261036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (2485100990979895168839636:ℝ) (534065604501000838111407408:ℝ) (-1017374459691875656848261036:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-320701300059376087027187550:ℝ)+(2175944146560950638403790792:ℝ)*t+(-1665954211133119085735810622:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-320701300059376087027187550:ℝ) (2175944146560950638403790792:ℝ) (-1665954211133119085735810622:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-576734346561241480474830066:ℝ)+(3349339618278976911819773160:ℝ)*t+(-2420587411185967337966874066:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-576734346561241480474830066:ℝ) (3349339618278976911819773160:ℝ) (-2420587411185967337966874066:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (25888110492456052166104644:ℝ)+(36342975149900656778202432:ℝ)*t+(-1040777469193351813845526044:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (25888110492456052166104644:ℝ) (36342975149900656778202432:ℝ) (-1040777469193351813845526044:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-74399460875727663279905364:ℝ)+(772890221792954206026431040:ℝ)*t+(-939499282887044859213665796:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-74399460875727663279905364:ℝ) (772890221792954206026431040:ℝ) (-939499282887044859213665796:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-410584396567103895348940770:ℝ)+(2244280210217763209311773408:ℝ)*t+(-1576071114625391277414057402:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-410584396567103895348940770:ℝ) (2244280210217763209311773408:ℝ) (-1576071114625391277414057402:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-410584396567103895348940770:ℝ)+(2244280210217763209311773408:ℝ)*t+(-1576071114625391277414057402:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-410584396567103895348940770:ℝ) (2244280210217763209311773408:ℝ) (-1576071114625391277414057402:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (100796544766887861679396452:ℝ)+(100435145945665002465373296:ℝ)*t+(-1115685903467783623358817852:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (100796544766887861679396452:ℝ) (100435145945665002465373296:ℝ) (-1115685903467783623358817852:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-23019552484950663661536732:ℝ)+(639880805353389242206520688:ℝ)*t+(-990879191277821858832034428:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-23019552484950663661536732:ℝ) (639880805353389242206520688:ℝ) (-990879191277821858832034428:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-833539517758244026273970226:ℝ)+(2270590591091295634268833032:ℝ)*t+(-1153115993434251146489027946:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-833539517758244026273970226:ℝ) (2270590591091295634268833032:ℝ) (-1153115993434251146489027946:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1142297520857408773661669406:ℝ)+(2457308956011064527597507264:ℝ)*t+(-844357990335086399101328766:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1142297520857408773661669406:ℝ) (2457308956011064527597507264:ℝ) (-844357990335086399101328766:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (102411615624446170738480812:ℝ)+(380985137772436757376240192:ℝ)*t+(-1117300974325341932417902212:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (102411615624446170738480812:ℝ) (380985137772436757376240192:ℝ) (-1117300974325341932417902212:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-188577563170455494771973588:ℝ)+(951480545158690994433905184:ℝ)*t+(-826311795530440266907447812:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-188577563170455494771973588:ℝ) (951480545158690994433905184:ℝ) (-826311795530440266907447812:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-188577563170455494771973588:ℝ)+(951480545158690994433905184:ℝ)*t+(-826311795530440266907447812:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-188577563170455494771973588:ℝ) (951480545158690994433905184:ℝ) (-826311795530440266907447812:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-701092445466514825721278116:ℝ)+(1084272561310808817433373088:ℝ)*t+(-313796913234380935958143284:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-701092445466514825721278116:ℝ) (1084272561310808817433373088:ℝ) (-313796913234380935958143284:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (34691601304956527876975844:ℝ)+(387295532232133889763134832:ℝ)*t+(-1049580960005852289556397244:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (34691601304956527876975844:ℝ) (387295532232133889763134832:ℝ) (-1049580960005852289556397244:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-175992925253032464397294182:ℝ)+(1968065972390770523141847912:ℝ)*t+(-1810662585939462708365703990:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-175992925253032464397294182:ℝ) (1968065972390770523141847912:ℝ) (-1810662585939462708365703990:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-178991185802198911212460716:ℝ)+(1092782146244120681823470112:ℝ)*t+(-835898172898696850466960684:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-178991185802198911212460716:ℝ) (1092782146244120681823470112:ℝ) (-835898172898696850466960684:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A308003AngularRows
end

section
namespace Late768A308003Charts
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
 | 0 => (76145742111180879015988596:ℝ)+(-423832153572348936210145248:ℝ)*t+(-1091035100812076640695409996:ℝ)*t^2
 | 1 => (19305219071038228376354796:ℝ)+(177575964317806994431062960:ℝ)*t+(-1034194577771933990055776196:ℝ)*t^2
 | 2 => (-121852466026505162292124020:ℝ)+(845097617548409113639940448:ℝ)*t+(-893036892674390599387297380:ℝ)*t^2
 | 3 => (-132215223769486118902635636:ℝ)+(885718351632934756549440096:ℝ)*t+(-881683519993286403590935524:ℝ)*t^2
 | 4 => (-572090451574697368644734514:ℝ)+(2384590574541669765009042864:ℝ)*t+(-1414565059617797804118263658:ℝ)*t^2
 | 5 => (87899108031696504507310164:ℝ)+(268385110249284357324128304:ℝ)*t+(-1102788466732592266186731564:ℝ)*t^2
 | 6 => (-72228038640644068714426860:ℝ)+(768001592894663823348912432:ℝ)*t+(-941670705122128453779144300:ℝ)*t^2
 | 7 => (-544241882977637001283237518:ℝ)+(1929265888832813718349902888:ℝ)*t+(-1442413628214858171479760654:ℝ)*t^2
 | 8 => (-1241957748332688648713800758:ℝ)+(2382367396064319247945768344:ℝ)*t+(-744697762859806524049197414:ℝ)*t^2
 | 9 => (70059405111226384198535052:ℝ)+(546861007550825246229383520:ℝ)*t+(-1084948763812122145877956452:ℝ)*t^2
 | 10 => (-257709434965851045487879476:ℝ)+(1030944765295415422230677376:ℝ)*t+(-757179923735044716191541924:ℝ)*t^2
 | 11 => (2485100990979895168839636:ℝ)+(534065604501000838111407408:ℝ)*t+(-1017374459691875656848261036:ℝ)*t^2
 | 12 => (-320701300059376087027187550:ℝ)+(2175944146560950638403790792:ℝ)*t+(-1665954211133119085735810622:ℝ)*t^2
 | 13 => (-576734346561241480474830066:ℝ)+(3349339618278976911819773160:ℝ)*t+(-2420587411185967337966874066:ℝ)*t^2
 | 14 => (25888110492456052166104644:ℝ)+(36342975149900656778202432:ℝ)*t+(-1040777469193351813845526044:ℝ)*t^2
 | 15 => (-74399460875727663279905364:ℝ)+(772890221792954206026431040:ℝ)*t+(-939499282887044859213665796:ℝ)*t^2
 | 16 => (-410584396567103895348940770:ℝ)+(2244280210217763209311773408:ℝ)*t+(-1576071114625391277414057402:ℝ)*t^2
 | 17 => (-410584396567103895348940770:ℝ)+(2244280210217763209311773408:ℝ)*t+(-1576071114625391277414057402:ℝ)*t^2
 | 18 => (100796544766887861679396452:ℝ)+(100435145945665002465373296:ℝ)*t+(-1115685903467783623358817852:ℝ)*t^2
 | 19 => (-23019552484950663661536732:ℝ)+(639880805353389242206520688:ℝ)*t+(-990879191277821858832034428:ℝ)*t^2
 | 20 => (-833539517758244026273970226:ℝ)+(2270590591091295634268833032:ℝ)*t+(-1153115993434251146489027946:ℝ)*t^2
 | 21 => (-1142297520857408773661669406:ℝ)+(2457308956011064527597507264:ℝ)*t+(-844357990335086399101328766:ℝ)*t^2
 | 22 => (102411615624446170738480812:ℝ)+(380985137772436757376240192:ℝ)*t+(-1117300974325341932417902212:ℝ)*t^2
 | 23 => (-188577563170455494771973588:ℝ)+(951480545158690994433905184:ℝ)*t+(-826311795530440266907447812:ℝ)*t^2
 | 24 => (-188577563170455494771973588:ℝ)+(951480545158690994433905184:ℝ)*t+(-826311795530440266907447812:ℝ)*t^2
 | 25 => (-701092445466514825721278116:ℝ)+(1084272561310808817433373088:ℝ)*t+(-313796913234380935958143284:ℝ)*t^2
 | 26 => (34691601304956527876975844:ℝ)+(387295532232133889763134832:ℝ)*t+(-1049580960005852289556397244:ℝ)*t^2
 | 27 => (-175992925253032464397294182:ℝ)+(1968065972390770523141847912:ℝ)*t+(-1810662585939462708365703990:ℝ)*t^2
 | 28 => (-178991185802198911212460716:ℝ)+(1092782146244120681823470112:ℝ)*t+(-835898172898696850466960684:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (76145742111180879015988596:ℝ)+(-423832153572348936210145248:ℝ)*t+(-1091035100812076640695409996:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (19305219071038228376354796:ℝ)+(177575964317806994431062960:ℝ)*t+(-1034194577771933990055776196:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-121852466026505162292124020:ℝ)+(845097617548409113639940448:ℝ)*t+(-893036892674390599387297380:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-132215223769486118902635636:ℝ)+(885718351632934756549440096:ℝ)*t+(-881683519993286403590935524:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A308003AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-572090451574697368644734514:ℝ)+(2384590574541669765009042864:ℝ)*t+(-1414565059617797804118263658:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A308003AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (87899108031696504507310164:ℝ)+(268385110249284357324128304:ℝ)*t+(-1102788466732592266186731564:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-72228038640644068714426860:ℝ)+(768001592894663823348912432:ℝ)*t+(-941670705122128453779144300:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-544241882977637001283237518:ℝ)+(1929265888832813718349902888:ℝ)*t+(-1442413628214858171479760654:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-1241957748332688648713800758:ℝ)+(2382367396064319247945768344:ℝ)*t+(-744697762859806524049197414:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (70059405111226384198535052:ℝ)+(546861007550825246229383520:ℝ)*t+(-1084948763812122145877956452:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-257709434965851045487879476:ℝ)+(1030944765295415422230677376:ℝ)*t+(-757179923735044716191541924:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 11 (by decide) (by decide)
    change (2485100990979895168839636:ℝ)+(534065604501000838111407408:ℝ)*t+(-1017374459691875656848261036:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-320701300059376087027187550:ℝ)+(2175944146560950638403790792:ℝ)*t+(-1665954211133119085735810622:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 13 (by decide) (by decide)
      change (-576734346561241480474830066:ℝ)+(3349339618278976911819773160:ℝ)*t+(-2420587411185967337966874066:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_13 t (by linarith) (by linarith)
      linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 14 (by decide) (by decide)
    change (25888110492456052166104644:ℝ)+(36342975149900656778202432:ℝ)*t+(-1040777469193351813845526044:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_14 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 15 (by decide) (by decide)
      change (-74399460875727663279905364:ℝ)+(772890221792954206026431040:ℝ)*t+(-939499282887044859213665796:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_15 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 16 (by decide) (by decide)
        change (-410584396567103895348940770:ℝ)+(2244280210217763209311773408:ℝ)*t+(-1576071114625391277414057402:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_16 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 17 (by decide) (by decide)
        change (-410584396567103895348940770:ℝ)+(2244280210217763209311773408:ℝ)*t+(-1576071114625391277414057402:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_17 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 18 (by decide) (by decide)
    change (100796544766887861679396452:ℝ)+(100435145945665002465373296:ℝ)*t+(-1115685903467783623358817852:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_18 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 19 (by decide) (by decide)
      change (-23019552484950663661536732:ℝ)+(639880805353389242206520688:ℝ)*t+(-990879191277821858832034428:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_19 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 20 (by decide) (by decide)
        change (-833539517758244026273970226:ℝ)+(2270590591091295634268833032:ℝ)*t+(-1153115993434251146489027946:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_20 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-1142297520857408773661669406:ℝ)+(2457308956011064527597507264:ℝ)*t+(-844357990335086399101328766:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 22 (by decide) (by decide)
    change (102411615624446170738480812:ℝ)+(380985137772436757376240192:ℝ)*t+(-1117300974325341932417902212:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_22 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 23 (by decide) (by decide)
      change (-188577563170455494771973588:ℝ)+(951480545158690994433905184:ℝ)*t+(-826311795530440266907447812:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_23 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 24 (by decide) (by decide)
        change (-188577563170455494771973588:ℝ)+(951480545158690994433905184:ℝ)*t+(-826311795530440266907447812:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_24 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-701092445466514825721278116:ℝ)+(1084272561310808817433373088:ℝ)*t+(-313796913234380935958143284:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308003AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 26 (by decide) (by decide)
    change (34691601304956527876975844:ℝ)+(387295532232133889763134832:ℝ)*t+(-1049580960005852289556397244:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308003AngularRows.row_0_26 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 27 (by decide) (by decide)
      change (-175992925253032464397294182:ℝ)+(1968065972390770523141847912:ℝ)*t+(-1810662585939462708365703990:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_27 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-178991185802198911212460716:ℝ)+(1092782146244120681823470112:ℝ)*t+(-835898172898696850466960684:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308003AngularRows.row_0_28 t (by linarith) (by linarith)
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
end Late768A308003Charts
end

section
namespace Late768A308003Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+2*t*(-(-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+2*t*(-(3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(2323265:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(-880095:ℝ)+(8235494:ℝ)*(1836895:ℝ))+2*t*(-(486900:ℝ)*(1836895:ℝ)+(8235494:ℝ)*(-880095:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 1 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+2*t*(-(-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(89255:ℝ)+(-7081255:ℝ)*(-2374877:ℝ))+2*t*(-(3883674:ℝ)*(-2374877:ℝ)+(-7081255:ℝ)*(89255:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(342930:ℝ)+(8235494:ℝ)*(1514090:ℝ))+2*t*(-(486900:ℝ)*(1514090:ℝ)+(8235494:ℝ)*(342930:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 2 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+2*t*(-(-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1163425:ℝ)+(-7081255:ℝ)*(-2527714:ℝ))+2*t*(-(3883674:ℝ)*(-2527714:ℝ)+(-7081255:ℝ)*(-1163425:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2467707:ℝ)+(8235494:ℝ)*(447488:ℝ))+2*t*(-(486900:ℝ)*(447488:ℝ)+(8235494:ℝ)*(2467707:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 3 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+2*t*(-(-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1506509:ℝ)+(-8711038:ℝ)*(-2531385:ℝ))+2*t*(-(2778120:ℝ)*(-2531385:ℝ)+(-8711038:ℝ)*(-1506509:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28108447754887:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2467707:ℝ)+(8235494:ℝ)*(447488:ℝ))+2*t*(-(486900:ℝ)*(447488:ℝ)+(8235494:ℝ)*(2467707:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 4 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1198025:ℝ)+(-1288961:ℝ)*(1882341:ℝ))+2*t*(-(-2778120:ℝ)*(1882341:ℝ)+(-1288961:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1506509:ℝ)+(-7081255:ℝ)*(-2531385:ℝ))+2*t*(-(3883674:ℝ)*(-2531385:ℝ)+(-7081255:ℝ)*(-1506509:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2467707:ℝ)+(8235494:ℝ)*(447488:ℝ))+2*t*(-(486900:ℝ)*(447488:ℝ)+(8235494:ℝ)*(2467707:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 5 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(-1198025:ℝ))+2*t*(-(-1105554:ℝ)*(-1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(2531385:ℝ)+(-7081255:ℝ)*(-1506509:ℝ))+2*t*(-(3883674:ℝ)*(-1506509:ℝ)+(-7081255:ℝ)*(2531385:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1619156:ℝ)+(8235494:ℝ)*(2323265:ℝ))+2*t*(-(486900:ℝ)*(2323265:ℝ)+(8235494:ℝ)*(1619156:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 6 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(-1198025:ℝ))+2*t*(-(-1105554:ℝ)*(-1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1882341:ℝ)+(-8711038:ℝ)*(-1198025:ℝ))+2*t*(-(2778120:ℝ)*(-1198025:ℝ)+(-8711038:ℝ)*(-1882341:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28108447754887:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1619156:ℝ)+(8235494:ℝ)*(2323265:ℝ))+2*t*(-(486900:ℝ)*(2323265:ℝ)+(8235494:ℝ)*(1619156:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 7 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-447488:ℝ)+(-1288961:ℝ)*(2467707:ℝ))+2*t*(-(-2778120:ℝ)*(2467707:ℝ)+(-1288961:ℝ)*(-447488:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+2*t*(-(3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1619156:ℝ)+(8235494:ℝ)*(2323265:ℝ))+2*t*(-(486900:ℝ)*(2323265:ℝ)+(8235494:ℝ)*(1619156:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 8 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-447488:ℝ)+(-1288961:ℝ)*(2467707:ℝ))+2*t*(-(-2778120:ℝ)*(2467707:ℝ)+(-1288961:ℝ)*(-447488:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+2*t*(-(3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2527714:ℝ)+(8235494:ℝ)*(-1163425:ℝ))+2*t*(-(486900:ℝ)*(-1163425:ℝ)+(8235494:ℝ)*(2527714:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 9 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(-447488:ℝ))+2*t*(-(-1105554:ℝ)*(-447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+2*t*(-(3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(1198025:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1506509:ℝ)+(8235494:ℝ)*(2531385:ℝ))+2*t*(-(486900:ℝ)*(2531385:ℝ)+(8235494:ℝ)*(1506509:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 10 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2323265:ℝ)+(-1629783:ℝ)*(1619156:ℝ))+2*t*(-(-1105554:ℝ)*(1619156:ℝ)+(-1629783:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2467707:ℝ)+(-7081255:ℝ)*(-447488:ℝ))+2*t*(-(3883674:ℝ)*(-447488:ℝ)+(-7081255:ℝ)*(-2467707:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1506509:ℝ)+(8235494:ℝ)*(2531385:ℝ))+2*t*(-(486900:ℝ)*(2531385:ℝ)+(8235494:ℝ)*(1506509:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 11 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1619156:ℝ)+(-1629783:ℝ)*(-2323265:ℝ))+2*t*(-(-1105554:ℝ)*(-2323265:ℝ)+(-1629783:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(447488:ℝ)+(-7081255:ℝ)*(-2467707:ℝ))+2*t*(-(3883674:ℝ)*(-2467707:ℝ)+(-7081255:ℝ)*(447488:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1882341:ℝ)+(8235494:ℝ)*(1198025:ℝ))+2*t*(-(486900:ℝ)*(1198025:ℝ)+(8235494:ℝ)*(1882341:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 12 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-2531385:ℝ)+(-1288961:ℝ)*(1506509:ℝ))+2*t*(-(-2778120:ℝ)*(1506509:ℝ)+(-1288961:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+2*t*(-(3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1882341:ℝ)+(8235494:ℝ)*(1198025:ℝ))+2*t*(-(486900:ℝ)*(1198025:ℝ)+(8235494:ℝ)*(1882341:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 13 => ((1:ℝ)*((1-t^2)*((-3883674:ℝ)*(-2531385:ℝ)+(-2918744:ℝ)*(1506509:ℝ))+2*t*(-(-3883674:ℝ)*(1506509:ℝ)+(-2918744:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3883674:ℝ)*tx+(-2918744:ℝ)*ty)) ≤ (22580681638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+2*t*(-(3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1882341:ℝ)+(8235494:ℝ)*(1198025:ℝ))+2*t*(-(486900:ℝ)*(1198025:ℝ)+(8235494:ℝ)*(1882341:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 14 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+2*t*(-(-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(342930:ℝ)+(-7081255:ℝ)*(-1514090:ℝ))+2*t*(-(3883674:ℝ)*(-1514090:ℝ)+(-7081255:ℝ)*(342930:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(89255:ℝ)+(8235494:ℝ)*(2374877:ℝ))+2*t*(-(486900:ℝ)*(2374877:ℝ)+(8235494:ℝ)*(89255:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 15 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+2*t*(-(-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1198025:ℝ)+(-8711038:ℝ)*(-1882341:ℝ))+2*t*(-(2778120:ℝ)*(-1882341:ℝ)+(-8711038:ℝ)*(-1198025:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28108447754887:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2323265:ℝ)+(8235494:ℝ)*(1619156:ℝ))+2*t*(-(486900:ℝ)*(1619156:ℝ)+(8235494:ℝ)*(2323265:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 16 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1506509:ℝ)+(-1288961:ℝ)*(2531385:ℝ))+2*t*(-(-2778120:ℝ)*(2531385:ℝ)+(-1288961:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+2*t*(-(3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2323265:ℝ)+(8235494:ℝ)*(1619156:ℝ))+2*t*(-(486900:ℝ)*(1619156:ℝ)+(8235494:ℝ)*(2323265:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 17 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1506509:ℝ)+(-1288961:ℝ)*(2531385:ℝ))+2*t*(-(-2778120:ℝ)*(2531385:ℝ)+(-1288961:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(-1882341:ℝ))+2*t*(-(3883674:ℝ)*(-1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2323265:ℝ)+(8235494:ℝ)*(1619156:ℝ))+2*t*(-(486900:ℝ)*(1619156:ℝ)+(8235494:ℝ)*(2323265:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 18 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+2*t*(-(-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(1882341:ℝ)+(-7081255:ℝ)*(-1198025:ℝ))+2*t*(-(3883674:ℝ)*(-1198025:ℝ)+(-7081255:ℝ)*(1882341:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(447488:ℝ)+(8235494:ℝ)*(2467707:ℝ))+2*t*(-(486900:ℝ)*(2467707:ℝ)+(8235494:ℝ)*(447488:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 19 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2531385:ℝ)+(-1629783:ℝ)*(-1506509:ℝ))+2*t*(-(-1105554:ℝ)*(-1506509:ℝ)+(-1629783:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-2531385:ℝ)+(-8711038:ℝ)*(-1506509:ℝ))+2*t*(-(2778120:ℝ)*(-1506509:ℝ)+(-8711038:ℝ)*(-2531385:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28108447754887:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(447488:ℝ)+(8235494:ℝ)*(2467707:ℝ))+2*t*(-(486900:ℝ)*(2467707:ℝ)+(8235494:ℝ)*(447488:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 20 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1619156:ℝ)+(-1288961:ℝ)*(2323265:ℝ))+2*t*(-(-2778120:ℝ)*(2323265:ℝ)+(-1288961:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2531385:ℝ)+(-7081255:ℝ)*(-1506509:ℝ))+2*t*(-(3883674:ℝ)*(-1506509:ℝ)+(-7081255:ℝ)*(-2531385:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1514090:ℝ)+(8235494:ℝ)*(342930:ℝ))+2*t*(-(486900:ℝ)*(342930:ℝ)+(8235494:ℝ)*(1514090:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 21 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1619156:ℝ)+(-1288961:ℝ)*(2323265:ℝ))+2*t*(-(-2778120:ℝ)*(2323265:ℝ)+(-1288961:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2531385:ℝ)+(-7081255:ℝ)*(-1506509:ℝ))+2*t*(-(3883674:ℝ)*(-1506509:ℝ)+(-7081255:ℝ)*(-2531385:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1882341:ℝ)+(8235494:ℝ)*(-1198025:ℝ))+2*t*(-(486900:ℝ)*(-1198025:ℝ)+(8235494:ℝ)*(1882341:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 22 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2323265:ℝ)+(-1629783:ℝ)*(-1619156:ℝ))+2*t*(-(-1105554:ℝ)*(-1619156:ℝ)+(-1629783:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(1506509:ℝ)+(-7081255:ℝ)*(-2531385:ℝ))+2*t*(-(3883674:ℝ)*(-2531385:ℝ)+(-7081255:ℝ)*(1506509:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1198025:ℝ)+(8235494:ℝ)*(1882341:ℝ))+2*t*(-(486900:ℝ)*(1882341:ℝ)+(8235494:ℝ)*(1198025:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 23 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(447488:ℝ))+2*t*(-(-1105554:ℝ)*(447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+2*t*(-(3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1198025:ℝ)+(8235494:ℝ)*(1882341:ℝ))+2*t*(-(486900:ℝ)*(1882341:ℝ)+(8235494:ℝ)*(1198025:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 24 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(447488:ℝ))+2*t*(-(-1105554:ℝ)*(447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+2*t*(-(3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1198025:ℝ)+(8235494:ℝ)*(1882341:ℝ))+2*t*(-(486900:ℝ)*(1882341:ℝ)+(8235494:ℝ)*(1198025:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 25 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(447488:ℝ))+2*t*(-(-1105554:ℝ)*(447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(-1619156:ℝ))+2*t*(-(3883674:ℝ)*(-1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(1506509:ℝ)+(8235494:ℝ)*(-2531385:ℝ))+2*t*(-(486900:ℝ)*(-2531385:ℝ)+(8235494:ℝ)*(1506509:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 26 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-447488:ℝ)+(-1629783:ℝ)*(-2467707:ℝ))+2*t*(-(-1105554:ℝ)*(-2467707:ℝ)+(-1629783:ℝ)*(-447488:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(1619156:ℝ)+(-7081255:ℝ)*(-2323265:ℝ))+2*t*(-(3883674:ℝ)*(-2323265:ℝ)+(-7081255:ℝ)*(1619156:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2531385:ℝ)+(8235494:ℝ)*(1506509:ℝ))+2*t*(-(486900:ℝ)*(1506509:ℝ)+(8235494:ℝ)*(2531385:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 27 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1882341:ℝ)+(-1288961:ℝ)*(1198025:ℝ))+2*t*(-(-2778120:ℝ)*(1198025:ℝ)+(-1288961:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13950194879995:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-447488:ℝ)+(-7081255:ℝ)*(-2467707:ℝ))+2*t*(-(3883674:ℝ)*(-2467707:ℝ)+(-7081255:ℝ)*(-447488:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2531385:ℝ)+(8235494:ℝ)*(1506509:ℝ))+2*t*(-(486900:ℝ)*(1506509:ℝ)+(8235494:ℝ)*(2531385:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | 28 => ((1:ℝ)*((1-t^2)*((-1105554:ℝ)*(-1882341:ℝ)+(-1629783:ℝ)*(1198025:ℝ))+2*t*(-(-1105554:ℝ)*(1198025:ℝ)+(-1629783:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1105554:ℝ)*tx+(-1629783:ℝ)*ty)) ≤ (8690081638561:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883674:ℝ)*(-447488:ℝ)+(-7081255:ℝ)*(-2467707:ℝ))+2*t*(-(3883674:ℝ)*(-2467707:ℝ)+(-7081255:ℝ)*(-447488:ℝ))+(1+t^2)*((3883674:ℝ)*tx+(-7081255:ℝ)*ty)) ≤ (19477960996321:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((486900:ℝ)*(2531385:ℝ)+(8235494:ℝ)*(1506509:ℝ))+2*t*(-(486900:ℝ)*(1506509:ℝ)+(8235494:ℝ)*(2531385:ℝ))+(1+t^2)*((486900:ℝ)*tx+(8235494:ℝ)*ty)) ≤ (2659443150549:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A308003Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A308003Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A308003Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1163425:ℝ) (-2527714:ℝ) (2467707:ℝ) (447488:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A308003Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27120594993480:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (2778120:ℝ) (-8711038:ℝ) (486900:ℝ) (8235494:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8690081638561:ℝ) (28108447754887:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A308003Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A308003Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A308003Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27120594993480:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (2778120:ℝ) (-8711038:ℝ) (486900:ℝ) (8235494:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (8690081638561:ℝ) (28108447754887:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A308003Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A308003Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A308003Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A308003Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A308003Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A308003Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A308003Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (30562837471356:ℝ) (38836736116326:ℝ) (-3883674:ℝ) (-2918744:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (22580681638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A308003Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A308003Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27120594993480:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (2778120:ℝ) (-8711038:ℝ) (486900:ℝ) (8235494:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (8690081638561:ℝ) (28108447754887:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A308003Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A308003Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A308003Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A308003Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27120594993480:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (2778120:ℝ) (-8711038:ℝ) (486900:ℝ) (8235494:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (8690081638561:ℝ) (28108447754887:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A308003Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A308003Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A308003Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A308003Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A308003Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A308003Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A308003Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A308003Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (22251595480380:ℝ) (24678480463314:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (13950194879995:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A308003Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35431836984456:ℝ) (8311241990976:ℝ) (14158255653012:ℝ) (-1105554:ℝ) (-1629783:ℝ) (3883674:ℝ) (-7081255:ℝ) (486900:ℝ) (8235494:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (8690081638561:ℝ) (19477960996321:ℝ) (2659443150549:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308003Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
#print axioms row_0_0
end Late768A308003Raw
end

section
namespace Late768A308003CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2778120:ℝ)*x+(-1288961:ℝ)*y ≤ (13950194879995:ℝ)/1
def cap_1 (x y : ℝ) : Prop := (-3883674:ℝ)*x+(-2918744:ℝ)*y ≤ (22580681638561:ℝ)/1
def cap_2 (x y : ℝ) : Prop := (-1105554:ℝ)*x+(-1629783:ℝ)*y ≤ (8690081638561:ℝ)/1
def cap_3 (x y : ℝ) : Prop := (2778120:ℝ)*x+(-8711038:ℝ)*y ≤ (28108447754887:ℝ)/1
def cap_4 (x y : ℝ) : Prop := (3883674:ℝ)*x+(-7081255:ℝ)*y ≤ (19477960996321:ℝ)/1
def cap_5 (x y : ℝ) : Prop := (486900:ℝ)*x+(8235494:ℝ)*y ≤ (2659443150549:ℝ)/1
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
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308003Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308003Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308003Raw.support_0 2 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308003Raw.support_0 3 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308003Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A308003Raw.support_0 5 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A308003Raw.support_0 6 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A308003Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A308003Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A308003Raw.support_0 9 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A308003Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A308003Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A308003Raw.support_0 12 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A308003Raw.support_0 13 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A308003Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A308003Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A308003Raw.support_0 16 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A308003Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A308003Raw.support_0 18 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A308003Raw.support_0 19 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A308003Raw.support_0 20 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A308003Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A308003Raw.support_0 22 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A308003Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A308003Raw.support_0 24 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A308003Raw.support_0 25 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A308003Raw.support_0 26 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A308003Raw.support_0 27 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A308003Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308003Raw.support_0]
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
end Late768A308003CapRows
end

section
namespace Late768A308003Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A308003CapRows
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
end Late768A308003Position
end

section
namespace Late768A308003Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A308003CapRows Late768A308003Position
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
end Late768A308003Container

end

section
namespace Late768A308003Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A308003Charts.hand_0 j = hand → Late768A308003Charts.quarter_0 j = quarter → Late768A308003Raw.support_0 j t tx ty) : False := by
  apply Late768A308003Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 29 := by
    by_contra hn
    have hout : Late768A308003Charts.hand_0 j = 99 := by
      unfold Late768A308003Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A308003Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A308003Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A308003Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A308003Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A308003Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A308003Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A308003Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A308003Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A308003Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A308003Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A308003Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A308003Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A308003Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A308003Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A308003Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A308003Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A308003Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A308003Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A308003Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A308003Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A308003Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A308003Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A308003Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A308003Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A308003Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A308003Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A308003Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A308003Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A308003Raw.row_0_28 t tx ty (hs 28 hj hk)
end Late768A308003Terminal
end

section
namespace Late768A308003Exclusion
open FifthStrict FifthStrict.CircleChart Late768A308003CapRows Late768A308003Container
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
  apply Late768A308003Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A308003Charts.hand_0 j) (Late768A308003Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 29 := by
    by_contra hn
    have hout : Late768A308003Charts.hand_0 j = 99 := by
      unfold Late768A308003Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308003Charts.hand_0,Late768A308003Charts.quarter_0] using hrow)
end Late768A308003Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A308003CapRows Late768A308003Container
open scoped ENNReal
namespace FifthLate768A308003
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A308003Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans (by norm_num [FifthLate768A308003Caps.budget,U4,U4Q])
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [cap,cap_0,div_one] using FifthLate768A308003Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_1,div_one] using FifthLate768A308003Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_2,div_one] using FifthLate768A308003Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_3,div_one] using FifthLate768A308003Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_4,div_one] using FifthLate768A308003Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_5,div_one] using FifthLate768A308003Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A308003
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A308003
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A308003Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A308003
end
