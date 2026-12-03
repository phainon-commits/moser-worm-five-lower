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
namespace FifthLate768A308001
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30640, 4, 0], SHA256 bbbf98f545ec8adc73968907fa2236df4594f3bc19044216bd46676d5d7a9caf
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-1882277190845431/9007199254740992), (-3707759870452877/18014398509481984), (-28302088204063617/72057594037927936), (-3512177665228299/9007199254740992)⟩, ⟨(4785716612948041/72057594037927936), (620894324594739/9007199254740992), (437418730974971/18014398509481984), (31621886254075/1125899906842624)⟩, ⟨(-15592362852321329/36028797018963968), (-15497400486800017/36028797018963968), (1937211088987863/36028797018963968), (4143650978270827/72057594037927936)⟩, ⟨(-28803923059939135/72057594037927936), (-28511499512362975/72057594037927936), (910668380216033/18014398509481984), (1967826153955817/36028797018963968)⟩, ⟨(-6758192059982073/18014398509481984), (-6685213576874785/18014398509481984), (-10155430644153565/36028797018963968), (-10009232409755737/36028797018963968)⟩, ⟨(-1526473553348267/36028797018963968), (-2760582436857557/72057594037927936), (-10840744911613179/36028797018963968), (-10694770117701929/36028797018963968)⟩, ⟨(179556995556615/9007199254740992), (1728311103748559/72057594037927936), (956866965247939/36028797018963968), (1103579796840027/36028797018963968)⟩, ⟨(-272679213387037/562949953421312), (-4360289935996907/9007199254740992), (-2667280625261585/72057594037927936), (-1265586884658945/36028797018963968)⟩, ⟨(1528849213394191/4503599627370496), (6122332749671837/18014398509481984), (-1556615056498557/18014398509481984), (-3048776328389715/36028797018963968)⟩, ⟨(28065683053078669/72057594037927936), (28086302878644149/72057594037927936), (135632797526705/18014398509481984), (678638046050515/72057594037927936)⟩, ⟨(-31305967433583935/72057594037927936), (-31278223849203643/72057594037927936), (513613759696045/9007199254740992), (2118908823391579/36028797018963968)⟩]
def points : Fin 7 → PQ := ![((-1/2), (0)), ((-2420447/5000000), (-351271/10000000)), ((-3711039/10000000), (-69453/250000)), ((-2072337/10000000), (-972431/2500000)), ((4999999/10000000), (0)), ((778979/2000000), (75291/10000000)), ((-173639/400000), (570009/10000000))]
def triangles : Fin 7 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,1⟩, ⟨0,9,1⟩, ⟨0,9,2⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,11⟩, ⟨0,1,11⟩, ⟨0,11,3⟩, ⟨0,1,11⟩], ![⟨0,11,12⟩, ⟨0,1,12⟩, ⟨0,1,12⟩, ⟨0,1,12⟩]]
def cert (j : Fin 7) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A308001
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A308001
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3742001265713952),(-13791376340223210,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-3417015353110497,-3399621081786090),(-1030890002543833,-957752576667237)]
def sourceAngles : Fin 3 → Angle := ![Late768FastAngles.a4,Late768FastAngles.a6,Late768FastAngles.a0]
theorem angleChecks : ∀ i, AngleCheck sourceBox (sourceAngles i) i := by
  intro i
  fin_cases i
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t4⟩ <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t6⟩ <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t0⟩ <;> decide +kernel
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
end FifthLate768A308001
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def budget : ℝ := 2394390297/10000000000
theorem budget_pos : 0 ≤ budget := by norm_num [budget,U4,U4Q]
def qcross (u v : PQ) := u.1*v.2-u.2*v.1
theorem cross_plane (u v : PQ) : cross (plane u) (plane v) = (qcross u v : ℝ) := by simp [plane,cross,qcross]

noncomputable def core0 (j : Fin 7) := plane (points j)
theorem core0_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i)) (j : Fin 7) :
    core0 j ∈ convexHull ℝ (range vtx) :=
  inner (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core0_val0 : core0 0 = (⟨(-1/2),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 0 = ((-1/2),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val1 : core0 1 = (⟨(-2420447/5000000),(-351271/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-2420447/5000000),(-351271/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-3711039/10000000),(-69453/250000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-3711039/10000000),(-69453/250000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(-2072337/10000000),(-972431/2500000)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((-2072337/10000000),(-972431/2500000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(778979/2000000),(75291/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((778979/2000000),(75291/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val6 : core0 6 = (⟨(-173639/400000),(570009/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 6 = ((-173639/400000),(570009/10000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A308001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308001Cap00_u_eq : (core0 0-core0 2) = plane ((-1288961/10000000),(69453/250000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308001Cap00_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A308001Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308001Cap00_base_a : cross (core0 0-core0 2) (core0 2) = (69453/500000) := by
  rw [Late768A308001Cap00_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A308001Cap00_base_b : cross (core0 0-core0 2) (core0 0) = (69453/500000) := by
  rw [Late768A308001Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A308001Cap00_scale (x : ℂ) : (-2778120:ℝ)*(10000000*x.re)+(-1288961:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A308001Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308001Cap00_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A308001Cap00_cond : FanConditions Late768A308001Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A308001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A308001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A308001Cap00_area_val : shoelace Late768A308001Cap00_chain = (47790394184561/200000000000000) := by
  norm_num [shoelace,Late768A308001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A308001Cap00_in_half : ∀ p ∈ Late768A308001Cap00_chain, cross (core0 0-core0 2) p ≤ (69453/500000) := by
  intro p hp; simp only [Late768A308001Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308001Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2778120:ℝ)*(10000000*x.re)+(-1288961:ℝ)*(10000000*x.im) ≤ (13988011755439) := by
  let K := convexHull ℝ {x | x ∈ Late768A308001Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308001Cap00_chain at hp
    simp only [Late768A308001Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308001Cap00_chain Late768A308001Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A308001Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308001Cap00_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap00_chain])
  have g := CapGeometry.straight_cap Late768A308001Cap00_dir Late768A308001Cap00_base_a Late768A308001Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A308001Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47790394184561/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308001Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A308001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308001Cap01_u_eq : (core0 1-core0 3) = plane ((-2768557/10000000),(3538453/10000000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308001Cap01_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A308001Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308001Cap01_base_a : cross (core0 1-core0 3) (core0 3) = (18101789682929/100000000000000) := by
  rw [Late768A308001Cap01_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A308001Cap01_base_b : cross (core0 1-core0 3) (core0 1) = (18101789682929/100000000000000) := by
  rw [Late768A308001Cap01_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A308001Cap01_scale (x : ℂ) : (-3538453:ℝ)*(10000000*x.re)+(-2768557:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A308001Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308001Cap01_chain := [core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A308001Cap01_cond : FanConditions Late768A308001Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A308001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A308001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A308001Cap01_area_val : shoelace Late768A308001Cap01_chain = (22540111135347/100000000000000) := by
  norm_num [shoelace,Late768A308001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A308001Cap01_in_half : ∀ p ∈ Late768A308001Cap01_chain, cross (core0 1-core0 3) p ≤ (18101789682929/100000000000000) := by
  intro p hp; simp only [Late768A308001Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308001Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3538453:ℝ)*(10000000*x.re)+(-2768557:ℝ)*(10000000*x.im) ≤ (20909373352235) := by
  let K := convexHull ℝ {x | x ∈ Late768A308001Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308001Cap01_chain at hp
    simp only [Late768A308001Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308001Cap01_chain Late768A308001Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A308001Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308001Cap01_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap01_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap01_chain])
  have g := CapGeometry.straight_cap Late768A308001Cap01_dir Late768A308001Cap01_base_a Late768A308001Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A308001Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((22540111135347/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308001Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A308001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308001Cap02_u_eq : (core0 2-core0 3) = plane ((-819351/5000000),(277901/2500000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308001Cap02_dir : (core0 2-core0 3) ≠ 0 := by
  rw [Late768A308001Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308001Cap02_base_a : cross (core0 2-core0 3) (core0 3) = (2169429149199/25000000000000) := by
  rw [Late768A308001Cap02_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A308001Cap02_base_b : cross (core0 2-core0 3) (core0 2) = (2169429149199/25000000000000) := by
  rw [Late768A308001Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A308001Cap02_scale (x : ℂ) : (-1111604:ℝ)*(10000000*x.re)+(-1638702:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [Late768A308001Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308001Cap02_chain := [core0 3,core0 4,core0 5,core0 6,core0 0,core0 1,core0 2]
private theorem Late768A308001Cap02_cond : FanConditions Late768A308001Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A308001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A308001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A308001Cap02_area_val : shoelace Late768A308001Cap02_chain = (5975144155409/25000000000000) := by
  norm_num [shoelace,Late768A308001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A308001Cap02_in_half : ∀ p ∈ Late768A308001Cap02_chain, cross (core0 2-core0 3) p ≤ (2169429149199/25000000000000) := by
  intro p hp; simp only [Late768A308001Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308001Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1111604:ℝ)*(10000000*x.re)+(-1638702:ℝ)*(10000000*x.im) ≤ (8764369293524) := by
  let K := convexHull ℝ {x | x ∈ Late768A308001Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308001Cap02_chain at hp
    simp only [Late768A308001Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308001Cap02_chain Late768A308001Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A308001Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308001Cap02_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap02_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap02_chain])
  have g := CapGeometry.straight_cap Late768A308001Cap02_dir Late768A308001Cap02_base_a Late768A308001Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A308001Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((5975144155409/25000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308001Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A308001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308001Cap03_u_eq : (core0 2-core0 4) = plane ((-4355519/5000000),(-69453/250000)) := by
  rw [core0_val2,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308001Cap03_dir : (core0 2-core0 4) ≠ 0 := by
  rw [Late768A308001Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308001Cap03_base_a : cross (core0 2-core0 4) (core0 4) = (347264930547/2500000000000) := by
  rw [Late768A308001Cap03_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A308001Cap03_base_b : cross (core0 2-core0 4) (core0 2) = (347264930547/2500000000000) := by
  rw [Late768A308001Cap03_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A308001Cap03_scale (x : ℂ) : (2778120:ℝ)*(10000000*x.re)+(-8711038:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 4) x := by
  rw [Late768A308001Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308001Cap03_chain := [core0 4,core0 5,core0 6,core0 0,core0 1,core0 2]
private theorem Late768A308001Cap03_cond : FanConditions Late768A308001Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A308001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A308001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A308001Cap03_area_val : shoelace Late768A308001Cap03_chain = (52445965247/312500000000) := by
  norm_num [shoelace,Late768A308001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A308001Cap03_in_half : ∀ p ∈ Late768A308001Cap03_chain, cross (core0 2-core0 4) p ≤ (347264930547/2500000000000) := by
  intro p hp; simp only [Late768A308001Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308001Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (2778120:ℝ)*(10000000*x.re)+(-8711038:ℝ)*(10000000*x.im) ≤ (28212985403800) := by
  let K := convexHull ℝ {x | x ∈ Late768A308001Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308001Cap03_chain at hp
    simp only [Late768A308001Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308001Cap03_chain Late768A308001Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A308001Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308001Cap03_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap03_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap03_chain])
  have g := CapGeometry.straight_cap Late768A308001Cap03_dir Late768A308001Cap03_base_a Late768A308001Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A308001Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((52445965247/312500000000):ℝ)) flo budget_pos upper
  rw [Late768A308001Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A308001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308001Cap04_u_eq : (core0 3-core0 4) = plane ((-442021/625000),(-972431/2500000)) := by
  rw [core0_val3,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308001Cap04_dir : (core0 3-core0 4) ≠ 0 := by
  rw [Late768A308001Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308001Cap04_base_a : cross (core0 3-core0 4) (core0 4) = (4862154027569/25000000000000) := by
  rw [Late768A308001Cap04_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A308001Cap04_base_b : cross (core0 3-core0 4) (core0 3) = (4862154027569/25000000000000) := by
  rw [Late768A308001Cap04_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A308001Cap04_scale (x : ℂ) : (3889724:ℝ)*(10000000*x.re)+(-7072336:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 3-core0 4) x := by
  rw [Late768A308001Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308001Cap04_chain := [core0 4,core0 5,core0 6,core0 0,core0 1,core0 2,core0 3]
private theorem Late768A308001Cap04_cond : FanConditions Late768A308001Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A308001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A308001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A308001Cap04_area_val : shoelace Late768A308001Cap04_chain = (5975144155409/25000000000000) := by
  norm_num [shoelace,Late768A308001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A308001Cap04_in_half : ∀ p ∈ Late768A308001Cap04_chain, cross (core0 3-core0 4) p ≤ (4862154027569/25000000000000) := by
  intro p hp; simp only [Late768A308001Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308001Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3889724:ℝ)*(10000000*x.re)+(-7072336:ℝ)*(10000000*x.im) ≤ (19535268807004) := by
  let K := convexHull ℝ {x | x ∈ Late768A308001Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308001Cap04_chain at hp
    simp only [Late768A308001Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308001Cap04_chain Late768A308001Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A308001Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308001Cap04_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap04_chain])
  have memB : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap04_chain])
  have g := CapGeometry.straight_cap Late768A308001Cap04_dir Late768A308001Cap04_base_a Late768A308001Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A308001Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((5975144155409/25000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308001Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A308001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A308001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A308001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A308001Cap05_u_eq : (core0 5-core0 6) = plane ((823587/1000000),(-247359/5000000)) := by
  rw [core0_val5,core0_val6]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A308001Cap05_dir : (core0 5-core0 6) ≠ 0 := by
  rw [Late768A308001Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A308001Cap05_base_a : cross (core0 5-core0 6) (core0 6) = (127348077639/5000000000000) := by
  rw [Late768A308001Cap05_u_eq,core0_val6]; norm_num [plane,cross]
private theorem Late768A308001Cap05_base_b : cross (core0 5-core0 6) (core0 5) = (127348077639/5000000000000) := by
  rw [Late768A308001Cap05_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A308001Cap05_scale (x : ℂ) : (494718:ℝ)*(10000000*x.re)+(8235870:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 5-core0 6) x := by
  rw [Late768A308001Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A308001Cap05_chain := [core0 6,core0 0,core0 1,core0 2,core0 3,core0 4,core0 5]
private theorem Late768A308001Cap05_cond : FanConditions Late768A308001Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A308001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A308001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A308001Cap05_area_val : shoelace Late768A308001Cap05_chain = (5975144155409/25000000000000) := by
  norm_num [shoelace,Late768A308001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A308001Cap05_in_half : ∀ p ∈ Late768A308001Cap05_chain, cross (core0 5-core0 6) p ≤ (127348077639/5000000000000) := by
  intro p hp; simp only [Late768A308001Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A308001Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (494718:ℝ)*(10000000*x.re)+(8235870:ℝ)*(10000000*x.im) ≤ (2633614249508) := by
  let K := convexHull ℝ {x | x ∈ Late768A308001Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A308001Cap05_chain at hp
    simp only [Late768A308001Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A308001Cap05_chain Late768A308001Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A308001Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A308001Cap05_area_val] at flo
  have memA : core0 6 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap05_chain])
  have memB : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A308001Cap05_chain])
  have g := CapGeometry.straight_cap Late768A308001Cap05_dir Late768A308001Cap05_base_a Late768A308001Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A308001Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((5975144155409/25000000000000):ℝ)) flo budget_pos upper
  rw [Late768A308001Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A308001Caps
end

section
namespace Late768A308001OuterData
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
-- source cell 270, route 8951-0-8, SHA256 bbbf98f545ec8adc73968907fa2236df4594f3bc19044216bd46676d5d7a9caf, outer precision 32
def data_0_0 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 8764369293524, 19535268807004, 2633614249508, 1, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 8764369293524, 19535268807004, 2633614249508, 1, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -1506509, -2531385, -1163425, -2527714, 2467707, 447488, 8764369293524, 19535268807004, 2633614249508, 1, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-1111604, -1638702, 2778120, -8711038, 494718, 8235870, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8764369293524, 28212985403800, 2633614249508, 1, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 13988011755439, 19535268807004, 2633614249508, 1, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 8764369293524, 19535268807004, 2633614249508, 1, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-1111604, -1638702, 2778120, -8711038, 494718, 8235870, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 8764369293524, 28212985403800, 2633614249508, 1, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 13988011755439, 19535268807004, 2633614249508, 1, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 13988011755439, 19535268807004, 2633614249508, 1, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 8764369293524, 19535268807004, 2633614249508, 1, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 8764369293524, 19535268807004, 2633614249508, 1, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8764369293524, 19535268807004, 2633614249508, 1, 0, 4⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 13988011755439, 19535268807004, 2633614249508, 1, 1, 4⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-3538453, -2768557, 3889724, -7072336, 494718, 8235870, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 20909373352235, 19535268807004, 2633614249508, 1, 1, 2⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 8764369293524, 19535268807004, 2633614249508, 1, 0, 8⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1111604, -1638702, 2778120, -8711038, 494718, 8235870, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 8764369293524, 28212985403800, 2633614249508, 1, 1, 8⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13988011755439, 19535268807004, 2633614249508, 1, 1, 4⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13988011755439, 19535268807004, 2633614249508, 1, 1, 2⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 8764369293524, 19535268807004, 2633614249508, 1, 0, 4⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1111604, -1638702, 2778120, -8711038, 494718, 8235870, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 8764369293524, 28212985403800, 2633614249508, 1, 1, 4⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 13988011755439, 19535268807004, 2633614249508, 1, 2, 4⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 13988011755439, 19535268807004, 2633614249508, 1, 3, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 8764369293524, 19535268807004, 2633614249508, 1, 0, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8764369293524, 19535268807004, 2633614249508, 1, 2, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8764369293524, 19535268807004, 2633614249508, 1, 6, 8⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8764369293524, 19535268807004, 2633614249508, 1, 7, 8⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 8764369293524, 19535268807004, 2633614249508, 1, 0, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-2778120, -1288961, 3889724, -7072336, 494718, 8235870, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 13988011755439, 19535268807004, 2633614249508, 1, 1, 4⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1111604, -1638702, 3889724, -7072336, 494718, 8235870, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 8764369293524, 19535268807004, 2633614249508, 1, 1, 2⟩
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
end Late768A308001OuterData
end

section
namespace FifthLate768A308001AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (75100200247206797430165008:ℝ)+(-425879172338555660085397920:ℝ)*t+(-1098968035466091979132577776:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (75100200247206797430165008:ℝ) (-425879172338555660085397920:ℝ) (-1098968035466091979132577776:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (17955194091775003625627312:ℝ)+(178183940170005488605865472:ℝ)*t+(-1041823029310660185328040080:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (17955194091775003625627312:ℝ) (178183940170005488605865472:ℝ) (-1041823029310660185328040080:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-123771927633512734186169728:ℝ)+(849213089694882342107283840:ℝ)*t+(-900095907585372447516243040:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-123771927633512734186169728:ℝ) (849213089694882342107283840:ℝ) (-900095907585372447516243040:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-133967755343348867247682336:ℝ)+(889944846718797784779100704:ℝ)*t+(-888453962367474408092531968:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-133967755343348867247682336:ℝ) (889944846718797784779100704:ℝ) (-888453962367474408092531968:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-575601853964597770918181288:ℝ)+(2384879278498450995606308784:ℝ)*t+(-1417426862650325817688845656:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-575601853964597770918181288:ℝ) (2384879278498450995606308784:ℝ) (-1417426862650325817688845656:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (87036721843398531570853760:ℝ)+(270540655852403695472207520:ℝ)*t+(-1110904557062283713273266528:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (87036721843398531570853760:ℝ) (270540655852403695472207520:ℝ) (-1110904557062283713273266528:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-73702003411489653833389120:ℝ)+(771458096013138612698549280:ℝ)*t+(-948719714299333621506825184:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-73702003411489653833389120:ℝ) (771458096013138612698549280:ℝ) (-948719714299333621506825184:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-548132686247487071542547144:ℝ)+(1928756083415098651398473952:ℝ)*t+(-1444896030367436517064479800:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-548132686247487071542547144:ℝ) (1928756083415098651398473952:ℝ) (-1444896030367436517064479800:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1245225651431107380505734248:ℝ)+(2382907180114261132570125792:ℝ)*t+(-747803065183816208101292696:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1245225651431107380505734248:ℝ) (2382907180114261132570125792:ℝ) (-747803065183816208101292696:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (68964660444855503036274176:ℝ)+(550428947854308764135691264:ℝ)*t+(-1092832495663740684738686944:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (68964660444855503036274176:ℝ) (550428947854308764135691264:ℝ) (-1092832495663740684738686944:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-260736424071051211327572736:ℝ)+(1036387324674905732382293856:ℝ)*t+(-763131411147833970374840032:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-260736424071051211327572736:ℝ) (1036387324674905732382293856:ℝ) (-763131411147833970374840032:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (1176385353211918732132640:ℝ)+(536912958851328698628199392:ℝ)*t+(-1025044220572097100434545408:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (1176385353211918732132640:ℝ) (536912958851328698628199392:ℝ) (-1025044220572097100434545408:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-323947092301516927227407960:ℝ)+(2176146114345459561392085504:ℝ)*t+(-1669081624313406661379618984:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-323947092301516927227407960:ℝ) (2176146114345459561392085504:ℝ) (-1669081624313406661379618984:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-541810434540379974915823896:ℝ)+(3082303898435362049456516640:ℝ)*t+(-2217805199938844330423447352:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-541810434540379974915823896:ℝ) (3082303898435362049456516640:ℝ) (-2217805199938844330423447352:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (24546890996079740454101312:ℝ)+(36106142140066193052572832:ℝ)*t+(-1048414726214964922156514080:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (24546890996079740454101312:ℝ) (36106142140066193052572832:ℝ) (-1048414726214964922156514080:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-75883211650552862597684032:ℝ)+(776378095123727419552890336:ℝ)*t+(-946538506060270412742530272:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-75883211650552862597684032:ℝ) (776378095123727419552890336:ℝ) (-946538506060270412742530272:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-414072382500468259910427800:ℝ)+(2244656906490929502783878736:ℝ)*t+(-1578956334114455328696599144:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-414072382500468259910427800:ℝ) (2244656906490929502783878736:ℝ) (-1578956334114455328696599144:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-414072382500468259910427800:ℝ)+(2244656906490929502783878736:ℝ)*t+(-1578956334114455328696599144:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-414072382500468259910427800:ℝ) (2244656906490929502783878736:ℝ) (-1578956334114455328696599144:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (100049062015315739491696544:ℝ)+(101562289256840095998149472:ℝ)*t+(-1123916897234200921194109312:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (100049062015315739491696544:ℝ) (101562289256840095998149472:ℝ) (-1123916897234200921194109312:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-24279969141464797067336224:ℝ)+(642529766906197634179374048:ℝ)*t+(-998141748569358478272878080:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-24279969141464797067336224:ℝ) (642529766906197634179374048:ℝ) (-998141748569358478272878080:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-836984832122312580387586784:ℝ)+(2270786695837355005603717680:ℝ)*t+(-1156043884492611008219440160:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-836984832122312580387586784:ℝ) (2270786695837355005603717680:ℝ) (-1156043884492611008219440160:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1145473685385632809078827872:ℝ)+(2457977623385055903959279760:ℝ)*t+(-847555031229290779528199072:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1145473685385632809078827872:ℝ) (2457977623385055903959279760:ℝ) (-847555031229290779528199072:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (101531453065513089037754816:ℝ)+(383574912525013190280092352:ℝ)*t+(-1125399288284398270740167584:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (101531453065513089037754816:ℝ) (383574912525013190280092352:ℝ) (-1125399288284398270740167584:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-191241015007795675597246624:ℝ)+(956463863144107849983412896:ℝ)*t+(-832626820211089506105166144:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-191241015007795675597246624:ℝ) (956463863144107849983412896:ℝ) (-832626820211089506105166144:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-191241015007795675597246624:ℝ)+(956463863144107849983412896:ℝ)*t+(-832626820211089506105166144:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-191241015007795675597246624:ℝ) (956463863144107849983412896:ℝ) (-832626820211089506105166144:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-706549883116788308674735360:ℝ)+(1090968325643903713867986528:ℝ)*t+(-317317952102096873027677408:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-706549883116788308674735360:ℝ) (1090968325643903713867986528:ℝ) (-317317952102096873027677408:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (33550245212509266082786880:ℝ)+(389231931014691435647057952:ℝ)*t+(-1057418080431394447785199648:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (33550245212509266082786880:ℝ) (389231931014691435647057952:ℝ) (-1057418080431394447785199648:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-179224241537307852758869592:ℝ)+(1968281807461824567999223584:ℝ)*t+(-1813804475077615735848157352:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-179224241537307852758869592:ℝ) (1968281807461824567999223584:ℝ) (-1813804475077615735848157352:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-181781278257381070863610912:ℝ)+(1099223541400327736139145152:ℝ)*t+(-842086556961504110838801856:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-181781278257381070863610912:ℝ) (1099223541400327736139145152:ℝ) (-842086556961504110838801856:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A308001AngularRows
end

section
namespace Late768A308001Charts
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
 | 0 => (75100200247206797430165008:ℝ)+(-425879172338555660085397920:ℝ)*t+(-1098968035466091979132577776:ℝ)*t^2
 | 1 => (17955194091775003625627312:ℝ)+(178183940170005488605865472:ℝ)*t+(-1041823029310660185328040080:ℝ)*t^2
 | 2 => (-123771927633512734186169728:ℝ)+(849213089694882342107283840:ℝ)*t+(-900095907585372447516243040:ℝ)*t^2
 | 3 => (-133967755343348867247682336:ℝ)+(889944846718797784779100704:ℝ)*t+(-888453962367474408092531968:ℝ)*t^2
 | 4 => (-575601853964597770918181288:ℝ)+(2384879278498450995606308784:ℝ)*t+(-1417426862650325817688845656:ℝ)*t^2
 | 5 => (87036721843398531570853760:ℝ)+(270540655852403695472207520:ℝ)*t+(-1110904557062283713273266528:ℝ)*t^2
 | 6 => (-73702003411489653833389120:ℝ)+(771458096013138612698549280:ℝ)*t+(-948719714299333621506825184:ℝ)*t^2
 | 7 => (-548132686247487071542547144:ℝ)+(1928756083415098651398473952:ℝ)*t+(-1444896030367436517064479800:ℝ)*t^2
 | 8 => (-1245225651431107380505734248:ℝ)+(2382907180114261132570125792:ℝ)*t+(-747803065183816208101292696:ℝ)*t^2
 | 9 => (68964660444855503036274176:ℝ)+(550428947854308764135691264:ℝ)*t+(-1092832495663740684738686944:ℝ)*t^2
 | 10 => (-260736424071051211327572736:ℝ)+(1036387324674905732382293856:ℝ)*t+(-763131411147833970374840032:ℝ)*t^2
 | 11 => (1176385353211918732132640:ℝ)+(536912958851328698628199392:ℝ)*t+(-1025044220572097100434545408:ℝ)*t^2
 | 12 => (-323947092301516927227407960:ℝ)+(2176146114345459561392085504:ℝ)*t+(-1669081624313406661379618984:ℝ)*t^2
 | 13 => (-541810434540379974915823896:ℝ)+(3082303898435362049456516640:ℝ)*t+(-2217805199938844330423447352:ℝ)*t^2
 | 14 => (24546890996079740454101312:ℝ)+(36106142140066193052572832:ℝ)*t+(-1048414726214964922156514080:ℝ)*t^2
 | 15 => (-75883211650552862597684032:ℝ)+(776378095123727419552890336:ℝ)*t+(-946538506060270412742530272:ℝ)*t^2
 | 16 => (-414072382500468259910427800:ℝ)+(2244656906490929502783878736:ℝ)*t+(-1578956334114455328696599144:ℝ)*t^2
 | 17 => (-414072382500468259910427800:ℝ)+(2244656906490929502783878736:ℝ)*t+(-1578956334114455328696599144:ℝ)*t^2
 | 18 => (100049062015315739491696544:ℝ)+(101562289256840095998149472:ℝ)*t+(-1123916897234200921194109312:ℝ)*t^2
 | 19 => (-24279969141464797067336224:ℝ)+(642529766906197634179374048:ℝ)*t+(-998141748569358478272878080:ℝ)*t^2
 | 20 => (-836984832122312580387586784:ℝ)+(2270786695837355005603717680:ℝ)*t+(-1156043884492611008219440160:ℝ)*t^2
 | 21 => (-1145473685385632809078827872:ℝ)+(2457977623385055903959279760:ℝ)*t+(-847555031229290779528199072:ℝ)*t^2
 | 22 => (101531453065513089037754816:ℝ)+(383574912525013190280092352:ℝ)*t+(-1125399288284398270740167584:ℝ)*t^2
 | 23 => (-191241015007795675597246624:ℝ)+(956463863144107849983412896:ℝ)*t+(-832626820211089506105166144:ℝ)*t^2
 | 24 => (-191241015007795675597246624:ℝ)+(956463863144107849983412896:ℝ)*t+(-832626820211089506105166144:ℝ)*t^2
 | 25 => (-706549883116788308674735360:ℝ)+(1090968325643903713867986528:ℝ)*t+(-317317952102096873027677408:ℝ)*t^2
 | 26 => (33550245212509266082786880:ℝ)+(389231931014691435647057952:ℝ)*t+(-1057418080431394447785199648:ℝ)*t^2
 | 27 => (-179224241537307852758869592:ℝ)+(1968281807461824567999223584:ℝ)*t+(-1813804475077615735848157352:ℝ)*t^2
 | 28 => (-181781278257381070863610912:ℝ)+(1099223541400327736139145152:ℝ)*t+(-842086556961504110838801856:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (75100200247206797430165008:ℝ)+(-425879172338555660085397920:ℝ)*t+(-1098968035466091979132577776:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (17955194091775003625627312:ℝ)+(178183940170005488605865472:ℝ)*t+(-1041823029310660185328040080:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-123771927633512734186169728:ℝ)+(849213089694882342107283840:ℝ)*t+(-900095907585372447516243040:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-133967755343348867247682336:ℝ)+(889944846718797784779100704:ℝ)*t+(-888453962367474408092531968:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A308001AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-575601853964597770918181288:ℝ)+(2384879278498450995606308784:ℝ)*t+(-1417426862650325817688845656:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A308001AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (87036721843398531570853760:ℝ)+(270540655852403695472207520:ℝ)*t+(-1110904557062283713273266528:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-73702003411489653833389120:ℝ)+(771458096013138612698549280:ℝ)*t+(-948719714299333621506825184:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-548132686247487071542547144:ℝ)+(1928756083415098651398473952:ℝ)*t+(-1444896030367436517064479800:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-1245225651431107380505734248:ℝ)+(2382907180114261132570125792:ℝ)*t+(-747803065183816208101292696:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (68964660444855503036274176:ℝ)+(550428947854308764135691264:ℝ)*t+(-1092832495663740684738686944:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-260736424071051211327572736:ℝ)+(1036387324674905732382293856:ℝ)*t+(-763131411147833970374840032:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 11 (by decide) (by decide)
    change (1176385353211918732132640:ℝ)+(536912958851328698628199392:ℝ)*t+(-1025044220572097100434545408:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-323947092301516927227407960:ℝ)+(2176146114345459561392085504:ℝ)*t+(-1669081624313406661379618984:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 13 (by decide) (by decide)
      change (-541810434540379974915823896:ℝ)+(3082303898435362049456516640:ℝ)*t+(-2217805199938844330423447352:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_13 t (by linarith) (by linarith)
      linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 14 (by decide) (by decide)
    change (24546890996079740454101312:ℝ)+(36106142140066193052572832:ℝ)*t+(-1048414726214964922156514080:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_14 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 15 (by decide) (by decide)
      change (-75883211650552862597684032:ℝ)+(776378095123727419552890336:ℝ)*t+(-946538506060270412742530272:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_15 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 16 (by decide) (by decide)
        change (-414072382500468259910427800:ℝ)+(2244656906490929502783878736:ℝ)*t+(-1578956334114455328696599144:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_16 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 17 (by decide) (by decide)
        change (-414072382500468259910427800:ℝ)+(2244656906490929502783878736:ℝ)*t+(-1578956334114455328696599144:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_17 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 18 (by decide) (by decide)
    change (100049062015315739491696544:ℝ)+(101562289256840095998149472:ℝ)*t+(-1123916897234200921194109312:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_18 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 19 (by decide) (by decide)
      change (-24279969141464797067336224:ℝ)+(642529766906197634179374048:ℝ)*t+(-998141748569358478272878080:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_19 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 20 (by decide) (by decide)
        change (-836984832122312580387586784:ℝ)+(2270786695837355005603717680:ℝ)*t+(-1156043884492611008219440160:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_20 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-1145473685385632809078827872:ℝ)+(2457977623385055903959279760:ℝ)*t+(-847555031229290779528199072:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 22 (by decide) (by decide)
    change (101531453065513089037754816:ℝ)+(383574912525013190280092352:ℝ)*t+(-1125399288284398270740167584:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_22 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 23 (by decide) (by decide)
      change (-191241015007795675597246624:ℝ)+(956463863144107849983412896:ℝ)*t+(-832626820211089506105166144:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_23 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 24 (by decide) (by decide)
        change (-191241015007795675597246624:ℝ)+(956463863144107849983412896:ℝ)*t+(-832626820211089506105166144:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_24 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-706549883116788308674735360:ℝ)+(1090968325643903713867986528:ℝ)*t+(-317317952102096873027677408:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A308001AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 26 (by decide) (by decide)
    change (33550245212509266082786880:ℝ)+(389231931014691435647057952:ℝ)*t+(-1057418080431394447785199648:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A308001AngularRows.row_0_26 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 27 (by decide) (by decide)
      change (-179224241537307852758869592:ℝ)+(1968281807461824567999223584:ℝ)*t+(-1813804475077615735848157352:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_27 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-181781278257381070863610912:ℝ)+(1099223541400327736139145152:ℝ)*t+(-842086556961504110838801856:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A308001AngularRows.row_0_28 t (by linarith) (by linarith)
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
end Late768A308001Charts
end

section
namespace Late768A308001Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1506509:ℝ)+(-1638702:ℝ)*(-2531385:ℝ))+2*t*(-(-1111604:ℝ)*(-2531385:ℝ)+(-1638702:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(2323265:ℝ)+(-7072336:ℝ)*(-1619156:ℝ))+2*t*(-(3889724:ℝ)*(-1619156:ℝ)+(-7072336:ℝ)*(2323265:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(-880095:ℝ)+(8235870:ℝ)*(1836895:ℝ))+2*t*(-(494718:ℝ)*(1836895:ℝ)+(8235870:ℝ)*(-880095:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 1 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1506509:ℝ)+(-1638702:ℝ)*(-2531385:ℝ))+2*t*(-(-1111604:ℝ)*(-2531385:ℝ)+(-1638702:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(89255:ℝ)+(-7072336:ℝ)*(-2374877:ℝ))+2*t*(-(3889724:ℝ)*(-2374877:ℝ)+(-7072336:ℝ)*(89255:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(342930:ℝ)+(8235870:ℝ)*(1514090:ℝ))+2*t*(-(494718:ℝ)*(1514090:ℝ)+(8235870:ℝ)*(342930:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 2 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1506509:ℝ)+(-1638702:ℝ)*(-2531385:ℝ))+2*t*(-(-1111604:ℝ)*(-2531385:ℝ)+(-1638702:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-1163425:ℝ)+(-7072336:ℝ)*(-2527714:ℝ))+2*t*(-(3889724:ℝ)*(-2527714:ℝ)+(-7072336:ℝ)*(-1163425:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2467707:ℝ)+(8235870:ℝ)*(447488:ℝ))+2*t*(-(494718:ℝ)*(447488:ℝ)+(8235870:ℝ)*(2467707:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 3 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1506509:ℝ)+(-1638702:ℝ)*(-2531385:ℝ))+2*t*(-(-1111604:ℝ)*(-2531385:ℝ)+(-1638702:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1506509:ℝ)+(-8711038:ℝ)*(-2531385:ℝ))+2*t*(-(2778120:ℝ)*(-2531385:ℝ)+(-8711038:ℝ)*(-1506509:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28212985403800:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2467707:ℝ)+(8235870:ℝ)*(447488:ℝ))+2*t*(-(494718:ℝ)*(447488:ℝ)+(8235870:ℝ)*(2467707:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 4 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1198025:ℝ)+(-1288961:ℝ)*(1882341:ℝ))+2*t*(-(-2778120:ℝ)*(1882341:ℝ)+(-1288961:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-1506509:ℝ)+(-7072336:ℝ)*(-2531385:ℝ))+2*t*(-(3889724:ℝ)*(-2531385:ℝ)+(-7072336:ℝ)*(-1506509:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2467707:ℝ)+(8235870:ℝ)*(447488:ℝ))+2*t*(-(494718:ℝ)*(447488:ℝ)+(8235870:ℝ)*(2467707:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 5 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1882341:ℝ)+(-1638702:ℝ)*(-1198025:ℝ))+2*t*(-(-1111604:ℝ)*(-1198025:ℝ)+(-1638702:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(2531385:ℝ)+(-7072336:ℝ)*(-1506509:ℝ))+2*t*(-(3889724:ℝ)*(-1506509:ℝ)+(-7072336:ℝ)*(2531385:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1619156:ℝ)+(8235870:ℝ)*(2323265:ℝ))+2*t*(-(494718:ℝ)*(2323265:ℝ)+(8235870:ℝ)*(1619156:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 6 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1882341:ℝ)+(-1638702:ℝ)*(-1198025:ℝ))+2*t*(-(-1111604:ℝ)*(-1198025:ℝ)+(-1638702:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1882341:ℝ)+(-8711038:ℝ)*(-1198025:ℝ))+2*t*(-(2778120:ℝ)*(-1198025:ℝ)+(-8711038:ℝ)*(-1882341:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28212985403800:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1619156:ℝ)+(8235870:ℝ)*(2323265:ℝ))+2*t*(-(494718:ℝ)*(2323265:ℝ)+(8235870:ℝ)*(1619156:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 7 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-447488:ℝ)+(-1288961:ℝ)*(2467707:ℝ))+2*t*(-(-2778120:ℝ)*(2467707:ℝ)+(-1288961:ℝ)*(-447488:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-1882341:ℝ)+(-7072336:ℝ)*(-1198025:ℝ))+2*t*(-(3889724:ℝ)*(-1198025:ℝ)+(-7072336:ℝ)*(-1882341:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1619156:ℝ)+(8235870:ℝ)*(2323265:ℝ))+2*t*(-(494718:ℝ)*(2323265:ℝ)+(8235870:ℝ)*(1619156:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 8 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-447488:ℝ)+(-1288961:ℝ)*(2467707:ℝ))+2*t*(-(-2778120:ℝ)*(2467707:ℝ)+(-1288961:ℝ)*(-447488:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-1882341:ℝ)+(-7072336:ℝ)*(-1198025:ℝ))+2*t*(-(3889724:ℝ)*(-1198025:ℝ)+(-7072336:ℝ)*(-1882341:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2527714:ℝ)+(8235870:ℝ)*(-1163425:ℝ))+2*t*(-(494718:ℝ)*(-1163425:ℝ)+(8235870:ℝ)*(2527714:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 9 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-2467707:ℝ)+(-1638702:ℝ)*(-447488:ℝ))+2*t*(-(-1111604:ℝ)*(-447488:ℝ)+(-1638702:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(1198025:ℝ)+(-7072336:ℝ)*(-1882341:ℝ))+2*t*(-(3889724:ℝ)*(-1882341:ℝ)+(-7072336:ℝ)*(1198025:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1506509:ℝ)+(8235870:ℝ)*(2531385:ℝ))+2*t*(-(494718:ℝ)*(2531385:ℝ)+(8235870:ℝ)*(1506509:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 10 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-2323265:ℝ)+(-1638702:ℝ)*(1619156:ℝ))+2*t*(-(-1111604:ℝ)*(1619156:ℝ)+(-1638702:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-2467707:ℝ)+(-7072336:ℝ)*(-447488:ℝ))+2*t*(-(3889724:ℝ)*(-447488:ℝ)+(-7072336:ℝ)*(-2467707:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1506509:ℝ)+(8235870:ℝ)*(2531385:ℝ))+2*t*(-(494718:ℝ)*(2531385:ℝ)+(8235870:ℝ)*(1506509:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 11 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1619156:ℝ)+(-1638702:ℝ)*(-2323265:ℝ))+2*t*(-(-1111604:ℝ)*(-2323265:ℝ)+(-1638702:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(447488:ℝ)+(-7072336:ℝ)*(-2467707:ℝ))+2*t*(-(3889724:ℝ)*(-2467707:ℝ)+(-7072336:ℝ)*(447488:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1882341:ℝ)+(8235870:ℝ)*(1198025:ℝ))+2*t*(-(494718:ℝ)*(1198025:ℝ)+(8235870:ℝ)*(1882341:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 12 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-2531385:ℝ)+(-1288961:ℝ)*(1506509:ℝ))+2*t*(-(-2778120:ℝ)*(1506509:ℝ)+(-1288961:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-1619156:ℝ)+(-7072336:ℝ)*(-2323265:ℝ))+2*t*(-(3889724:ℝ)*(-2323265:ℝ)+(-7072336:ℝ)*(-1619156:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1882341:ℝ)+(8235870:ℝ)*(1198025:ℝ))+2*t*(-(494718:ℝ)*(1198025:ℝ)+(8235870:ℝ)*(1882341:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 13 => ((1:ℝ)*((1-t^2)*((-3538453:ℝ)*(-2531385:ℝ)+(-2768557:ℝ)*(1506509:ℝ))+2*t*(-(-3538453:ℝ)*(1506509:ℝ)+(-2768557:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3538453:ℝ)*tx+(-2768557:ℝ)*ty)) ≤ (20909373352235:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-1619156:ℝ)+(-7072336:ℝ)*(-2323265:ℝ))+2*t*(-(3889724:ℝ)*(-2323265:ℝ)+(-7072336:ℝ)*(-1619156:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1882341:ℝ)+(8235870:ℝ)*(1198025:ℝ))+2*t*(-(494718:ℝ)*(1198025:ℝ)+(8235870:ℝ)*(1882341:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 14 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1198025:ℝ)+(-1638702:ℝ)*(-1882341:ℝ))+2*t*(-(-1111604:ℝ)*(-1882341:ℝ)+(-1638702:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(342930:ℝ)+(-7072336:ℝ)*(-1514090:ℝ))+2*t*(-(3889724:ℝ)*(-1514090:ℝ)+(-7072336:ℝ)*(342930:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(89255:ℝ)+(8235870:ℝ)*(2374877:ℝ))+2*t*(-(494718:ℝ)*(2374877:ℝ)+(8235870:ℝ)*(89255:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 15 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1198025:ℝ)+(-1638702:ℝ)*(-1882341:ℝ))+2*t*(-(-1111604:ℝ)*(-1882341:ℝ)+(-1638702:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-1198025:ℝ)+(-8711038:ℝ)*(-1882341:ℝ))+2*t*(-(2778120:ℝ)*(-1882341:ℝ)+(-8711038:ℝ)*(-1198025:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28212985403800:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2323265:ℝ)+(8235870:ℝ)*(1619156:ℝ))+2*t*(-(494718:ℝ)*(1619156:ℝ)+(8235870:ℝ)*(2323265:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 16 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1506509:ℝ)+(-1288961:ℝ)*(2531385:ℝ))+2*t*(-(-2778120:ℝ)*(2531385:ℝ)+(-1288961:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-1198025:ℝ)+(-7072336:ℝ)*(-1882341:ℝ))+2*t*(-(3889724:ℝ)*(-1882341:ℝ)+(-7072336:ℝ)*(-1198025:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2323265:ℝ)+(8235870:ℝ)*(1619156:ℝ))+2*t*(-(494718:ℝ)*(1619156:ℝ)+(8235870:ℝ)*(2323265:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 17 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1506509:ℝ)+(-1288961:ℝ)*(2531385:ℝ))+2*t*(-(-2778120:ℝ)*(2531385:ℝ)+(-1288961:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-1198025:ℝ)+(-7072336:ℝ)*(-1882341:ℝ))+2*t*(-(3889724:ℝ)*(-1882341:ℝ)+(-7072336:ℝ)*(-1198025:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2323265:ℝ)+(8235870:ℝ)*(1619156:ℝ))+2*t*(-(494718:ℝ)*(1619156:ℝ)+(8235870:ℝ)*(2323265:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 18 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-2531385:ℝ)+(-1638702:ℝ)*(-1506509:ℝ))+2*t*(-(-1111604:ℝ)*(-1506509:ℝ)+(-1638702:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(1882341:ℝ)+(-7072336:ℝ)*(-1198025:ℝ))+2*t*(-(3889724:ℝ)*(-1198025:ℝ)+(-7072336:ℝ)*(1882341:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(447488:ℝ)+(8235870:ℝ)*(2467707:ℝ))+2*t*(-(494718:ℝ)*(2467707:ℝ)+(8235870:ℝ)*(447488:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 19 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-2531385:ℝ)+(-1638702:ℝ)*(-1506509:ℝ))+2*t*(-(-1111604:ℝ)*(-1506509:ℝ)+(-1638702:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2778120:ℝ)*(-2531385:ℝ)+(-8711038:ℝ)*(-1506509:ℝ))+2*t*(-(2778120:ℝ)*(-1506509:ℝ)+(-8711038:ℝ)*(-2531385:ℝ))+(1+t^2)*((2778120:ℝ)*tx+(-8711038:ℝ)*ty)) ≤ (28212985403800:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(447488:ℝ)+(8235870:ℝ)*(2467707:ℝ))+2*t*(-(494718:ℝ)*(2467707:ℝ)+(8235870:ℝ)*(447488:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 20 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1619156:ℝ)+(-1288961:ℝ)*(2323265:ℝ))+2*t*(-(-2778120:ℝ)*(2323265:ℝ)+(-1288961:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-2531385:ℝ)+(-7072336:ℝ)*(-1506509:ℝ))+2*t*(-(3889724:ℝ)*(-1506509:ℝ)+(-7072336:ℝ)*(-2531385:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1514090:ℝ)+(8235870:ℝ)*(342930:ℝ))+2*t*(-(494718:ℝ)*(342930:ℝ)+(8235870:ℝ)*(1514090:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 21 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1619156:ℝ)+(-1288961:ℝ)*(2323265:ℝ))+2*t*(-(-2778120:ℝ)*(2323265:ℝ)+(-1288961:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-2531385:ℝ)+(-7072336:ℝ)*(-1506509:ℝ))+2*t*(-(3889724:ℝ)*(-1506509:ℝ)+(-7072336:ℝ)*(-2531385:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1882341:ℝ)+(8235870:ℝ)*(-1198025:ℝ))+2*t*(-(494718:ℝ)*(-1198025:ℝ)+(8235870:ℝ)*(1882341:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 22 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-2323265:ℝ)+(-1638702:ℝ)*(-1619156:ℝ))+2*t*(-(-1111604:ℝ)*(-1619156:ℝ)+(-1638702:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(1506509:ℝ)+(-7072336:ℝ)*(-2531385:ℝ))+2*t*(-(3889724:ℝ)*(-2531385:ℝ)+(-7072336:ℝ)*(1506509:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1198025:ℝ)+(8235870:ℝ)*(1882341:ℝ))+2*t*(-(494718:ℝ)*(1882341:ℝ)+(8235870:ℝ)*(1198025:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 23 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-2467707:ℝ)+(-1638702:ℝ)*(447488:ℝ))+2*t*(-(-1111604:ℝ)*(447488:ℝ)+(-1638702:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-2323265:ℝ)+(-7072336:ℝ)*(-1619156:ℝ))+2*t*(-(3889724:ℝ)*(-1619156:ℝ)+(-7072336:ℝ)*(-2323265:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1198025:ℝ)+(8235870:ℝ)*(1882341:ℝ))+2*t*(-(494718:ℝ)*(1882341:ℝ)+(8235870:ℝ)*(1198025:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 24 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-2467707:ℝ)+(-1638702:ℝ)*(447488:ℝ))+2*t*(-(-1111604:ℝ)*(447488:ℝ)+(-1638702:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-2323265:ℝ)+(-7072336:ℝ)*(-1619156:ℝ))+2*t*(-(3889724:ℝ)*(-1619156:ℝ)+(-7072336:ℝ)*(-2323265:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1198025:ℝ)+(8235870:ℝ)*(1882341:ℝ))+2*t*(-(494718:ℝ)*(1882341:ℝ)+(8235870:ℝ)*(1198025:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 25 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-2467707:ℝ)+(-1638702:ℝ)*(447488:ℝ))+2*t*(-(-1111604:ℝ)*(447488:ℝ)+(-1638702:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-2323265:ℝ)+(-7072336:ℝ)*(-1619156:ℝ))+2*t*(-(3889724:ℝ)*(-1619156:ℝ)+(-7072336:ℝ)*(-2323265:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(1506509:ℝ)+(8235870:ℝ)*(-2531385:ℝ))+2*t*(-(494718:ℝ)*(-2531385:ℝ)+(8235870:ℝ)*(1506509:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 26 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-447488:ℝ)+(-1638702:ℝ)*(-2467707:ℝ))+2*t*(-(-1111604:ℝ)*(-2467707:ℝ)+(-1638702:ℝ)*(-447488:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(1619156:ℝ)+(-7072336:ℝ)*(-2323265:ℝ))+2*t*(-(3889724:ℝ)*(-2323265:ℝ)+(-7072336:ℝ)*(1619156:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2531385:ℝ)+(8235870:ℝ)*(1506509:ℝ))+2*t*(-(494718:ℝ)*(1506509:ℝ)+(8235870:ℝ)*(2531385:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 27 => ((1:ℝ)*((1-t^2)*((-2778120:ℝ)*(-1882341:ℝ)+(-1288961:ℝ)*(1198025:ℝ))+2*t*(-(-2778120:ℝ)*(1198025:ℝ)+(-1288961:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2778120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (13988011755439:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-447488:ℝ)+(-7072336:ℝ)*(-2467707:ℝ))+2*t*(-(3889724:ℝ)*(-2467707:ℝ)+(-7072336:ℝ)*(-447488:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2531385:ℝ)+(8235870:ℝ)*(1506509:ℝ))+2*t*(-(494718:ℝ)*(1506509:ℝ)+(8235870:ℝ)*(2531385:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | 28 => ((1:ℝ)*((1-t^2)*((-1111604:ℝ)*(-1882341:ℝ)+(-1638702:ℝ)*(1198025:ℝ))+2*t*(-(-1111604:ℝ)*(1198025:ℝ)+(-1638702:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1111604:ℝ)*tx+(-1638702:ℝ)*ty)) ≤ (8764369293524:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3889724:ℝ)*(-447488:ℝ)+(-7072336:ℝ)*(-2467707:ℝ))+2*t*(-(3889724:ℝ)*(-2467707:ℝ)+(-7072336:ℝ)*(-447488:ℝ))+(1+t^2)*((3889724:ℝ)*tx+(-7072336:ℝ)*ty)) ≤ (19535268807004:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((494718:ℝ)*(2531385:ℝ)+(8235870:ℝ)*(1506509:ℝ))+2*t*(-(494718:ℝ)*(1506509:ℝ)+(8235870:ℝ)*(2531385:ℝ))+(1+t^2)*((494718:ℝ)*tx+(8235870:ℝ)*ty)) ≤ (2633614249508:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A308001Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A308001Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A308001Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1163425:ℝ) (-2527714:ℝ) (2467707:ℝ) (447488:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A308001Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27189742461684:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (2778120:ℝ) (-8711038:ℝ) (494718:ℝ) (8235870:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8764369293524:ℝ) (28212985403800:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A308001Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A308001Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A308001Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27189742461684:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (2778120:ℝ) (-8711038:ℝ) (494718:ℝ) (8235870:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (8764369293524:ℝ) (28212985403800:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A308001Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A308001Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A308001Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A308001Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A308001Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A308001Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A308001Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (27772583927184:ℝ) (35794051144476:ℝ) (-3538453:ℝ) (-2768557:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (20909373352235:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A308001Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A308001Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27189742461684:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (2778120:ℝ) (-8711038:ℝ) (494718:ℝ) (8235870:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (8764369293524:ℝ) (28212985403800:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A308001Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A308001Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A308001Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A308001Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27189742461684:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (2778120:ℝ) (-8711038:ℝ) (494718:ℝ) (8235870:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (8764369293524:ℝ) (28212985403800:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A308001Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A308001Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A308001Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A308001Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A308001Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A308001Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A308001Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A308001Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (22242562956402:ℝ) (24661500625084:ℝ) (-2778120:ℝ) (-1288961:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (13988011755439:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A308001Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35534073121128:ℝ) (8344330659444:ℝ) (14235735485192:ℝ) (-1111604:ℝ) (-1638702:ℝ) (3889724:ℝ) (-7072336:ℝ) (494718:ℝ) (8235870:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (8764369293524:ℝ) (19535268807004:ℝ) (2633614249508:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A308001Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
#print axioms row_0_0
end Late768A308001Raw
end

section
namespace Late768A308001CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2778120:ℝ)*x+(-1288961:ℝ)*y ≤ (13988011755439:ℝ)/1
def cap_1 (x y : ℝ) : Prop := (-3538453:ℝ)*x+(-2768557:ℝ)*y ≤ (20909373352235:ℝ)/1
def cap_2 (x y : ℝ) : Prop := (-1111604:ℝ)*x+(-1638702:ℝ)*y ≤ (8764369293524:ℝ)/1
def cap_3 (x y : ℝ) : Prop := (2778120:ℝ)*x+(-8711038:ℝ)*y ≤ (28212985403800:ℝ)/1
def cap_4 (x y : ℝ) : Prop := (3889724:ℝ)*x+(-7072336:ℝ)*y ≤ (19535268807004:ℝ)/1
def cap_5 (x y : ℝ) : Prop := (494718:ℝ)*x+(8235870:ℝ)*y ≤ (2633614249508:ℝ)/1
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
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308001Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308001Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308001Raw.support_0 2 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308001Raw.support_0 3 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A308001Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A308001Raw.support_0 5 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A308001Raw.support_0 6 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A308001Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A308001Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A308001Raw.support_0 9 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A308001Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A308001Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A308001Raw.support_0 12 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A308001Raw.support_0 13 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A308001Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A308001Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A308001Raw.support_0 16 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A308001Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A308001Raw.support_0 18 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A308001Raw.support_0 19 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A308001Raw.support_0 20 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A308001Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A308001Raw.support_0 22 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A308001Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A308001Raw.support_0 24 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A308001Raw.support_0 25 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A308001Raw.support_0 26 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A308001Raw.support_0 27 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A308001Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A308001Raw.support_0]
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
end Late768A308001CapRows
end

section
namespace Late768A308001Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A308001CapRows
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
end Late768A308001Position
end

section
namespace Late768A308001Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A308001CapRows Late768A308001Position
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
end Late768A308001Container

end

section
namespace Late768A308001Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A308001Charts.hand_0 j = hand → Late768A308001Charts.quarter_0 j = quarter → Late768A308001Raw.support_0 j t tx ty) : False := by
  apply Late768A308001Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 29 := by
    by_contra hn
    have hout : Late768A308001Charts.hand_0 j = 99 := by
      unfold Late768A308001Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A308001Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A308001Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A308001Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A308001Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A308001Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A308001Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A308001Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A308001Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A308001Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A308001Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A308001Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A308001Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A308001Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A308001Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A308001Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A308001Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A308001Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A308001Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A308001Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A308001Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A308001Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A308001Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A308001Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A308001Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A308001Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A308001Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A308001Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A308001Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A308001Raw.row_0_28 t tx ty (hs 28 hj hk)
end Late768A308001Terminal
end

section
namespace Late768A308001Exclusion
open FifthStrict FifthStrict.CircleChart Late768A308001CapRows Late768A308001Container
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
  apply Late768A308001Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A308001Charts.hand_0 j) (Late768A308001Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 29 := by
    by_contra hn
    have hout : Late768A308001Charts.hand_0 j = 99 := by
      unfold Late768A308001Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A308001Charts.hand_0,Late768A308001Charts.quarter_0] using hrow)
end Late768A308001Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A308001CapRows Late768A308001Container
open scoped ENNReal
namespace FifthLate768A308001
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A308001Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans (by norm_num [FifthLate768A308001Caps.budget,U4,U4Q])
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [cap,cap_0,div_one] using FifthLate768A308001Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_1,div_one] using FifthLate768A308001Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_2,div_one] using FifthLate768A308001Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_3,div_one] using FifthLate768A308001Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_4,div_one] using FifthLate768A308001Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_5,div_one] using FifthLate768A308001Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A308001
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A308001
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A308001Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A308001
end
