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
namespace FifthLate768A309000
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30640, 4, 0], SHA256 10d57462457770ce8feaa4a80dabd1c997a5a05d2e44700e6321c23ef9f2f449
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-15202332714839303/72057594037927936), (-3707759870452877/18014398509481984), (-28302088204063617/72057594037927936), (-3512177665228299/9007199254740992)⟩, ⟨(2320800712436093/36028797018963968), (620894324594739/9007199254740992), (437418730974971/18014398509481984), (31621886254075/1125899906842624)⟩, ⟨(-31328840892718513/72057594037927936), (-15497400486800017/36028797018963968), (1937211088987863/36028797018963968), (4143650978270827/72057594037927936)⟩, ⟨(-28803923059939135/72057594037927936), (-28511499512362975/72057594037927936), (910668380216033/18014398509481984), (3791537119835779/72057594037927936)⟩, ⟨(-6758192059982073/18014398509481984), (-6685213576874785/18014398509481984), (-10155430644153565/36028797018963968), (-20162580007587329/72057594037927936)⟩, ⟨(-1526473553348267/36028797018963968), (-2760582436857557/72057594037927936), (-10840744911613179/36028797018963968), (-21533655423479713/72057594037927936)⟩, ⟨(179556995556615/9007199254740992), (1728311103748559/72057594037927936), (956866965247939/36028797018963968), (2063044405604199/72057594037927936)⟩, ⟨(-17442796132716969/36028797018963968), (-34608147640313453/72057594037927936), (-170640323602747/4503599627370496), (-153627271465081/4503599627370496)⟩, ⟨(12239490842815731/36028797018963968), (24770432754930775/72057594037927936), (-3113233960873977/36028797018963968), (-1492156778053545/18014398509481984)⟩, ⟨(28079741581568575/72057594037927936), (7089296551672265/18014398509481984), (271265595053411/36028797018963968), (407370012154739/36028797018963968)⟩, ⟨(-31298838813675653/72057594037927936), (-7751846936094085/18014398509481984), (2026560979439853/36028797018963968), (538870346051685/9007199254740992)⟩]
def points : Fin 7 → PQ := ![((-1/2), (0)), ((-3711039/10000000), (-69953/250000)), ((-2081293/10000000), (-3883927/10000000)), ((-211841/5000000), (-597679/2000000)), ((4999999/10000000), (0)), ((1948423/5000000), (75291/10000000)), ((-43059/100000), (112051/2000000))]
def triangles : Fin 7 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,7⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,2,1⟩, ⟨0,2,7⟩, ⟨0,2,1⟩, ⟨0,2,1⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,11⟩, ⟨0,1,11⟩, ⟨0,11,3⟩, ⟨0,1,11⟩], ![⟨0,11,12⟩, ⟨0,1,4⟩, ⟨0,1,12⟩, ⟨0,1,4⟩]]
def cert (j : Fin 7) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A309000
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A309000
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8962642101687140),(-3399621081786091,-3128784976958787),(-1030890002543833,-884615150790641)]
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
end FifthLate768A309000
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309000 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309000Caps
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
theorem core0_val1 : core0 1 = (⟨(-3711039/10000000),(-69953/250000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-3711039/10000000),(-69953/250000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-2081293/10000000),(-3883927/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-2081293/10000000),(-3883927/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(-211841/5000000),(-597679/2000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((-211841/5000000),(-597679/2000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(1948423/5000000),(75291/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((1948423/5000000),(75291/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val6 : core0 6 = (⟨(-43059/100000),(112051/2000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 6 = ((-43059/100000),(112051/2000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A309000Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309000 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309000Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309000Cap00_u_eq : (core0 0-core0 1) = plane ((-1288961/10000000),(69953/250000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309000Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A309000Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309000Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (69953/500000) := by
  rw [Late768A309000Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A309000Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (69953/500000) := by
  rw [Late768A309000Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A309000Cap00_scale (x : ℂ) : (-2798120:ℝ)*(10000000*x.re)+(-1288961:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A309000Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309000Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A309000Cap00_cond : FanConditions Late768A309000Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A309000Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A309000Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A309000Cap00_area_val : shoelace Late768A309000Cap00_chain = (23890798772729/100000000000000) := by
  norm_num [shoelace,Late768A309000Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A309000Cap00_in_half : ∀ p ∈ Late768A309000Cap00_chain, cross (core0 0-core0 1) p ≤ (69953/500000) := by
  intro p hp; simp only [Late768A309000Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309000Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2798120:ℝ)*(10000000*x.re)+(-1288961:ℝ)*(10000000*x.im) ≤ (14096808394542) := by
  let K := convexHull ℝ {x | x ∈ Late768A309000Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309000Cap00_chain at hp
    simp only [Late768A309000Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309000Cap00_chain Late768A309000Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A309000Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309000Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap00_chain])
  have g := CapGeometry.straight_cap Late768A309000Cap00_dir Late768A309000Cap00_base_a Late768A309000Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A309000Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23890798772729/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309000Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A309000Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309000 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309000Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309000Cap01_u_eq : (core0 0-core0 2) = plane ((-2918707/10000000),(3883927/10000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309000Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A309000Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309000Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (3883927/20000000) := by
  rw [Late768A309000Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A309000Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (3883927/20000000) := by
  rw [Late768A309000Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A309000Cap01_scale (x : ℂ) : (-3883927:ℝ)*(10000000*x.re)+(-2918707:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A309000Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309000Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A309000Cap01_cond : FanConditions Late768A309000Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A309000Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A309000Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A309000Cap01_area_val : shoelace Late768A309000Cap01_chain = (8924187108893/40000000000000) := by
  norm_num [shoelace,Late768A309000Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A309000Cap01_in_half : ∀ p ∈ Late768A309000Cap01_chain, cross (core0 0-core0 2) p ≤ (3883927/20000000) := by
  intro p hp; simp only [Late768A309000Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309000Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3883927:ℝ)*(10000000*x.re)+(-2918707:ℝ)*(10000000*x.im) ≤ (22686505395535) := by
  let K := convexHull ℝ {x | x ∈ Late768A309000Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309000Cap01_chain at hp
    simp only [Late768A309000Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309000Cap01_chain Late768A309000Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A309000Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309000Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap01_chain])
  have g := CapGeometry.straight_cap Late768A309000Cap01_dir Late768A309000Cap01_base_a Late768A309000Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A309000Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((8924187108893/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309000Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A309000Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309000 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309000Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309000Cap02_u_eq : (core0 1-core0 2) = plane ((-814873/5000000),(1085807/10000000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309000Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A309000Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309000Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (8589697000993/100000000000000) := by
  rw [Late768A309000Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A309000Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (8589697000993/100000000000000) := by
  rw [Late768A309000Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A309000Cap02_scale (x : ℂ) : (-1085807:ℝ)*(10000000*x.re)+(-1629746:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A309000Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309000Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A309000Cap02_cond : FanConditions Late768A309000Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A309000Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A309000Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A309000Cap02_area_val : shoelace Late768A309000Cap02_chain = (23890798772729/100000000000000) := by
  norm_num [shoelace,Late768A309000Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A309000Cap02_in_half : ∀ p ∈ Late768A309000Cap02_chain, cross (core0 1-core0 2) p ≤ (8589697000993/100000000000000) := by
  intro p hp; simp only [Late768A309000Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309000Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1085807:ℝ)*(10000000*x.re)+(-1629746:ℝ)*(10000000*x.im) ≤ (8695905395535) := by
  let K := convexHull ℝ {x | x ∈ Late768A309000Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309000Cap02_chain at hp
    simp only [Late768A309000Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309000Cap02_chain Late768A309000Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A309000Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309000Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap02_chain])
  have g := CapGeometry.straight_cap Late768A309000Cap02_dir Late768A309000Cap02_base_a Late768A309000Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A309000Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23890798772729/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309000Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A309000Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309000 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309000Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309000Cap03_u_eq : (core0 1-core0 3) = plane ((-3287357/10000000),(7611/400000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309000Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A309000Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309000Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (1980907462913/20000000000000) := by
  rw [Late768A309000Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A309000Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (1980907462913/20000000000000) := by
  rw [Late768A309000Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A309000Cap03_scale (x : ℂ) : (-190275:ℝ)*(10000000*x.re)+(-3287357:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A309000Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309000Cap03_chain := [core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A309000Cap03_cond : FanConditions Late768A309000Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A309000Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A309000Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A309000Cap03_area_val : shoelace Late768A309000Cap03_chain = (44522262223509/200000000000000) := by
  norm_num [shoelace,Late768A309000Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A309000Cap03_in_half : ∀ p ∈ Late768A309000Cap03_chain, cross (core0 1-core0 3) p ≤ (1980907462913/20000000000000) := by
  intro p hp; simp only [Late768A309000Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309000Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-190275:ℝ)*(10000000*x.re)+(-3287357:ℝ)*(10000000*x.im) ≤ (13270081031056) := by
  let K := convexHull ℝ {x | x ∈ Late768A309000Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309000Cap03_chain at hp
    simp only [Late768A309000Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309000Cap03_chain Late768A309000Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A309000Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309000Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap03_chain])
  have g := CapGeometry.straight_cap Late768A309000Cap03_dir Late768A309000Cap03_base_a Late768A309000Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A309000Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((44522262223509/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309000Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A309000Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309000 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309000Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309000Cap04_u_eq : (core0 2-core0 4) = plane ((-1770323/2500000),(-3883927/10000000)) := by
  rw [core0_val2,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309000Cap04_dir : (core0 2-core0 4) ≠ 0 := by
  rw [Late768A309000Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309000Cap04_base_a : cross (core0 2-core0 4) (core0 4) = (19419631116073/100000000000000) := by
  rw [Late768A309000Cap04_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A309000Cap04_base_b : cross (core0 2-core0 4) (core0 2) = (19419631116073/100000000000000) := by
  rw [Late768A309000Cap04_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A309000Cap04_scale (x : ℂ) : (3883927:ℝ)*(10000000*x.re)+(-7081292:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 4) x := by
  rw [Late768A309000Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309000Cap04_chain := [core0 4,core0 5,core0 6,core0 0,core0 1,core0 2]
private theorem Late768A309000Cap04_cond : FanConditions Late768A309000Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A309000Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A309000Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A309000Cap04_area_val : shoelace Late768A309000Cap04_chain = (9537016202881/40000000000000) := by
  norm_num [shoelace,Late768A309000Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A309000Cap04_in_half : ∀ p ∈ Late768A309000Cap04_chain, cross (core0 2-core0 4) p ≤ (19419631116073/100000000000000) := by
  intro p hp; simp only [Late768A309000Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309000Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3883927:ℝ)*(10000000*x.re)+(-7081292:ℝ)*(10000000*x.im) ≤ (19622356041668) := by
  let K := convexHull ℝ {x | x ∈ Late768A309000Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309000Cap04_chain at hp
    simp only [Late768A309000Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309000Cap04_chain Late768A309000Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A309000Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309000Cap04_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap04_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap04_chain])
  have g := CapGeometry.straight_cap Late768A309000Cap04_dir Late768A309000Cap04_base_a Late768A309000Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A309000Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9537016202881/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309000Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A309000Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A309000 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A309000Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A309000Cap05_u_eq : (core0 5-core0 6) = plane ((4101373/5000000),(-121241/2500000)) := by
  rw [core0_val5,core0_val6]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A309000Cap05_dir : (core0 5-core0 6) ≠ 0 := by
  rw [Late768A309000Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A309000Cap05_base_a : cross (core0 5-core0 6) (core0 6) = (250742297263/10000000000000) := by
  rw [Late768A309000Cap05_u_eq,core0_val6]; norm_num [plane,cross]
private theorem Late768A309000Cap05_base_b : cross (core0 5-core0 6) (core0 5) = (250742297263/10000000000000) := by
  rw [Late768A309000Cap05_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A309000Cap05_scale (x : ℂ) : (484964:ℝ)*(10000000*x.re)+(8202746:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 5-core0 6) x := by
  rw [Late768A309000Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A309000Cap05_chain := [core0 6,core0 0,core0 1,core0 2,core0 3,core0 4,core0 5]
private theorem Late768A309000Cap05_cond : FanConditions Late768A309000Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A309000Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A309000Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A309000Cap05_area_val : shoelace Late768A309000Cap05_chain = (23890798772729/100000000000000) := by
  norm_num [shoelace,Late768A309000Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A309000Cap05_in_half : ∀ p ∈ Late768A309000Cap05_chain, cross (core0 5-core0 6) p ≤ (250742297263/10000000000000) := by
  intro p hp; simp only [Late768A309000Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A309000Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (484964:ℝ)*(10000000*x.re)+(8202746:ℝ)*(10000000*x.im) ≤ (2613631367172) := by
  let K := convexHull ℝ {x | x ∈ Late768A309000Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A309000Cap05_chain at hp
    simp only [Late768A309000Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A309000Cap05_chain Late768A309000Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A309000Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A309000Cap05_area_val] at flo
  have memA : core0 6 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap05_chain])
  have memB : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A309000Cap05_chain])
  have g := CapGeometry.straight_cap Late768A309000Cap05_dir Late768A309000Cap05_base_a Late768A309000Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A309000Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23890798772729/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A309000Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A309000Caps
end

section
namespace Late768A309000OuterData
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
-- source cell 270, route 8951-0-8, SHA256 10d57462457770ce8feaa4a80dabd1c997a5a05d2e44700e6321c23ef9f2f449, outer precision 32
def data_0_0 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 8695905395535, 19622356041668, 2613631367172, 1, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 8695905395535, 19622356041668, 2613631367172, 1, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-1085807, -1629746, -190275, -3287357, 484964, 8202746, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8695905395535, 13270081031056, 2613631367172, 1, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-1085807, -1629746, -190275, -3287357, 484964, 8202746, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8695905395535, 13270081031056, 2613631367172, 1, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 14096808394542, 19622356041668, 2613631367172, 1, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 8695905395535, 19622356041668, 2613631367172, 1, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-1085807, -1629746, -190275, -3287357, 484964, 8202746, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 8695905395535, 13270081031056, 2613631367172, 1, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 14096808394542, 19622356041668, 2613631367172, 1, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 14096808394542, 19622356041668, 2613631367172, 1, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 8695905395535, 19622356041668, 2613631367172, 1, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 8695905395535, 19622356041668, 2613631367172, 1, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1619156, -2323265, 447488, -2467707, -2531385, 1506509, 8695905395535, 19622356041668, 2613631367172, 1, 0, 128⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8695905395535, 19622356041668, 2613631367172, 1, 1, 128⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8695905395535, 19622356041668, 2613631367172, 1, 1, 64⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8695905395535, 19622356041668, 2613631367172, 1, 1, 32⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8695905395535, 19622356041668, 2613631367172, 1, 1, 16⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8695905395535, 19622356041668, 2613631367172, 1, 1, 8⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 14096808394542, 19622356041668, 2613631367172, 1, 1, 4⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-3883927, -2918707, 3883927, -7081292, 484964, 8202746, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 22686505395535, 19622356041668, 2613631367172, 1, 1, 2⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 8695905395535, 19622356041668, 2613631367172, 1, 0, 8⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-1085807, -1629746, -190275, -3287357, 484964, 8202746, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 8695905395535, 13270081031056, 2613631367172, 1, 1, 8⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 14096808394542, 19622356041668, 2613631367172, 1, 1, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 14096808394542, 19622356041668, 2613631367172, 1, 1, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 8695905395535, 19622356041668, 2613631367172, 1, 0, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-1085807, -1629746, -190275, -3287357, 484964, 8202746, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 8695905395535, 13270081031056, 2613631367172, 1, 1, 4⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 14096808394542, 19622356041668, 2613631367172, 1, 2, 4⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 14096808394542, 19622356041668, 2613631367172, 1, 3, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 8695905395535, 19622356041668, 2613631367172, 1, 0, 2⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8695905395535, 19622356041668, 2613631367172, 1, 2, 4⟩
theorem row_0_28 : valid data_0_28 = true := by decide +kernel
def data_0_29 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8695905395535, 19622356041668, 2613631367172, 1, 6, 8⟩
theorem row_0_29 : valid data_0_29 = true := by decide +kernel
def data_0_30 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8695905395535, 19622356041668, 2613631367172, 1, 7, 8⟩
theorem row_0_30 : valid data_0_30 = true := by decide +kernel
def data_0_31 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 8695905395535, 19622356041668, 2613631367172, 1, 0, 4⟩
theorem row_0_31 : valid data_0_31 = true := by decide +kernel
def data_0_32 : Row := ⟨-2798120, -1288961, 3883927, -7081292, 484964, 8202746, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 14096808394542, 19622356041668, 2613631367172, 1, 1, 4⟩
theorem row_0_32 : valid data_0_32 = true := by decide +kernel
def data_0_33 : Row := ⟨-1085807, -1629746, 3883927, -7081292, 484964, 8202746, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 8695905395535, 19622356041668, 2613631367172, 1, 1, 2⟩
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
end Late768A309000OuterData
end

section
namespace FifthLate768A309000AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (72068559916337726415413130:ℝ)+(-413063276962329239527055268:ℝ)*t+(-1077677139316933346049348222:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (72068559916337726415413130:ℝ) (-413063276962329239527055268:ℝ) (-1077677139316933346049348222:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (16274869407793142261301186:ℝ)+(177039614618557102585693944:ℝ)*t+(-1021883448808388761895236278:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (16274869407793142261301186:ℝ) (177039614618557102585693944:ℝ) (-1021883448808388761895236278:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-30589270711008774810668908:ℝ)+(203088129395487327507596472:ℝ)*t+(-202436358422673666265181744:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-30589270711008774810668908:ℝ) (203088129395487327507596472:ℝ) (-202436358422673666265181744:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-30589270711008774810668908:ℝ)+(203088129395487327507596472:ℝ)*t+(-202436358422673666265181744:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-30589270711008774810668908:ℝ) (203088129395487327507596472:ℝ) (-202436358422673666265181744:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-577426845580303936342531758:ℝ)+(2390240386968223876590538296:ℝ)*t+(-1423578289917125961309838866:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-577426845580303936342531758:ℝ) (2390240386968223876590538296:ℝ) (-1423578289917125961309838866:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (82784249638458116734677522:ℝ)+(269514268008653740771870200:ℝ)*t+(-1088392829039053736368612614:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (82784249638458116734677522:ℝ) (269514268008653740771870200:ℝ) (-1088392829039053736368612614:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-16834689283701103167795174:ℝ)+(176096617928876821712113396:ℝ)*t+(-216190939849981337908055478:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-16834689283701103167795174:ℝ) (176096617928876821712113396:ℝ) (-216190939849981337908055478:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-549889131421793480925085296:ℝ)+(1934479131469494365207820768:ℝ)*t+(-1451116004075636416727285328:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-549889131421793480925085296:ℝ) (1934479131469494365207820768:ℝ) (-1451116004075636416727285328:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1248830799185018025157755732:ℝ)+(2388376707988860352941626040:ℝ)*t+(-752174336312411872494614892:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1248830799185018025157755732:ℝ) (2388376707988860352941626040:ℝ) (-752174336312411872494614892:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (64781759250970961946334026:ℝ)+(542599725309501784517434980:ℝ)*t+(-1070390338651566581580269118:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (64781759250970961946334026:ℝ) (542599725309501784517434980:ℝ) (-1070390338651566581580269118:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-257644311395368969423009434:ℝ)+(1015279857964466343048124368:ℝ)*t+(-747964268005226650210925658:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-257644311395368969423009434:ℝ) (1015279857964466343048124368:ℝ) (-747964268005226650210925658:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (1:ℝ)) : 0 < (4835639281935361707094638:ℝ)+(-490319956609857680787916224:ℝ)*t+(-1010444218682530981341029730:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (4835639281935361707094638:ℝ) (-490319956609857680787916224:ℝ) (-1010444218682530981341029730:ℝ) (0:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (2:ℝ)) : 0 < (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-630511769880717279608562:ℝ) (528961695078463288243379760:ℝ) (-1004978067630714902354326530:ℝ) (1:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (2:ℝ)) : 0 < (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-630511769880717279608562:ℝ) (528961695078463288243379760:ℝ) (-1004978067630714902354326530:ℝ) (1:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (1:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (2:ℝ)) : 0 < (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-630511769880717279608562:ℝ) (528961695078463288243379760:ℝ) (-1004978067630714902354326530:ℝ) (1:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (2:ℝ)) : 0 < (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-630511769880717279608562:ℝ) (528961695078463288243379760:ℝ) (-1004978067630714902354326530:ℝ) (1:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-630511769880717279608562:ℝ) (528961695078463288243379760:ℝ) (-1004978067630714902354326530:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-325567520343578135225074956:ℝ)+(2180422647692347154650779288:ℝ)*t+(-1675437615153851762427295668:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-325567520343578135225074956:ℝ) (2180422647692347154650779288:ℝ) (-1675437615153851762427295668:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-581223351525249725061715944:ℝ)+(3336297262909457511563373552:ℝ)*t+(-2417893529487957028825929252:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-581223351525249725061715944:ℝ) (3336297262909457511563373552:ℝ) (-2417893529487957028825929252:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (22904430355933683678514236:ℝ)+(37823470120379518859663844:ℝ)*t+(-1028513009756529303312449328:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (22904430355933683678514236:ℝ) (37823470120379518859663844:ℝ) (-1028513009756529303312449328:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-17332579021522848755351748:ℝ)+(177217541441401885871342336:ℝ)*t+(-215693050112159592320498904:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-17332579021522848755351748:ℝ) (177217541441401885871342336:ℝ) (-215693050112159592320498904:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-415546150159133163302221878:ℝ)+(2249363744002237432355396208:ℝ)*t+(-1585458985338296734350148746:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-415546150159133163302221878:ℝ) (2249363744002237432355396208:ℝ) (-1585458985338296734350148746:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-415546150159133163302221878:ℝ)+(2249363744002237432355396208:ℝ)*t+(-1585458985338296734350148746:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-415546150159133163302221878:ℝ) (2249363744002237432355396208:ℝ) (-1585458985338296734350148746:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (95854806358656086738671914:ℝ)+(104263332587036648383037688:ℝ)*t+(-1101463385759251706372607006:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (95854806358656086738671914:ℝ) (104263332587036648383037688:ℝ) (-1101463385759251706372607006:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-5551577318763550824647434:ℝ)+(146719545970678812606398532:ℝ)*t+(-227474051814918890251203218:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-5551577318763550824647434:ℝ) (146719545970678812606398532:ℝ) (-227474051814918890251203218:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-839575520828019954895983654:ℝ)+(2276180978157487109878361856:ℝ)*t+(-1161429614669409942756386970:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-839575520828019954895983654:ℝ) (2276180978157487109878361856:ℝ) (-1161429614669409942756386970:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1148875974514395888523404996:ℝ)+(2463227395537746705051856140:ℝ)*t+(-852129160983034009128965628:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1148875974514395888523404996:ℝ) (2463227395537746705051856140:ℝ) (-852129160983034009128965628:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (96934223609593166321039694:ℝ)+(379522412237125200675021204:ℝ)*t+(-1102542803010188785954974786:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (96934223609593166321039694:ℝ) (379522412237125200675021204:ℝ) (-1102542803010188785954974786:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-189555492033693091934335554:ℝ)+(937240299635615903707624704:ℝ)*t+(-816053087366902527699599538:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-189555492033693091934335554:ℝ) (937240299635615903707624704:ℝ) (-816053087366902527699599538:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_29 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-189555492033693091934335554:ℝ)+(937240299635615903707624704:ℝ)*t+(-816053087366902527699599538:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-189555492033693091934335554:ℝ) (937240299635615903707624704:ℝ) (-816053087366902527699599538:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_30 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-695001811683744055663841274:ℝ)+(1068200875789780593295873920:ℝ)*t+(-310606767716851563970093818:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-695001811683744055663841274:ℝ) (1068200875789780593295873920:ℝ) (-310606767716851563970093818:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_31 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (31296148194592486830969414:ℝ)+(384395043966892491693747456:ℝ)*t+(-1036904727595188106464904506:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (31296148194592486830969414:ℝ) (384395043966892491693747456:ℝ) (-1036904727595188106464904506:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_32 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-180570426503243060821550076:ℝ)+(1971860048951177272794954696:ℝ)*t+(-1820434708994186836830820548:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-180570426503243060821550076:ℝ) (1971860048951177272794954696:ℝ) (-1820434708994186836830820548:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_33 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-181411263557948730485721888:ℝ)+(1077069503382832335440368368:ℝ)*t+(-824197315842646889148213204:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-181411263557948730485721888:ℝ) (1077069503382832335440368368:ℝ) (-824197315842646889148213204:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A309000AngularRows
end

section
namespace Late768A309000Charts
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
 | 0 => (72068559916337726415413130:ℝ)+(-413063276962329239527055268:ℝ)*t+(-1077677139316933346049348222:ℝ)*t^2
 | 1 => (16274869407793142261301186:ℝ)+(177039614618557102585693944:ℝ)*t+(-1021883448808388761895236278:ℝ)*t^2
 | 2 => (-30589270711008774810668908:ℝ)+(203088129395487327507596472:ℝ)*t+(-202436358422673666265181744:ℝ)*t^2
 | 3 => (-30589270711008774810668908:ℝ)+(203088129395487327507596472:ℝ)*t+(-202436358422673666265181744:ℝ)*t^2
 | 4 => (-577426845580303936342531758:ℝ)+(2390240386968223876590538296:ℝ)*t+(-1423578289917125961309838866:ℝ)*t^2
 | 5 => (82784249638458116734677522:ℝ)+(269514268008653740771870200:ℝ)*t+(-1088392829039053736368612614:ℝ)*t^2
 | 6 => (-16834689283701103167795174:ℝ)+(176096617928876821712113396:ℝ)*t+(-216190939849981337908055478:ℝ)*t^2
 | 7 => (-549889131421793480925085296:ℝ)+(1934479131469494365207820768:ℝ)*t+(-1451116004075636416727285328:ℝ)*t^2
 | 8 => (-1248830799185018025157755732:ℝ)+(2388376707988860352941626040:ℝ)*t+(-752174336312411872494614892:ℝ)*t^2
 | 9 => (64781759250970961946334026:ℝ)+(542599725309501784517434980:ℝ)*t+(-1070390338651566581580269118:ℝ)*t^2
 | 10 => (-257644311395368969423009434:ℝ)+(1015279857964466343048124368:ℝ)*t+(-747964268005226650210925658:ℝ)*t^2
 | 11 => (4835639281935361707094638:ℝ)+(-490319956609857680787916224:ℝ)*t+(-1010444218682530981341029730:ℝ)*t^2
 | 12 => (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2
 | 13 => (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2
 | 14 => (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2
 | 15 => (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2
 | 16 => (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2
 | 17 => (-325567520343578135225074956:ℝ)+(2180422647692347154650779288:ℝ)*t+(-1675437615153851762427295668:ℝ)*t^2
 | 18 => (-581223351525249725061715944:ℝ)+(3336297262909457511563373552:ℝ)*t+(-2417893529487957028825929252:ℝ)*t^2
 | 19 => (22904430355933683678514236:ℝ)+(37823470120379518859663844:ℝ)*t+(-1028513009756529303312449328:ℝ)*t^2
 | 20 => (-17332579021522848755351748:ℝ)+(177217541441401885871342336:ℝ)*t+(-215693050112159592320498904:ℝ)*t^2
 | 21 => (-415546150159133163302221878:ℝ)+(2249363744002237432355396208:ℝ)*t+(-1585458985338296734350148746:ℝ)*t^2
 | 22 => (-415546150159133163302221878:ℝ)+(2249363744002237432355396208:ℝ)*t+(-1585458985338296734350148746:ℝ)*t^2
 | 23 => (95854806358656086738671914:ℝ)+(104263332587036648383037688:ℝ)*t+(-1101463385759251706372607006:ℝ)*t^2
 | 24 => (-5551577318763550824647434:ℝ)+(146719545970678812606398532:ℝ)*t+(-227474051814918890251203218:ℝ)*t^2
 | 25 => (-839575520828019954895983654:ℝ)+(2276180978157487109878361856:ℝ)*t+(-1161429614669409942756386970:ℝ)*t^2
 | 26 => (-1148875974514395888523404996:ℝ)+(2463227395537746705051856140:ℝ)*t+(-852129160983034009128965628:ℝ)*t^2
 | 27 => (96934223609593166321039694:ℝ)+(379522412237125200675021204:ℝ)*t+(-1102542803010188785954974786:ℝ)*t^2
 | 28 => (-189555492033693091934335554:ℝ)+(937240299635615903707624704:ℝ)*t+(-816053087366902527699599538:ℝ)*t^2
 | 29 => (-189555492033693091934335554:ℝ)+(937240299635615903707624704:ℝ)*t+(-816053087366902527699599538:ℝ)*t^2
 | 30 => (-695001811683744055663841274:ℝ)+(1068200875789780593295873920:ℝ)*t+(-310606767716851563970093818:ℝ)*t^2
 | 31 => (31296148194592486830969414:ℝ)+(384395043966892491693747456:ℝ)*t+(-1036904727595188106464904506:ℝ)*t^2
 | 32 => (-180570426503243060821550076:ℝ)+(1971860048951177272794954696:ℝ)*t+(-1820434708994186836830820548:ℝ)*t^2
 | 33 => (-181411263557948730485721888:ℝ)+(1077069503382832335440368368:ℝ)*t+(-824197315842646889148213204:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (72068559916337726415413130:ℝ)+(-413063276962329239527055268:ℝ)*t+(-1077677139316933346049348222:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (16274869407793142261301186:ℝ)+(177039614618557102585693944:ℝ)*t+(-1021883448808388761895236278:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309000AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-30589270711008774810668908:ℝ)+(203088129395487327507596472:ℝ)*t+(-202436358422673666265181744:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-30589270711008774810668908:ℝ)+(203088129395487327507596472:ℝ)*t+(-202436358422673666265181744:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A309000AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-577426845580303936342531758:ℝ)+(2390240386968223876590538296:ℝ)*t+(-1423578289917125961309838866:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A309000AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (82784249638458116734677522:ℝ)+(269514268008653740771870200:ℝ)*t+(-1088392829039053736368612614:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-16834689283701103167795174:ℝ)+(176096617928876821712113396:ℝ)*t+(-216190939849981337908055478:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309000AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-549889131421793480925085296:ℝ)+(1934479131469494365207820768:ℝ)*t+(-1451116004075636416727285328:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-1248830799185018025157755732:ℝ)+(2388376707988860352941626040:ℝ)*t+(-752174336312411872494614892:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (64781759250970961946334026:ℝ)+(542599725309501784517434980:ℝ)*t+(-1070390338651566581580269118:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-257644311395368969423009434:ℝ)+(1015279857964466343048124368:ℝ)*t+(-747964268005226650210925658:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/128
  ·
    have bad := hs 11 (by decide) (by decide)
    change (4835639281935361707094638:ℝ)+(-490319956609857680787916224:ℝ)*t+(-1010444218682530981341029730:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/64
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309000AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/32
      ·
        have bad := hs 13 (by decide) (by decide)
        change (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_13 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/16
        ·
          have bad := hs 14 (by decide) (by decide)
          change (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A309000AngularRows.row_0_14 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/8
          ·
            have bad := hs 15 (by decide) (by decide)
            change (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A309000AngularRows.row_0_15 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (1:ℝ)/4
            ·
              have bad := hs 16 (by decide) (by decide)
              change (-630511769880717279608562:ℝ)+(528961695078463288243379760:ℝ)*t+(-1004978067630714902354326530:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A309000AngularRows.row_0_16 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (1:ℝ)/2
              ·
                have bad := hs 17 (by decide) (by decide)
                change (-325567520343578135225074956:ℝ)+(2180422647692347154650779288:ℝ)*t+(-1675437615153851762427295668:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A309000AngularRows.row_0_17 t (by linarith) (by linarith)
                linarith
              ·
                have bad := hs 18 (by decide) (by decide)
                change (-581223351525249725061715944:ℝ)+(3336297262909457511563373552:ℝ)*t+(-2417893529487957028825929252:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A309000AngularRows.row_0_18 t (by linarith) (by linarith)
                linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 19 (by decide) (by decide)
    change (22904430355933683678514236:ℝ)+(37823470120379518859663844:ℝ)*t+(-1028513009756529303312449328:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_19 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 20 (by decide) (by decide)
      change (-17332579021522848755351748:ℝ)+(177217541441401885871342336:ℝ)*t+(-215693050112159592320498904:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309000AngularRows.row_0_20 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-415546150159133163302221878:ℝ)+(2249363744002237432355396208:ℝ)*t+(-1585458985338296734350148746:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 22 (by decide) (by decide)
        change (-415546150159133163302221878:ℝ)+(2249363744002237432355396208:ℝ)*t+(-1585458985338296734350148746:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_22 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 23 (by decide) (by decide)
    change (95854806358656086738671914:ℝ)+(104263332587036648383037688:ℝ)*t+(-1101463385759251706372607006:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_23 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 24 (by decide) (by decide)
      change (-5551577318763550824647434:ℝ)+(146719545970678812606398532:ℝ)*t+(-227474051814918890251203218:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309000AngularRows.row_0_24 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-839575520828019954895983654:ℝ)+(2276180978157487109878361856:ℝ)*t+(-1161429614669409942756386970:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 26 (by decide) (by decide)
        change (-1148875974514395888523404996:ℝ)+(2463227395537746705051856140:ℝ)*t+(-852129160983034009128965628:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_26 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 27 (by decide) (by decide)
    change (96934223609593166321039694:ℝ)+(379522412237125200675021204:ℝ)*t+(-1102542803010188785954974786:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_27 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-189555492033693091934335554:ℝ)+(937240299635615903707624704:ℝ)*t+(-816053087366902527699599538:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309000AngularRows.row_0_28 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 29 (by decide) (by decide)
        change (-189555492033693091934335554:ℝ)+(937240299635615903707624704:ℝ)*t+(-816053087366902527699599538:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_29 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 30 (by decide) (by decide)
        change (-695001811683744055663841274:ℝ)+(1068200875789780593295873920:ℝ)*t+(-310606767716851563970093818:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A309000AngularRows.row_0_30 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 31 (by decide) (by decide)
    change (31296148194592486830969414:ℝ)+(384395043966892491693747456:ℝ)*t+(-1036904727595188106464904506:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A309000AngularRows.row_0_31 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 32 (by decide) (by decide)
      change (-180570426503243060821550076:ℝ)+(1971860048951177272794954696:ℝ)*t+(-1820434708994186836830820548:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309000AngularRows.row_0_32 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 33 (by decide) (by decide)
      change (-181411263557948730485721888:ℝ)+(1077069503382832335440368368:ℝ)*t+(-824197315842646889148213204:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A309000AngularRows.row_0_33 t (by linarith) (by linarith)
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
end Late768A309000Charts
end

section
namespace Late768A309000Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1506509:ℝ)+(-1629746:ℝ)*(-2531385:ℝ))+2*t*(-(-1085807:ℝ)*(-2531385:ℝ)+(-1629746:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(2323265:ℝ)+(-7081292:ℝ)*(-1619156:ℝ))+2*t*(-(3883927:ℝ)*(-1619156:ℝ)+(-7081292:ℝ)*(2323265:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(-880095:ℝ)+(8202746:ℝ)*(1836895:ℝ))+2*t*(-(484964:ℝ)*(1836895:ℝ)+(8202746:ℝ)*(-880095:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 1 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1506509:ℝ)+(-1629746:ℝ)*(-2531385:ℝ))+2*t*(-(-1085807:ℝ)*(-2531385:ℝ)+(-1629746:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(89255:ℝ)+(-7081292:ℝ)*(-2374877:ℝ))+2*t*(-(3883927:ℝ)*(-2374877:ℝ)+(-7081292:ℝ)*(89255:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(342930:ℝ)+(8202746:ℝ)*(1514090:ℝ))+2*t*(-(484964:ℝ)*(1514090:ℝ)+(8202746:ℝ)*(342930:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 2 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1506509:ℝ)+(-1629746:ℝ)*(-2531385:ℝ))+2*t*(-(-1085807:ℝ)*(-2531385:ℝ)+(-1629746:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((-190275:ℝ)*(-1506509:ℝ)+(-3287357:ℝ)*(-2531385:ℝ))+2*t*(-(-190275:ℝ)*(-2531385:ℝ)+(-3287357:ℝ)*(-1506509:ℝ))+(1+t^2)*((-190275:ℝ)*tx+(-3287357:ℝ)*ty)) ≤ (13270081031056:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2467707:ℝ)+(8202746:ℝ)*(447488:ℝ))+2*t*(-(484964:ℝ)*(447488:ℝ)+(8202746:ℝ)*(2467707:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 3 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1506509:ℝ)+(-1629746:ℝ)*(-2531385:ℝ))+2*t*(-(-1085807:ℝ)*(-2531385:ℝ)+(-1629746:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((-190275:ℝ)*(-1506509:ℝ)+(-3287357:ℝ)*(-2531385:ℝ))+2*t*(-(-190275:ℝ)*(-2531385:ℝ)+(-3287357:ℝ)*(-1506509:ℝ))+(1+t^2)*((-190275:ℝ)*tx+(-3287357:ℝ)*ty)) ≤ (13270081031056:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2467707:ℝ)+(8202746:ℝ)*(447488:ℝ))+2*t*(-(484964:ℝ)*(447488:ℝ)+(8202746:ℝ)*(2467707:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 4 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-1198025:ℝ)+(-1288961:ℝ)*(1882341:ℝ))+2*t*(-(-2798120:ℝ)*(1882341:ℝ)+(-1288961:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-1506509:ℝ)+(-7081292:ℝ)*(-2531385:ℝ))+2*t*(-(3883927:ℝ)*(-2531385:ℝ)+(-7081292:ℝ)*(-1506509:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2467707:ℝ)+(8202746:ℝ)*(447488:ℝ))+2*t*(-(484964:ℝ)*(447488:ℝ)+(8202746:ℝ)*(2467707:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 5 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1882341:ℝ)+(-1629746:ℝ)*(-1198025:ℝ))+2*t*(-(-1085807:ℝ)*(-1198025:ℝ)+(-1629746:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(2531385:ℝ)+(-7081292:ℝ)*(-1506509:ℝ))+2*t*(-(3883927:ℝ)*(-1506509:ℝ)+(-7081292:ℝ)*(2531385:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1619156:ℝ)+(8202746:ℝ)*(2323265:ℝ))+2*t*(-(484964:ℝ)*(2323265:ℝ)+(8202746:ℝ)*(1619156:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 6 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1882341:ℝ)+(-1629746:ℝ)*(-1198025:ℝ))+2*t*(-(-1085807:ℝ)*(-1198025:ℝ)+(-1629746:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((-190275:ℝ)*(-1882341:ℝ)+(-3287357:ℝ)*(-1198025:ℝ))+2*t*(-(-190275:ℝ)*(-1198025:ℝ)+(-3287357:ℝ)*(-1882341:ℝ))+(1+t^2)*((-190275:ℝ)*tx+(-3287357:ℝ)*ty)) ≤ (13270081031056:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1619156:ℝ)+(8202746:ℝ)*(2323265:ℝ))+2*t*(-(484964:ℝ)*(2323265:ℝ)+(8202746:ℝ)*(1619156:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 7 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-447488:ℝ)+(-1288961:ℝ)*(2467707:ℝ))+2*t*(-(-2798120:ℝ)*(2467707:ℝ)+(-1288961:ℝ)*(-447488:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-1882341:ℝ)+(-7081292:ℝ)*(-1198025:ℝ))+2*t*(-(3883927:ℝ)*(-1198025:ℝ)+(-7081292:ℝ)*(-1882341:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1619156:ℝ)+(8202746:ℝ)*(2323265:ℝ))+2*t*(-(484964:ℝ)*(2323265:ℝ)+(8202746:ℝ)*(1619156:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 8 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-447488:ℝ)+(-1288961:ℝ)*(2467707:ℝ))+2*t*(-(-2798120:ℝ)*(2467707:ℝ)+(-1288961:ℝ)*(-447488:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-1882341:ℝ)+(-7081292:ℝ)*(-1198025:ℝ))+2*t*(-(3883927:ℝ)*(-1198025:ℝ)+(-7081292:ℝ)*(-1882341:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2527714:ℝ)+(8202746:ℝ)*(-1163425:ℝ))+2*t*(-(484964:ℝ)*(-1163425:ℝ)+(8202746:ℝ)*(2527714:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 9 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-2467707:ℝ)+(-1629746:ℝ)*(-447488:ℝ))+2*t*(-(-1085807:ℝ)*(-447488:ℝ)+(-1629746:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(1198025:ℝ)+(-7081292:ℝ)*(-1882341:ℝ))+2*t*(-(3883927:ℝ)*(-1882341:ℝ)+(-7081292:ℝ)*(1198025:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1506509:ℝ)+(8202746:ℝ)*(2531385:ℝ))+2*t*(-(484964:ℝ)*(2531385:ℝ)+(8202746:ℝ)*(1506509:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 10 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-2323265:ℝ)+(-1629746:ℝ)*(1619156:ℝ))+2*t*(-(-1085807:ℝ)*(1619156:ℝ)+(-1629746:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(-447488:ℝ))+2*t*(-(3883927:ℝ)*(-447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1506509:ℝ)+(8202746:ℝ)*(2531385:ℝ))+2*t*(-(484964:ℝ)*(2531385:ℝ)+(8202746:ℝ)*(1506509:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 11 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1619156:ℝ)+(-1629746:ℝ)*(-2323265:ℝ))+2*t*(-(-1085807:ℝ)*(-2323265:ℝ)+(-1629746:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+2*t*(-(3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(447488:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(-2531385:ℝ)+(8202746:ℝ)*(1506509:ℝ))+2*t*(-(484964:ℝ)*(1506509:ℝ)+(8202746:ℝ)*(-2531385:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 12 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1619156:ℝ)+(-1629746:ℝ)*(-2323265:ℝ))+2*t*(-(-1085807:ℝ)*(-2323265:ℝ)+(-1629746:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+2*t*(-(3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(447488:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+2*t*(-(484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 13 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1619156:ℝ)+(-1629746:ℝ)*(-2323265:ℝ))+2*t*(-(-1085807:ℝ)*(-2323265:ℝ)+(-1629746:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+2*t*(-(3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(447488:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+2*t*(-(484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 14 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1619156:ℝ)+(-1629746:ℝ)*(-2323265:ℝ))+2*t*(-(-1085807:ℝ)*(-2323265:ℝ)+(-1629746:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+2*t*(-(3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(447488:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+2*t*(-(484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 15 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1619156:ℝ)+(-1629746:ℝ)*(-2323265:ℝ))+2*t*(-(-1085807:ℝ)*(-2323265:ℝ)+(-1629746:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+2*t*(-(3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(447488:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+2*t*(-(484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 16 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1619156:ℝ)+(-1629746:ℝ)*(-2323265:ℝ))+2*t*(-(-1085807:ℝ)*(-2323265:ℝ)+(-1629746:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+2*t*(-(3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(447488:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+2*t*(-(484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 17 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-2531385:ℝ)+(-1288961:ℝ)*(1506509:ℝ))+2*t*(-(-2798120:ℝ)*(1506509:ℝ)+(-1288961:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-1619156:ℝ)+(-7081292:ℝ)*(-2323265:ℝ))+2*t*(-(3883927:ℝ)*(-2323265:ℝ)+(-7081292:ℝ)*(-1619156:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+2*t*(-(484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 18 => ((1:ℝ)*((1-t^2)*((-3883927:ℝ)*(-2531385:ℝ)+(-2918707:ℝ)*(1506509:ℝ))+2*t*(-(-3883927:ℝ)*(1506509:ℝ)+(-2918707:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3883927:ℝ)*tx+(-2918707:ℝ)*ty)) ≤ (22686505395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-1619156:ℝ)+(-7081292:ℝ)*(-2323265:ℝ))+2*t*(-(3883927:ℝ)*(-2323265:ℝ)+(-7081292:ℝ)*(-1619156:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+2*t*(-(484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 19 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1198025:ℝ)+(-1629746:ℝ)*(-1882341:ℝ))+2*t*(-(-1085807:ℝ)*(-1882341:ℝ)+(-1629746:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(342930:ℝ)+(-7081292:ℝ)*(-1514090:ℝ))+2*t*(-(3883927:ℝ)*(-1514090:ℝ)+(-7081292:ℝ)*(342930:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(89255:ℝ)+(8202746:ℝ)*(2374877:ℝ))+2*t*(-(484964:ℝ)*(2374877:ℝ)+(8202746:ℝ)*(89255:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 20 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1198025:ℝ)+(-1629746:ℝ)*(-1882341:ℝ))+2*t*(-(-1085807:ℝ)*(-1882341:ℝ)+(-1629746:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((-190275:ℝ)*(-1198025:ℝ)+(-3287357:ℝ)*(-1882341:ℝ))+2*t*(-(-190275:ℝ)*(-1882341:ℝ)+(-3287357:ℝ)*(-1198025:ℝ))+(1+t^2)*((-190275:ℝ)*tx+(-3287357:ℝ)*ty)) ≤ (13270081031056:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2323265:ℝ)+(8202746:ℝ)*(1619156:ℝ))+2*t*(-(484964:ℝ)*(1619156:ℝ)+(8202746:ℝ)*(2323265:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 21 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-1506509:ℝ)+(-1288961:ℝ)*(2531385:ℝ))+2*t*(-(-2798120:ℝ)*(2531385:ℝ)+(-1288961:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-1198025:ℝ)+(-7081292:ℝ)*(-1882341:ℝ))+2*t*(-(3883927:ℝ)*(-1882341:ℝ)+(-7081292:ℝ)*(-1198025:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2323265:ℝ)+(8202746:ℝ)*(1619156:ℝ))+2*t*(-(484964:ℝ)*(1619156:ℝ)+(8202746:ℝ)*(2323265:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 22 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-1506509:ℝ)+(-1288961:ℝ)*(2531385:ℝ))+2*t*(-(-2798120:ℝ)*(2531385:ℝ)+(-1288961:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-1198025:ℝ)+(-7081292:ℝ)*(-1882341:ℝ))+2*t*(-(3883927:ℝ)*(-1882341:ℝ)+(-7081292:ℝ)*(-1198025:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2323265:ℝ)+(8202746:ℝ)*(1619156:ℝ))+2*t*(-(484964:ℝ)*(1619156:ℝ)+(8202746:ℝ)*(2323265:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 23 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-2531385:ℝ)+(-1629746:ℝ)*(-1506509:ℝ))+2*t*(-(-1085807:ℝ)*(-1506509:ℝ)+(-1629746:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(1882341:ℝ)+(-7081292:ℝ)*(-1198025:ℝ))+2*t*(-(3883927:ℝ)*(-1198025:ℝ)+(-7081292:ℝ)*(1882341:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(447488:ℝ)+(8202746:ℝ)*(2467707:ℝ))+2*t*(-(484964:ℝ)*(2467707:ℝ)+(8202746:ℝ)*(447488:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 24 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-2531385:ℝ)+(-1629746:ℝ)*(-1506509:ℝ))+2*t*(-(-1085807:ℝ)*(-1506509:ℝ)+(-1629746:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((-190275:ℝ)*(-2531385:ℝ)+(-3287357:ℝ)*(-1506509:ℝ))+2*t*(-(-190275:ℝ)*(-1506509:ℝ)+(-3287357:ℝ)*(-2531385:ℝ))+(1+t^2)*((-190275:ℝ)*tx+(-3287357:ℝ)*ty)) ≤ (13270081031056:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(447488:ℝ)+(8202746:ℝ)*(2467707:ℝ))+2*t*(-(484964:ℝ)*(2467707:ℝ)+(8202746:ℝ)*(447488:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 25 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-1619156:ℝ)+(-1288961:ℝ)*(2323265:ℝ))+2*t*(-(-2798120:ℝ)*(2323265:ℝ)+(-1288961:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-2531385:ℝ)+(-7081292:ℝ)*(-1506509:ℝ))+2*t*(-(3883927:ℝ)*(-1506509:ℝ)+(-7081292:ℝ)*(-2531385:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1514090:ℝ)+(8202746:ℝ)*(342930:ℝ))+2*t*(-(484964:ℝ)*(342930:ℝ)+(8202746:ℝ)*(1514090:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 26 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-1619156:ℝ)+(-1288961:ℝ)*(2323265:ℝ))+2*t*(-(-2798120:ℝ)*(2323265:ℝ)+(-1288961:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-2531385:ℝ)+(-7081292:ℝ)*(-1506509:ℝ))+2*t*(-(3883927:ℝ)*(-1506509:ℝ)+(-7081292:ℝ)*(-2531385:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(-1198025:ℝ))+2*t*(-(484964:ℝ)*(-1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 27 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-2323265:ℝ)+(-1629746:ℝ)*(-1619156:ℝ))+2*t*(-(-1085807:ℝ)*(-1619156:ℝ)+(-1629746:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(1506509:ℝ)+(-7081292:ℝ)*(-2531385:ℝ))+2*t*(-(3883927:ℝ)*(-2531385:ℝ)+(-7081292:ℝ)*(1506509:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+2*t*(-(484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 28 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-2467707:ℝ)+(-1629746:ℝ)*(447488:ℝ))+2*t*(-(-1085807:ℝ)*(447488:ℝ)+(-1629746:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-2323265:ℝ)+(-7081292:ℝ)*(-1619156:ℝ))+2*t*(-(3883927:ℝ)*(-1619156:ℝ)+(-7081292:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+2*t*(-(484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 29 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-2467707:ℝ)+(-1629746:ℝ)*(447488:ℝ))+2*t*(-(-1085807:ℝ)*(447488:ℝ)+(-1629746:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-2323265:ℝ)+(-7081292:ℝ)*(-1619156:ℝ))+2*t*(-(3883927:ℝ)*(-1619156:ℝ)+(-7081292:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1198025:ℝ)+(8202746:ℝ)*(1882341:ℝ))+2*t*(-(484964:ℝ)*(1882341:ℝ)+(8202746:ℝ)*(1198025:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 30 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-2467707:ℝ)+(-1629746:ℝ)*(447488:ℝ))+2*t*(-(-1085807:ℝ)*(447488:ℝ)+(-1629746:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-2323265:ℝ)+(-7081292:ℝ)*(-1619156:ℝ))+2*t*(-(3883927:ℝ)*(-1619156:ℝ)+(-7081292:ℝ)*(-2323265:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(1506509:ℝ)+(8202746:ℝ)*(-2531385:ℝ))+2*t*(-(484964:ℝ)*(-2531385:ℝ)+(8202746:ℝ)*(1506509:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 31 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-447488:ℝ)+(-1629746:ℝ)*(-2467707:ℝ))+2*t*(-(-1085807:ℝ)*(-2467707:ℝ)+(-1629746:ℝ)*(-447488:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(1619156:ℝ)+(-7081292:ℝ)*(-2323265:ℝ))+2*t*(-(3883927:ℝ)*(-2323265:ℝ)+(-7081292:ℝ)*(1619156:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2531385:ℝ)+(8202746:ℝ)*(1506509:ℝ))+2*t*(-(484964:ℝ)*(1506509:ℝ)+(8202746:ℝ)*(2531385:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 32 => ((1:ℝ)*((1-t^2)*((-2798120:ℝ)*(-1882341:ℝ)+(-1288961:ℝ)*(1198025:ℝ))+2*t*(-(-2798120:ℝ)*(1198025:ℝ)+(-1288961:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2798120:ℝ)*tx+(-1288961:ℝ)*ty)) ≤ (14096808394542:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+2*t*(-(3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(-447488:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2531385:ℝ)+(8202746:ℝ)*(1506509:ℝ))+2*t*(-(484964:ℝ)*(1506509:ℝ)+(8202746:ℝ)*(2531385:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | 33 => ((1:ℝ)*((1-t^2)*((-1085807:ℝ)*(-1882341:ℝ)+(-1629746:ℝ)*(1198025:ℝ))+2*t*(-(-1085807:ℝ)*(1198025:ℝ)+(-1629746:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1085807:ℝ)*tx+(-1629746:ℝ)*ty)) ≤ (8695905395535:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3883927:ℝ)*(-447488:ℝ)+(-7081292:ℝ)*(-2467707:ℝ))+2*t*(-(3883927:ℝ)*(-2467707:ℝ)+(-7081292:ℝ)*(-447488:ℝ))+(1+t^2)*((3883927:ℝ)*tx+(-7081292:ℝ)*ty)) ≤ (19622356041668:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((484964:ℝ)*(2531385:ℝ)+(8202746:ℝ)*(1506509:ℝ))+2*t*(-(484964:ℝ)*(1506509:ℝ)+(8202746:ℝ)*(2531385:ℝ))+(1+t^2)*((484964:ℝ)*tx+(8202746:ℝ)*ty)) ≤ (2613631367172:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A309000Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A309000Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A309000Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (33472304998:ℝ) (8116230886878:ℝ) (3259335321949:ℝ) (-1085807:ℝ) (-1629746:ℝ) (-190275:ℝ) (-3287357:ℝ) (484964:ℝ) (8202746:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8695905395535:ℝ) (13270081031056:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A309000Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (33472304998:ℝ) (8116230886878:ℝ) (3259335321949:ℝ) (-1085807:ℝ) (-1629746:ℝ) (-190275:ℝ) (-3287357:ℝ) (484964:ℝ) (8202746:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8695905395535:ℝ) (13270081031056:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A309000Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A309000Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A309000Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (33472304998:ℝ) (8116230886878:ℝ) (3259335321949:ℝ) (-1085807:ℝ) (-1629746:ℝ) (-190275:ℝ) (-3287357:ℝ) (484964:ℝ) (8202746:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (8695905395535:ℝ) (13270081031056:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A309000Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A309000Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A309000Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A309000Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A309000Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (-2531385:ℝ) (1506509:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A309000Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A309000Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A309000Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A309000Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A309000Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A309000Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A309000Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (30443398841994:ℝ) (38839266116073:ℝ) (-3883927:ℝ) (-2918707:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (22686505395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A309000Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A309000Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (33472304998:ℝ) (8116230886878:ℝ) (3259335321949:ℝ) (-1085807:ℝ) (-1629746:ℝ) (-190275:ℝ) (-3287357:ℝ) (484964:ℝ) (8202746:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (8695905395535:ℝ) (13270081031056:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A309000Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A309000Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A309000Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A309000Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (33472304998:ℝ) (8116230886878:ℝ) (3259335321949:ℝ) (-1085807:ℝ) (-1629746:ℝ) (-190275:ℝ) (-3287357:ℝ) (484964:ℝ) (8202746:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (8695905395535:ℝ) (13270081031056:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A309000Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A309000Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A309000Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A309000Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_29 (t tx ty : ℝ) (h : support_0 29 t tx ty) : Late768A309000Charts.poly_0 29 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_30 (t tx ty : ℝ) (h : support_0 30 t tx ty) : Late768A309000Charts.poly_0 30 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_31 (t tx ty : ℝ) (h : support_0 31 t tx ty) : Late768A309000Charts.poly_0 31 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_32 (t tx ty : ℝ) (h : support_0 32 t tx ty) : Late768A309000Charts.poly_0 32 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (22327167955116:ℝ) (24820535200887:ℝ) (-2798120:ℝ) (-1288961:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (14096808394542:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_33 (t tx ty : ℝ) (h : support_0 33 t tx ty) : Late768A309000Charts.poly_0 33 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35293038357030:ℝ) (8116230886878:ℝ) (14018730915186:ℝ) (-1085807:ℝ) (-1629746:ℝ) (3883927:ℝ) (-7081292:ℝ) (484964:ℝ) (8202746:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (8695905395535:ℝ) (19622356041668:ℝ) (2613631367172:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A309000Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
#print axioms row_0_0
end Late768A309000Raw
end

section
namespace Late768A309000CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2798120:ℝ)*x+(-1288961:ℝ)*y ≤ (14096808394542:ℝ)/1
def cap_1 (x y : ℝ) : Prop := (-3883927:ℝ)*x+(-2918707:ℝ)*y ≤ (22686505395535:ℝ)/1
def cap_2 (x y : ℝ) : Prop := (-1085807:ℝ)*x+(-1629746:ℝ)*y ≤ (8695905395535:ℝ)/1
def cap_3 (x y : ℝ) : Prop := (-190275:ℝ)*x+(-3287357:ℝ)*y ≤ (13270081031056:ℝ)/1
def cap_4 (x y : ℝ) : Prop := (3883927:ℝ)*x+(-7081292:ℝ)*y ≤ (19622356041668:ℝ)/1
def cap_5 (x y : ℝ) : Prop := (484964:ℝ)*x+(8202746:ℝ)*y ≤ (2613631367172:ℝ)/1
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
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309000Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309000Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309000Raw.support_0 2 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309000Raw.support_0 3 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A309000Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A309000Raw.support_0 5 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A309000Raw.support_0 6 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A309000Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A309000Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A309000Raw.support_0 9 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A309000Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309000Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309000Raw.support_0 12 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309000Raw.support_0 13 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309000Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309000Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309000Raw.support_0 16 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309000Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A309000Raw.support_0 18 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A309000Raw.support_0 19 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A309000Raw.support_0 20 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A309000Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A309000Raw.support_0 22 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A309000Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A309000Raw.support_0 24 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A309000Raw.support_0 25 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A309000Raw.support_0 26 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A309000Raw.support_0 27 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A309000Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_29 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A309000Raw.support_0 29 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_30 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A309000Raw.support_0 30 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_31 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A309000Raw.support_0 31 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_32 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A309000Raw.support_0 32 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
theorem row_0_33 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A309000Raw.support_0 33 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A309000Raw.support_0]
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
end Late768A309000CapRows
end

section
namespace Late768A309000Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A309000CapRows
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
end Late768A309000Position
end

section
namespace Late768A309000Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A309000CapRows Late768A309000Position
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
end Late768A309000Container

end

section
namespace Late768A309000Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A309000Charts.hand_0 j = hand → Late768A309000Charts.quarter_0 j = quarter → Late768A309000Raw.support_0 j t tx ty) : False := by
  apply Late768A309000Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 34 := by
    by_contra hn
    have hout : Late768A309000Charts.hand_0 j = 99 := by
      unfold Late768A309000Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A309000Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A309000Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A309000Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A309000Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A309000Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A309000Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A309000Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A309000Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A309000Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A309000Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A309000Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A309000Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A309000Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A309000Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A309000Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A309000Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A309000Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A309000Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A309000Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A309000Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A309000Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A309000Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A309000Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A309000Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A309000Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A309000Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A309000Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A309000Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A309000Raw.row_0_28 t tx ty (hs 28 hj hk)
  case «29» => exact Late768A309000Raw.row_0_29 t tx ty (hs 29 hj hk)
  case «30» => exact Late768A309000Raw.row_0_30 t tx ty (hs 30 hj hk)
  case «31» => exact Late768A309000Raw.row_0_31 t tx ty (hs 31 hj hk)
  case «32» => exact Late768A309000Raw.row_0_32 t tx ty (hs 32 hj hk)
  case «33» => exact Late768A309000Raw.row_0_33 t tx ty (hs 33 hj hk)
end Late768A309000Terminal
end

section
namespace Late768A309000Exclusion
open FifthStrict FifthStrict.CircleChart Late768A309000CapRows Late768A309000Container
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
  apply Late768A309000Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A309000Charts.hand_0 j) (Late768A309000Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 34 := by
    by_contra hn
    have hout : Late768A309000Charts.hand_0 j = 99 := by
      unfold Late768A309000Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «29» => exact row_0_29 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «30» => exact row_0_30 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «31» => exact row_0_31 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «32» => exact row_0_32 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
  case «33» => exact row_0_33 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A309000Charts.hand_0,Late768A309000Charts.quarter_0] using hrow)
end Late768A309000Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A309000CapRows Late768A309000Container
open scoped ENNReal
namespace FifthLate768A309000
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A309000Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans (by norm_num [FifthLate768A309000Caps.budget,U4,U4Q])
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [cap,cap_0,div_one] using FifthLate768A309000Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_1,div_one] using FifthLate768A309000Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_2,div_one] using FifthLate768A309000Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_3,div_one] using FifthLate768A309000Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_4,div_one] using FifthLate768A309000Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_5,div_one] using FifthLate768A309000Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A309000
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A309000
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A309000Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A309000
end
