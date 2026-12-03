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
namespace FifthLate768A305004
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30631, 2, 0], SHA256 ade28884ee342575fe05686165b9277738b1f790acaf1a53e7d78df91afb34a5
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-1889852403086195/9007199254740992), (-14959072234476577/72057594037927936), (-881307163589471/2251799813685248), (-28097421321826391/72057594037927936)⟩, ⟨(1182047691353941/18014398509481984), (4845944579076711/72057594037927936), (924768489788465/36028797018963968), (2017688855804887/72057594037927936)⟩, ⟨(-7810392484609627/18014398509481984), (-15558002565314375/36028797018963968), (1990001393983601/36028797018963968), (2071823687444405/36028797018963968)⟩, ⟨(-28799754173386709/72057594037927936), (-28464579360877847/72057594037927936), (942596025246649/18014398509481984), (3988593606140051/72057594037927936)⟩, ⟨(-27073821019868455/72057594037927936), (-26744537692548921/72057594037927936), (-10091875841708237/36028797018963968), (-9985935144494073/36028797018963968)⟩, ⟨(-774796846292433/18014398509481984), (-2764697718211263/72057594037927936), (-21599978913623983/72057594037927936), (-2674157409644255/9007199254740992)⟩, ⟨(1440080514067353/72057594037927936), (1768689240913421/72057594037927936), (989306092423577/36028797018963968), (1100991411986903/36028797018963968)⟩, ⟨(-272679213387037/562949953421312), (-34611483383147953/72057594037927936), (-2667280625261585/72057594037927936), (-2603029816004453/72057594037927936)⟩, ⟨(1528849213394191/4503599627370496), (24760167103514651/72057594037927936), (-1556615056498557/18014398509481984), (-6169408703465993/72057594037927936)⟩, ⟨(28065683053078669/72057594037927936), (7089284745867863/18014398509481984), (135632797526705/18014398509481984), (37923874960247/4503599627370496)⟩, ⟨(-31305967433583935/72057594037927936), (-7751846936094085/18014398509481984), (513613759696045/9007199254740992), (4165961600096595/72057594037927936)⟩]
def points : Fin 6 → PQ := ![((-1/2), (0)), ((-3711549/10000000), (-2771653/10000000)), ((-2085819/10000000), (-1946261/5000000)), ((4999999/10000000), (0)), ((778979/2000000), (75291/10000000)), ((-4305973/10000000), (567907/10000000))]
def triangles : Fin 6 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,11⟩, ⟨0,1,11⟩, ⟨0,11,3⟩, ⟨0,1,11⟩], ![⟨0,11,12⟩, ⟨0,1,4⟩, ⟨0,1,12⟩, ⟨0,1,4⟩]]
def cert (j : Fin 6) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A305004
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A305004
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71331897332953441),(344604553604916212,344869090411386463),(3597886077638097,3742001265713952),(-13851978418737569,-13768465309176072),(-7434660120913795,-7334798065236749),(-14361341137461124,-14073110761309414),(-8983794948197474,-8818526913611285),(-3417015353110497,-3128784976958787),(-1030890002543833,-1029608623353800)]
def sourceAngles : Fin 3 → Angle := ![Late768FastAngles.a3,Late768FastAngles.a5,Late768FastAngles.a0]
theorem angleChecks : ∀ i, AngleCheck sourceBox (sourceAngles i) i := by
  intro i
  fin_cases i
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t3⟩ <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, Late768FastAngles.t5⟩ <;> decide +kernel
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
end FifthLate768A305004
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305004 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305004Caps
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
theorem core0_val2 : core0 2 = (⟨(-2085819/10000000),(-1946261/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-2085819/10000000),(-1946261/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(778979/2000000),(75291/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((778979/2000000),(75291/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(-4305973/10000000),(567907/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((-4305973/10000000),(567907/10000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A305004Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305004 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305004Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305004Cap00_u_eq : (core0 0-core0 1) = plane ((-1288451/10000000),(2771653/10000000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305004Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A305004Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305004Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (2771653/20000000) := by
  rw [Late768A305004Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A305004Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (2771653/20000000) := by
  rw [Late768A305004Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A305004Cap00_scale (x : ℂ) : (-2771653:ℝ)*(10000000*x.re)+(-1288451:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A305004Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305004Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 0]
private theorem Late768A305004Cap00_cond : FanConditions Late768A305004Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A305004Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A305004Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A305004Cap00_area_val : shoelace Late768A305004Cap00_chain = (23869559913933/100000000000000) := by
  norm_num [shoelace,Late768A305004Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A305004Cap00_in_half : ∀ p ∈ Late768A305004Cap00_chain, cross (core0 0-core0 1) p ≤ (2771653/20000000) := by
  intro p hp; simp only [Late768A305004Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305004Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2771653:ℝ)*(10000000*x.re)+(-1288451:ℝ)*(10000000*x.im) ≤ (14006951112134) := by
  let K := convexHull ℝ {x | x ∈ Late768A305004Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305004Cap00_chain at hp
    simp only [Late768A305004Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305004Cap00_chain Late768A305004Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A305004Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305004Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap00_chain])
  have g := CapGeometry.straight_cap Late768A305004Cap00_dir Late768A305004Cap00_base_a Late768A305004Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A305004Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23869559913933/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305004Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A305004Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305004 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305004Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305004Cap01_u_eq : (core0 0-core0 2) = plane ((-2914181/10000000),(1946261/5000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305004Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A305004Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305004Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (1946261/10000000) := by
  rw [Late768A305004Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A305004Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (1946261/10000000) := by
  rw [Late768A305004Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A305004Cap01_scale (x : ℂ) : (-3892522:ℝ)*(10000000*x.re)+(-2914181:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A305004Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305004Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 0]
private theorem Late768A305004Cap01_cond : FanConditions Late768A305004Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A305004Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A305004Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A305004Cap01_area_val : shoelace Late768A305004Cap01_chain = (8935469036019/40000000000000) := by
  norm_num [shoelace,Late768A305004Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A305004Cap01_in_half : ∀ p ∈ Late768A305004Cap01_chain, cross (core0 0-core0 2) p ≤ (1946261/10000000) := by
  intro p hp; simp only [Late768A305004Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305004Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3892522:ℝ)*(10000000*x.re)+(-2914181:ℝ)*(10000000*x.im) ≤ (22673070759905) := by
  let K := convexHull ℝ {x | x ∈ Late768A305004Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305004Cap01_chain at hp
    simp only [Late768A305004Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305004Cap01_chain Late768A305004Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A305004Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305004Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap01_chain])
  have g := CapGeometry.straight_cap Late768A305004Cap01_dir Late768A305004Cap01_base_a Late768A305004Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A305004Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((8935469036019/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305004Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A305004Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305004 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305004Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305004Cap02_u_eq : (core0 1-core0 2) = plane ((-162573/1000000),(1120869/10000000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305004Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A305004Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305004Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (8666119647771/100000000000000) := by
  rw [Late768A305004Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A305004Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (8666119647771/100000000000000) := by
  rw [Late768A305004Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A305004Cap02_scale (x : ℂ) : (-1120869:ℝ)*(10000000*x.re)+(-1625730:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A305004Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305004Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 0,core0 1]
private theorem Late768A305004Cap02_cond : FanConditions Late768A305004Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A305004Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A305004Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A305004Cap02_area_val : shoelace Late768A305004Cap02_chain = (23869559913933/100000000000000) := by
  norm_num [shoelace,Late768A305004Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A305004Cap02_in_half : ∀ p ∈ Late768A305004Cap02_chain, cross (core0 1-core0 2) p ≤ (8666119647771/100000000000000) := by
  intro p hp; simp only [Late768A305004Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305004Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1120869:ℝ)*(10000000*x.re)+(-1625730:ℝ)*(10000000*x.im) ≤ (8814805759905) := by
  let K := convexHull ℝ {x | x ∈ Late768A305004Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305004Cap02_chain at hp
    simp only [Late768A305004Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305004Cap02_chain Late768A305004Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A305004Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305004Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap02_chain])
  have g := CapGeometry.straight_cap Late768A305004Cap02_dir Late768A305004Cap02_base_a Late768A305004Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A305004Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23869559913933/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305004Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A305004Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305004 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305004Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305004Cap03_u_eq : (core0 1-core0 3) = plane ((-2177887/2500000),(-2771653/10000000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305004Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A305004Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305004Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (13858262228347/100000000000000) := by
  rw [Late768A305004Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A305004Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (13858262228347/100000000000000) := by
  rw [Late768A305004Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A305004Cap03_scale (x : ℂ) : (2771653:ℝ)*(10000000*x.re)+(-8711548:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A305004Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305004Cap03_chain := [core0 3,core0 4,core0 5,core0 0,core0 1]
private theorem Late768A305004Cap03_cond : FanConditions Late768A305004Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A305004Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A305004Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A305004Cap03_area_val : shoelace Late768A305004Cap03_chain = (8367164075241/50000000000000) := by
  norm_num [shoelace,Late768A305004Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A305004Cap03_in_half : ∀ p ∈ Late768A305004Cap03_chain, cross (core0 1-core0 3) p ≤ (13858262228347/100000000000000) := by
  intro p hp; simp only [Late768A305004Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305004Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (2771653:ℝ)*(10000000*x.re)+(-8711548:ℝ)*(10000000*x.im) ≤ (28277411867383) := by
  let K := convexHull ℝ {x | x ∈ Late768A305004Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305004Cap03_chain at hp
    simp only [Late768A305004Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305004Cap03_chain Late768A305004Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A305004Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305004Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap03_chain])
  have g := CapGeometry.straight_cap Late768A305004Cap03_dir Late768A305004Cap03_base_a Late768A305004Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A305004Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((8367164075241/50000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305004Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A305004Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305004 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305004Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305004Cap04_u_eq : (core0 2-core0 3) = plane ((-3542909/5000000),(-1946261/5000000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305004Cap04_dir : (core0 2-core0 3) ≠ 0 := by
  rw [Late768A305004Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305004Cap04_base_a : cross (core0 2-core0 3) (core0 3) = (9731303053739/50000000000000) := by
  rw [Late768A305004Cap04_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A305004Cap04_base_b : cross (core0 2-core0 3) (core0 2) = (9731303053739/50000000000000) := by
  rw [Late768A305004Cap04_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A305004Cap04_scale (x : ℂ) : (3892522:ℝ)*(10000000*x.re)+(-7085818:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [Late768A305004Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305004Cap04_chain := [core0 3,core0 4,core0 5,core0 0,core0 1,core0 2]
private theorem Late768A305004Cap04_cond : FanConditions Late768A305004Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A305004Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A305004Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A305004Cap04_area_val : shoelace Late768A305004Cap04_chain = (23869559913933/100000000000000) := by
  norm_num [shoelace,Late768A305004Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A305004Cap04_in_half : ∀ p ∈ Late768A305004Cap04_chain, cross (core0 2-core0 3) p ≤ (9731303053739/50000000000000) := by
  intro p hp; simp only [Late768A305004Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305004Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3892522:ℝ)*(10000000*x.re)+(-7085818:ℝ)*(10000000*x.im) ≤ (19611292219612) := by
  let K := convexHull ℝ {x | x ∈ Late768A305004Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305004Cap04_chain at hp
    simp only [Late768A305004Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305004Cap04_chain Late768A305004Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A305004Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305004Cap04_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap04_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap04_chain])
  have g := CapGeometry.straight_cap Late768A305004Cap04_dir Late768A305004Cap04_base_a Late768A305004Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A305004Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23869559913933/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305004Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A305004Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305004 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305004Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305004Cap05_u_eq : (core0 4-core0 5) = plane ((2050217/2500000),(-61577/1250000)) := by
  rw [core0_val4,core0_val5]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305004Cap05_dir : (core0 4-core0 5) ≠ 0 := by
  rw [Late768A305004Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305004Cap05_base_a : cross (core0 4-core0 5) (core0 5) = (634034786977/25000000000000) := by
  rw [Late768A305004Cap05_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A305004Cap05_base_b : cross (core0 4-core0 5) (core0 4) = (634034786977/25000000000000) := by
  rw [Late768A305004Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A305004Cap05_scale (x : ℂ) : (492616:ℝ)*(10000000*x.re)+(8200868:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 4-core0 5) x := by
  rw [Late768A305004Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305004Cap05_chain := [core0 5,core0 0,core0 1,core0 2,core0 3,core0 4]
private theorem Late768A305004Cap05_cond : FanConditions Late768A305004Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A305004Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A305004Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,cross]
private theorem Late768A305004Cap05_area_val : shoelace Late768A305004Cap05_chain = (23869559913933/100000000000000) := by
  norm_num [shoelace,Late768A305004Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,Finset.sum_range_succ,cross]
private theorem Late768A305004Cap05_in_half : ∀ p ∈ Late768A305004Cap05_chain, cross (core0 4-core0 5) p ≤ (634034786977/25000000000000) := by
  intro p hp; simp only [Late768A305004Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305004Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (492616:ℝ)*(10000000*x.re)+(8200868:ℝ)*(10000000*x.im) ≤ (2684825260042) := by
  let K := convexHull ℝ {x | x ∈ Late768A305004Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305004Cap05_chain at hp
    simp only [Late768A305004Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305004Cap05_chain Late768A305004Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A305004Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305004Cap05_area_val] at flo
  have memA : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap05_chain])
  have memB : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305004Cap05_chain])
  have g := CapGeometry.straight_cap Late768A305004Cap05_dir Late768A305004Cap05_base_a Late768A305004Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A305004Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23869559913933/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305004Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A305004Caps
end

section
namespace Late768A305004OuterData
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
-- source cell 270, route 8951-0-8, SHA256 ade28884ee342575fe05686165b9277738b1f790acaf1a53e7d78df91afb34a5, outer precision 32
def data_0_0 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 8814805759905, 19611292219612, 2684825260042, 1, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 8814805759905, 19611292219612, 2684825260042, 1, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1506509, -2531385, -1163425, -2527714, 342930, 1514090, 8814805759905, 19611292219612, 2684825260042, 1, 6, 32⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-1120869, -1625730, 2771653, -8711548, 492616, 8200868, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8814805759905, 28277411867383, 2684825260042, 1, 7, 32⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-1120869, -1625730, 2771653, -8711548, 492616, 8200868, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8814805759905, 28277411867383, 2684825260042, 1, 1, 4⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 14006951112134, 19611292219612, 2684825260042, 1, 1, 2⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 8814805759905, 19611292219612, 2684825260042, 1, 0, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-1120869, -1625730, 2771653, -8711548, 492616, 8200868, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 8814805759905, 28277411867383, 2684825260042, 1, 1, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 14006951112134, 19611292219612, 2684825260042, 1, 2, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 14006951112134, 19611292219612, 2684825260042, 1, 3, 4⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 8814805759905, 19611292219612, 2684825260042, 1, 0, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 8814805759905, 19611292219612, 2684825260042, 1, 1, 2⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, -2531385, 1506509, 8814805759905, 19611292219612, 2684825260042, 1, 0, 256⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, -2531385, 1506509, 8814805759905, 19611292219612, 2684825260042, 1, 4, 1024⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8814805759905, 19611292219612, 2684825260042, 1, 5, 1024⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8814805759905, 19611292219612, 2684825260042, 1, 3, 512⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8814805759905, 19611292219612, 2684825260042, 1, 1, 128⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8814805759905, 19611292219612, 2684825260042, 1, 1, 64⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8814805759905, 19611292219612, 2684825260042, 1, 1, 32⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8814805759905, 19611292219612, 2684825260042, 1, 1, 16⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8814805759905, 19611292219612, 2684825260042, 1, 1, 8⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 14006951112134, 19611292219612, 2684825260042, 1, 1, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-3892522, -2914181, 3892522, -7085818, 492616, 8200868, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 22673070759905, 19611292219612, 2684825260042, 1, 1, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 8814805759905, 19611292219612, 2684825260042, 1, 0, 8⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-1120869, -1625730, 2771653, -8711548, 492616, 8200868, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 8814805759905, 28277411867383, 2684825260042, 1, 1, 8⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 14006951112134, 19611292219612, 2684825260042, 1, 1, 4⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 14006951112134, 19611292219612, 2684825260042, 1, 1, 2⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 8814805759905, 19611292219612, 2684825260042, 1, 0, 4⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1120869, -1625730, 2771653, -8711548, 492616, 8200868, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 8814805759905, 28277411867383, 2684825260042, 1, 1, 4⟩
theorem row_0_28 : valid data_0_28 = true := by decide +kernel
def data_0_29 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 14006951112134, 19611292219612, 2684825260042, 1, 2, 4⟩
theorem row_0_29 : valid data_0_29 = true := by decide +kernel
def data_0_30 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 14006951112134, 19611292219612, 2684825260042, 1, 3, 4⟩
theorem row_0_30 : valid data_0_30 = true := by decide +kernel
def data_0_31 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 8814805759905, 19611292219612, 2684825260042, 1, 0, 2⟩
theorem row_0_31 : valid data_0_31 = true := by decide +kernel
def data_0_32 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8814805759905, 19611292219612, 2684825260042, 1, 2, 4⟩
theorem row_0_32 : valid data_0_32 = true := by decide +kernel
def data_0_33 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8814805759905, 19611292219612, 2684825260042, 1, 6, 8⟩
theorem row_0_33 : valid data_0_33 = true := by decide +kernel
def data_0_34 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8814805759905, 19611292219612, 2684825260042, 1, 224, 256⟩
theorem row_0_34 : valid data_0_34 = true := by decide +kernel
def data_0_35 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8814805759905, 19611292219612, 2684825260042, 1, 225, 256⟩
theorem row_0_35 : valid data_0_35 = true := by decide +kernel
def data_0_36 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8814805759905, 19611292219612, 2684825260042, 1, 113, 128⟩
theorem row_0_36 : valid data_0_36 = true := by decide +kernel
def data_0_37 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8814805759905, 19611292219612, 2684825260042, 1, 57, 64⟩
theorem row_0_37 : valid data_0_37 = true := by decide +kernel
def data_0_38 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8814805759905, 19611292219612, 2684825260042, 1, 29, 32⟩
theorem row_0_38 : valid data_0_38 = true := by decide +kernel
def data_0_39 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8814805759905, 19611292219612, 2684825260042, 1, 15, 16⟩
theorem row_0_39 : valid data_0_39 = true := by decide +kernel
def data_0_40 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 8814805759905, 19611292219612, 2684825260042, 1, 0, 4⟩
theorem row_0_40 : valid data_0_40 = true := by decide +kernel
def data_0_41 : Row := ⟨-2771653, -1288451, 3892522, -7085818, 492616, 8200868, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 14006951112134, 19611292219612, 2684825260042, 1, 1, 4⟩
theorem row_0_41 : valid data_0_41 = true := by decide +kernel
def data_0_42 : Row := ⟨-1120869, -1625730, 3892522, -7085818, 492616, 8200868, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 8814805759905, 19611292219612, 2684825260042, 1, 1, 2⟩
theorem row_0_42 : valid data_0_42 = true := by decide +kernel
theorem cover_0_0_0 : contiguous [(0, 4), (4, 6), (6, 7), (7, 8), (8, 16), (16, 32)] 0 32 = true := by decide +kernel
theorem cover_0_0_1 : contiguous [(0, 1), (1, 2), (2, 3), (3, 4)] 0 4 = true := by decide +kernel
theorem cover_0_0_2 : contiguous [(0, 1), (1, 2)] 0 2 = true := by decide +kernel
theorem cover_0_0_3 : contiguous [(0, 4), (4, 5), (5, 6), (6, 8), (8, 16), (16, 32), (32, 64), (64, 128), (128, 256), (256, 512), (512, 1024)] 0 1024 = true := by decide +kernel
theorem cover_0_1_0 : contiguous [(0, 1), (1, 2), (2, 4), (4, 8)] 0 8 = true := by decide +kernel
theorem cover_0_1_1 : contiguous [(0, 1), (1, 2), (2, 3), (3, 4)] 0 4 = true := by decide +kernel
theorem cover_0_1_2 : contiguous [(0, 128), (128, 192), (192, 224), (224, 225), (225, 226), (226, 228), (228, 232), (232, 240), (240, 256)] 0 256 = true := by decide +kernel
theorem cover_0_1_3 : contiguous [(0, 1), (1, 2), (2, 4)] 0 4 = true := by decide +kernel
#print axioms row_0_0
#print axioms cover_0_0_0
end Late768A305004OuterData
end

section
namespace FifthLate768A305004AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (71444088461964696044814852:ℝ)+(-429817927083281481145942992:ℝ)*t+(-1101508734900186681412388748:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (71444088461964696044814852:ℝ) (-429817927083281481145942992:ℝ) (-1101508734900186681412388748:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (14228459874088563682411668:ℝ)+(176013704933167474858946736:ℝ)*t+(-1044293106312310549049985564:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (14228459874088563682411668:ℝ) (176013704933167474858946736:ℝ) (-1044293106312310549049985564:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (6:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (7:ℝ)) : 0 < (-17600423362757943679660260:ℝ)+(334963623024690403676615232:ℝ)*t+(-1012464223075464041687913636:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-17600423362757943679660260:ℝ) (334963623024690403676615232:ℝ) (-1012464223075464041687913636:ℝ) (6:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (7:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (8:ℝ)) : 0 < (-137228419608345561038865300:ℝ)+(888324376428310245854606880:ℝ)*t+(-890340905690345557419584580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-137228419608345561038865300:ℝ) (888324376428310245854606880:ℝ) (-890340905690345557419584580:ℝ) (7:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-137228419608345561038865300:ℝ)+(888324376428310245854606880:ℝ)*t+(-890340905690345557419584580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-137228419608345561038865300:ℝ) (888324376428310245854606880:ℝ) (-890340905690345557419584580:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-576630998636366564242274736:ℝ)+(2373015223966384345897960032:ℝ)*t+(-1414435583374572843562134672:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-576630998636366564242274736:ℝ) (2373015223966384345897960032:ℝ) (-1414435583374572843562134672:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (84187900230610198344530604:ℝ)+(265335855208170490219118544:ℝ)*t+(-1114252546668832183712104500:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (84187900230610198344530604:ℝ) (265335855208170490219118544:ℝ) (-1114252546668832183712104500:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-77072404052189271295416396:ℝ)+(770053360155332966171491824:ℝ)*t+(-950496921246501847163033484:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-77072404052189271295416396:ℝ) (770053360155332966171491824:ℝ) (-950496921246501847163033484:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-549126647156312270729701176:ℝ)+(1919060821582075143148639536:ℝ)*t+(-1441939934854627137074708232:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-549126647156312270729701176:ℝ) (1919060821582075143148639536:ℝ) (-1441939934854627137074708232:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1243067060778734246846835768:ℝ)+(2371158151268395384732889904:ℝ)*t+(-747999521232205160957573640:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1243067060778734246846835768:ℝ) (2371158151268395384732889904:ℝ) (-747999521232205160957573640:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (66572630946184175878369788:ℝ)+(546137860938968288023046640:ℝ)*t+(-1096637277384406161245943684:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (66572630946184175878369788:ℝ) (546137860938968288023046640:ℝ) (-1096637277384406161245943684:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-263188999320995013713585820:ℝ)+(1035755262252035503051983648:ℝ)*t+(-766875647117226971653988076:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-263188999320995013713585820:ℝ) (1035755262252035503051983648:ℝ) (-766875647117226971653988076:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (0:ℝ) ≤ (256:ℝ)*t) (hu : (256:ℝ)*t ≤ (1:ℝ)) : 0 < (2845307906906758842204876:ℝ)+(-503686647796231957940402256:ℝ)*t+(-1032909954345128744209778772:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (2845307906906758842204876:ℝ) (-503686647796231957940402256:ℝ) (-1032909954345128744209778772:ℝ) (0:ℝ) (256:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (4:ℝ) ≤ (1024:ℝ)*t) (hu : (1024:ℝ)*t ≤ (5:ℝ)) : 0 < (2845307906906758842204876:ℝ)+(-503686647796231957940402256:ℝ)*t+(-1032909954345128744209778772:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (2845307906906758842204876:ℝ) (-503686647796231957940402256:ℝ) (-1032909954345128744209778772:ℝ) (4:ℝ) (1024:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (5:ℝ) ≤ (1024:ℝ)*t) (hu : (1024:ℝ)*t ≤ (6:ℝ)) : 0 < (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-2228762562918139087331316:ℝ) (533728914364109188272656592:ℝ) (-1027835883875303846280242580:ℝ) (5:ℝ) (1024:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (3:ℝ) ≤ (512:ℝ)*t) (hu : (512:ℝ)*t ≤ (4:ℝ)) : 0 < (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-2228762562918139087331316:ℝ) (533728914364109188272656592:ℝ) (-1027835883875303846280242580:ℝ) (3:ℝ) (512:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (2:ℝ)) : 0 < (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-2228762562918139087331316:ℝ) (533728914364109188272656592:ℝ) (-1027835883875303846280242580:ℝ) (1:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (2:ℝ)) : 0 < (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-2228762562918139087331316:ℝ) (533728914364109188272656592:ℝ) (-1027835883875303846280242580:ℝ) (1:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (1:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (2:ℝ)) : 0 < (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-2228762562918139087331316:ℝ) (533728914364109188272656592:ℝ) (-1027835883875303846280242580:ℝ) (1:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (1:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (2:ℝ)) : 0 < (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-2228762562918139087331316:ℝ) (533728914364109188272656592:ℝ) (-1027835883875303846280242580:ℝ) (1:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-2228762562918139087331316:ℝ) (533728914364109188272656592:ℝ) (-1027835883875303846280242580:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-326241689050516451652186840:ℝ)+(2165445559277872278627858480:ℝ)*t+(-1664824892960422956152222568:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-326241689050516451652186840:ℝ) (2165445559277872278627858480:ℝ) (-1664824892960422956152222568:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-583572793483351416226176084:ℝ)+(3344565484530865067530973472:ℝ)*t+(-2427027697530006757562423508:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-583572793483351416226176084:ℝ) (3344565484530865067530973472:ℝ) (-2427027697530006757562423508:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (20676672171880817235003564:ℝ)+(34142908213715584282449120:ℝ)*t+(-1050741318610102802602577460:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (20676672171880817235003564:ℝ) (34142908213715584282449120:ℝ) (-1050741318610102802602577460:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-79249640564525070136668468:ℝ)+(774964401149894916106092672:ℝ)*t+(-948319684734166048321781412:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-79249640564525070136668468:ℝ) (774964401149894916106092672:ℝ) (-948319684734166048321781412:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-415906015241687908962015984:ℝ)+(2233467159402627422192470752:ℝ)*t+(-1575160566769251498842393424:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-415906015241687908962015984:ℝ) (2233467159402627422192470752:ℝ) (-1575160566769251498842393424:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-415906015241687908962015984:ℝ)+(2233467159402627422192470752:ℝ)*t+(-1575160566769251498842393424:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-415906015241687908962015984:ℝ) (2233467159402627422192470752:ℝ) (-1575160566769251498842393424:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (96835773881084756646042684:ℝ)+(96338125103502728488965648:ℝ)*t+(-1126900420319306742013616580:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (96835773881084756646042684:ℝ) (96338125103502728488965648:ℝ) (-1126900420319306742013616580:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-27740362118432408608796028:ℝ)+(641359779012543311395181232:ℝ)*t+(-999828963180258709849653852:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-27740362118432408608796028:ℝ) (641359779012543311395181232:ℝ) (-999828963180258709849653852:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_29 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-836740486808183273094434376:ℝ)+(2259539368814834618770338576:ℝ)*t+(-1154326095202756134709975032:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-836740486808183273094434376:ℝ) (2259539368814834618770338576:ℝ) (-1154326095202756134709975032:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_30 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1143834222404828944085805000:ℝ)+(2445883782206357880957549072:ℝ)*t+(-847232359606110463718604408:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1143834222404828944085805000:ℝ) (2445883782206357880957549072:ℝ) (-847232359606110463718604408:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_31 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (98834938207221885766799724:ℝ)+(379129391388394636739981616:ℝ)*t+(-1128899584645443871134373620:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (98834938207221885766799724:ℝ) (379129391388394636739981616:ℝ) (-1128899584645443871134373620:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_32 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-193743565694364624449228124:ℝ) (955658200578888114631699200:ℝ) (-836321080743857360918345772:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_33 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-193743565694364624449228124:ℝ) (955658200578888114631699200:ℝ) (-836321080743857360918345772:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_34 (t : ℝ) (hl : (224:ℝ) ≤ (256:ℝ)*t) (hu : (256:ℝ)*t ≤ (225:ℝ)) : 0 < (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-193743565694364624449228124:ℝ) (955658200578888114631699200:ℝ) (-836321080743857360918345772:ℝ) (224:ℝ) (256:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_35 (t : ℝ) (hl : (225:ℝ) ≤ (256:ℝ)*t) (hu : (256:ℝ)*t ≤ (226:ℝ)) : 0 < (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-708114148936318266718193772:ℝ) (1089917821307971795411590912:ℝ) (-321950497501903718649380124:ℝ) (225:ℝ) (256:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_36 (t : ℝ) (hl : (113:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (114:ℝ)) : 0 < (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-708114148936318266718193772:ℝ) (1089917821307971795411590912:ℝ) (-321950497501903718649380124:ℝ) (113:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_37 (t : ℝ) (hl : (57:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (58:ℝ)) : 0 < (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-708114148936318266718193772:ℝ) (1089917821307971795411590912:ℝ) (-321950497501903718649380124:ℝ) (57:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_38 (t : ℝ) (hl : (29:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (30:ℝ)) : 0 < (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-708114148936318266718193772:ℝ) (1089917821307971795411590912:ℝ) (-321950497501903718649380124:ℝ) (29:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_39 (t : ℝ) (hl : (15:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (16:ℝ)) : 0 < (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-708114148936318266718193772:ℝ) (1089917821307971795411590912:ℝ) (-321950497501903718649380124:ℝ) (15:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_40 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (29926587434874905022008508:ℝ)+(386163651434414548068813648:ℝ)*t+(-1059991233873096890389582404:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (29926587434874905022008508:ℝ) (386163651434414548068813648:ℝ) (-1059991233873096890389582404:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_41 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-182230666830666706959422280:ℝ)+(1958594662439271175668295248:ℝ)*t+(-1808835915180272700844987128:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-182230666830666706959422280:ℝ) (1958594662439271175668295248:ℝ) (-1808835915180272700844987128:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_42 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-183075821527609160986751388:ℝ)+(1097580118836020243674143696:ℝ)*t+(-846988824910612824380822508:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-183075821527609160986751388:ℝ) (1097580118836020243674143696:ℝ) (-846988824910612824380822508:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A305004AngularRows
end

section
namespace Late768A305004Charts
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
 | 19 => 0
 | 20 => 0
 | 21 => 0
 | 22 => 0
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
 | 34 => 1
 | 35 => 1
 | 36 => 1
 | 37 => 1
 | 38 => 1
 | 39 => 1
 | 40 => 1
 | 41 => 1
 | 42 => 1
 | _ => 99
def quarter_0 : Nat → Nat
 | 0 => 0
 | 1 => 0
 | 2 => 0
 | 3 => 0
 | 4 => 0
 | 5 => 0
 | 6 => 1
 | 7 => 1
 | 8 => 1
 | 9 => 1
 | 10 => 2
 | 11 => 2
 | 12 => 3
 | 13 => 3
 | 14 => 3
 | 15 => 3
 | 16 => 3
 | 17 => 3
 | 18 => 3
 | 19 => 3
 | 20 => 3
 | 21 => 3
 | 22 => 3
 | 23 => 0
 | 24 => 0
 | 25 => 0
 | 26 => 0
 | 27 => 1
 | 28 => 1
 | 29 => 1
 | 30 => 1
 | 31 => 2
 | 32 => 2
 | 33 => 2
 | 34 => 2
 | 35 => 2
 | 36 => 2
 | 37 => 2
 | 38 => 2
 | 39 => 2
 | 40 => 3
 | 41 => 3
 | 42 => 3
 | _ => 99
def poly_0 (j : Nat) (t : ℝ) : ℝ :=
 match j with
 | 0 => (71444088461964696044814852:ℝ)+(-429817927083281481145942992:ℝ)*t+(-1101508734900186681412388748:ℝ)*t^2
 | 1 => (14228459874088563682411668:ℝ)+(176013704933167474858946736:ℝ)*t+(-1044293106312310549049985564:ℝ)*t^2
 | 2 => (-17600423362757943679660260:ℝ)+(334963623024690403676615232:ℝ)*t+(-1012464223075464041687913636:ℝ)*t^2
 | 3 => (-137228419608345561038865300:ℝ)+(888324376428310245854606880:ℝ)*t+(-890340905690345557419584580:ℝ)*t^2
 | 4 => (-137228419608345561038865300:ℝ)+(888324376428310245854606880:ℝ)*t+(-890340905690345557419584580:ℝ)*t^2
 | 5 => (-576630998636366564242274736:ℝ)+(2373015223966384345897960032:ℝ)*t+(-1414435583374572843562134672:ℝ)*t^2
 | 6 => (84187900230610198344530604:ℝ)+(265335855208170490219118544:ℝ)*t+(-1114252546668832183712104500:ℝ)*t^2
 | 7 => (-77072404052189271295416396:ℝ)+(770053360155332966171491824:ℝ)*t+(-950496921246501847163033484:ℝ)*t^2
 | 8 => (-549126647156312270729701176:ℝ)+(1919060821582075143148639536:ℝ)*t+(-1441939934854627137074708232:ℝ)*t^2
 | 9 => (-1243067060778734246846835768:ℝ)+(2371158151268395384732889904:ℝ)*t+(-747999521232205160957573640:ℝ)*t^2
 | 10 => (66572630946184175878369788:ℝ)+(546137860938968288023046640:ℝ)*t+(-1096637277384406161245943684:ℝ)*t^2
 | 11 => (-263188999320995013713585820:ℝ)+(1035755262252035503051983648:ℝ)*t+(-766875647117226971653988076:ℝ)*t^2
 | 12 => (2845307906906758842204876:ℝ)+(-503686647796231957940402256:ℝ)*t+(-1032909954345128744209778772:ℝ)*t^2
 | 13 => (2845307906906758842204876:ℝ)+(-503686647796231957940402256:ℝ)*t+(-1032909954345128744209778772:ℝ)*t^2
 | 14 => (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2
 | 15 => (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2
 | 16 => (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2
 | 17 => (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2
 | 18 => (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2
 | 19 => (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2
 | 20 => (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2
 | 21 => (-326241689050516451652186840:ℝ)+(2165445559277872278627858480:ℝ)*t+(-1664824892960422956152222568:ℝ)*t^2
 | 22 => (-583572793483351416226176084:ℝ)+(3344565484530865067530973472:ℝ)*t+(-2427027697530006757562423508:ℝ)*t^2
 | 23 => (20676672171880817235003564:ℝ)+(34142908213715584282449120:ℝ)*t+(-1050741318610102802602577460:ℝ)*t^2
 | 24 => (-79249640564525070136668468:ℝ)+(774964401149894916106092672:ℝ)*t+(-948319684734166048321781412:ℝ)*t^2
 | 25 => (-415906015241687908962015984:ℝ)+(2233467159402627422192470752:ℝ)*t+(-1575160566769251498842393424:ℝ)*t^2
 | 26 => (-415906015241687908962015984:ℝ)+(2233467159402627422192470752:ℝ)*t+(-1575160566769251498842393424:ℝ)*t^2
 | 27 => (96835773881084756646042684:ℝ)+(96338125103502728488965648:ℝ)*t+(-1126900420319306742013616580:ℝ)*t^2
 | 28 => (-27740362118432408608796028:ℝ)+(641359779012543311395181232:ℝ)*t+(-999828963180258709849653852:ℝ)*t^2
 | 29 => (-836740486808183273094434376:ℝ)+(2259539368814834618770338576:ℝ)*t+(-1154326095202756134709975032:ℝ)*t^2
 | 30 => (-1143834222404828944085805000:ℝ)+(2445883782206357880957549072:ℝ)*t+(-847232359606110463718604408:ℝ)*t^2
 | 31 => (98834938207221885766799724:ℝ)+(379129391388394636739981616:ℝ)*t+(-1128899584645443871134373620:ℝ)*t^2
 | 32 => (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2
 | 33 => (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2
 | 34 => (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2
 | 35 => (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2
 | 36 => (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2
 | 37 => (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2
 | 38 => (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2
 | 39 => (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2
 | 40 => (29926587434874905022008508:ℝ)+(386163651434414548068813648:ℝ)*t+(-1059991233873096890389582404:ℝ)*t^2
 | 41 => (-182230666830666706959422280:ℝ)+(1958594662439271175668295248:ℝ)*t+(-1808835915180272700844987128:ℝ)*t^2
 | 42 => (-183075821527609160986751388:ℝ)+(1097580118836020243674143696:ℝ)*t+(-846988824910612824380822508:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (71444088461964696044814852:ℝ)+(-429817927083281481145942992:ℝ)*t+(-1101508734900186681412388748:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (14228459874088563682411668:ℝ)+(176013704933167474858946736:ℝ)*t+(-1044293106312310549049985564:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305004AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/32
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-17600423362757943679660260:ℝ)+(334963623024690403676615232:ℝ)*t+(-1012464223075464041687913636:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/4
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-137228419608345561038865300:ℝ)+(888324376428310245854606880:ℝ)*t+(-890340905690345557419584580:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A305004AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/2
          ·
            have bad := hs 4 (by decide) (by decide)
            change (-137228419608345561038865300:ℝ)+(888324376428310245854606880:ℝ)*t+(-890340905690345557419584580:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A305004AngularRows.row_0_4 t (by linarith) (by linarith)
            linarith
          ·
            have bad := hs 5 (by decide) (by decide)
            change (-576630998636366564242274736:ℝ)+(2373015223966384345897960032:ℝ)*t+(-1414435583374572843562134672:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A305004AngularRows.row_0_5 t (by linarith) (by linarith)
            linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 6 (by decide) (by decide)
    change (84187900230610198344530604:ℝ)+(265335855208170490219118544:ℝ)*t+(-1114252546668832183712104500:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_6 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 7 (by decide) (by decide)
      change (-77072404052189271295416396:ℝ)+(770053360155332966171491824:ℝ)*t+(-950496921246501847163033484:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305004AngularRows.row_0_7 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-549126647156312270729701176:ℝ)+(1919060821582075143148639536:ℝ)*t+(-1441939934854627137074708232:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 9 (by decide) (by decide)
        change (-1243067060778734246846835768:ℝ)+(2371158151268395384732889904:ℝ)*t+(-747999521232205160957573640:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_9 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 10 (by decide) (by decide)
    change (66572630946184175878369788:ℝ)+(546137860938968288023046640:ℝ)*t+(-1096637277384406161245943684:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 11 (by decide) (by decide)
    change (-263188999320995013713585820:ℝ)+(1035755262252035503051983648:ℝ)*t+(-766875647117226971653988076:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/256
  ·
    have bad := hs 12 (by decide) (by decide)
    change (2845307906906758842204876:ℝ)+(-503686647796231957940402256:ℝ)*t+(-1032909954345128744209778772:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_12 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (5:ℝ)/1024
    ·
      have bad := hs 13 (by decide) (by decide)
      change (2845307906906758842204876:ℝ)+(-503686647796231957940402256:ℝ)*t+(-1032909954345128744209778772:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305004AngularRows.row_0_13 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/512
      ·
        have bad := hs 14 (by decide) (by decide)
        change (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_14 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/128
        ·
          have bad := hs 15 (by decide) (by decide)
          change (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A305004AngularRows.row_0_15 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/64
          ·
            have bad := hs 16 (by decide) (by decide)
            change (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A305004AngularRows.row_0_16 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (1:ℝ)/32
            ·
              have bad := hs 17 (by decide) (by decide)
              change (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A305004AngularRows.row_0_17 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (1:ℝ)/16
              ·
                have bad := hs 18 (by decide) (by decide)
                change (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A305004AngularRows.row_0_18 t (by linarith) (by linarith)
                linarith
              ·
                by_cases cut7 : t ≤ (1:ℝ)/8
                ·
                  have bad := hs 19 (by decide) (by decide)
                  change (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 ≤ 0 at bad
                  have good := FifthLate768A305004AngularRows.row_0_19 t (by linarith) (by linarith)
                  linarith
                ·
                  by_cases cut8 : t ≤ (1:ℝ)/4
                  ·
                    have bad := hs 20 (by decide) (by decide)
                    change (-2228762562918139087331316:ℝ)+(533728914364109188272656592:ℝ)*t+(-1027835883875303846280242580:ℝ)*t^2 ≤ 0 at bad
                    have good := FifthLate768A305004AngularRows.row_0_20 t (by linarith) (by linarith)
                    linarith
                  ·
                    by_cases cut9 : t ≤ (1:ℝ)/2
                    ·
                      have bad := hs 21 (by decide) (by decide)
                      change (-326241689050516451652186840:ℝ)+(2165445559277872278627858480:ℝ)*t+(-1664824892960422956152222568:ℝ)*t^2 ≤ 0 at bad
                      have good := FifthLate768A305004AngularRows.row_0_21 t (by linarith) (by linarith)
                      linarith
                    ·
                      have bad := hs 22 (by decide) (by decide)
                      change (-583572793483351416226176084:ℝ)+(3344565484530865067530973472:ℝ)*t+(-2427027697530006757562423508:ℝ)*t^2 ≤ 0 at bad
                      have good := FifthLate768A305004AngularRows.row_0_22 t (by linarith) (by linarith)
                      linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 23 (by decide) (by decide)
    change (20676672171880817235003564:ℝ)+(34142908213715584282449120:ℝ)*t+(-1050741318610102802602577460:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_23 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 24 (by decide) (by decide)
      change (-79249640564525070136668468:ℝ)+(774964401149894916106092672:ℝ)*t+(-948319684734166048321781412:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305004AngularRows.row_0_24 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-415906015241687908962015984:ℝ)+(2233467159402627422192470752:ℝ)*t+(-1575160566769251498842393424:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 26 (by decide) (by decide)
        change (-415906015241687908962015984:ℝ)+(2233467159402627422192470752:ℝ)*t+(-1575160566769251498842393424:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_26 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 27 (by decide) (by decide)
    change (96835773881084756646042684:ℝ)+(96338125103502728488965648:ℝ)*t+(-1126900420319306742013616580:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_27 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-27740362118432408608796028:ℝ)+(641359779012543311395181232:ℝ)*t+(-999828963180258709849653852:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305004AngularRows.row_0_28 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 29 (by decide) (by decide)
        change (-836740486808183273094434376:ℝ)+(2259539368814834618770338576:ℝ)*t+(-1154326095202756134709975032:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_29 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 30 (by decide) (by decide)
        change (-1143834222404828944085805000:ℝ)+(2445883782206357880957549072:ℝ)*t+(-847232359606110463718604408:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_30 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 31 (by decide) (by decide)
    change (98834938207221885766799724:ℝ)+(379129391388394636739981616:ℝ)*t+(-1128899584645443871134373620:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_31 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 32 (by decide) (by decide)
      change (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305004AngularRows.row_0_32 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 33 (by decide) (by decide)
        change (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305004AngularRows.row_0_33 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (225:ℝ)/256
        ·
          have bad := hs 34 (by decide) (by decide)
          change (-193743565694364624449228124:ℝ)+(955658200578888114631699200:ℝ)*t+(-836321080743857360918345772:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A305004AngularRows.row_0_34 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (113:ℝ)/128
          ·
            have bad := hs 35 (by decide) (by decide)
            change (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A305004AngularRows.row_0_35 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (57:ℝ)/64
            ·
              have bad := hs 36 (by decide) (by decide)
              change (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A305004AngularRows.row_0_36 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (29:ℝ)/32
              ·
                have bad := hs 37 (by decide) (by decide)
                change (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A305004AngularRows.row_0_37 t (by linarith) (by linarith)
                linarith
              ·
                by_cases cut7 : t ≤ (15:ℝ)/16
                ·
                  have bad := hs 38 (by decide) (by decide)
                  change (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 ≤ 0 at bad
                  have good := FifthLate768A305004AngularRows.row_0_38 t (by linarith) (by linarith)
                  linarith
                ·
                  have bad := hs 39 (by decide) (by decide)
                  change (-708114148936318266718193772:ℝ)+(1089917821307971795411590912:ℝ)*t+(-321950497501903718649380124:ℝ)*t^2 ≤ 0 at bad
                  have good := FifthLate768A305004AngularRows.row_0_39 t (by linarith) (by linarith)
                  linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 40 (by decide) (by decide)
    change (29926587434874905022008508:ℝ)+(386163651434414548068813648:ℝ)*t+(-1059991233873096890389582404:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305004AngularRows.row_0_40 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 41 (by decide) (by decide)
      change (-182230666830666706959422280:ℝ)+(1958594662439271175668295248:ℝ)*t+(-1808835915180272700844987128:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305004AngularRows.row_0_41 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 42 (by decide) (by decide)
      change (-183075821527609160986751388:ℝ)+(1097580118836020243674143696:ℝ)*t+(-846988824910612824380822508:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305004AngularRows.row_0_42 t (by linarith) (by linarith)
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
end Late768A305004Charts
end

section
namespace Late768A305004Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1506509:ℝ)+(-1625730:ℝ)*(-2531385:ℝ))+2*t*(-(-1120869:ℝ)*(-2531385:ℝ)+(-1625730:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(-880095:ℝ)+(8200868:ℝ)*(1836895:ℝ))+2*t*(-(492616:ℝ)*(1836895:ℝ)+(8200868:ℝ)*(-880095:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 1 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1506509:ℝ)+(-1625730:ℝ)*(-2531385:ℝ))+2*t*(-(-1120869:ℝ)*(-2531385:ℝ)+(-1625730:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(89255:ℝ)+(-7085818:ℝ)*(-2374877:ℝ))+2*t*(-(3892522:ℝ)*(-2374877:ℝ)+(-7085818:ℝ)*(89255:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(342930:ℝ)+(8200868:ℝ)*(1514090:ℝ))+2*t*(-(492616:ℝ)*(1514090:ℝ)+(8200868:ℝ)*(342930:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 2 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1506509:ℝ)+(-1625730:ℝ)*(-2531385:ℝ))+2*t*(-(-1120869:ℝ)*(-2531385:ℝ)+(-1625730:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-1163425:ℝ)+(-7085818:ℝ)*(-2527714:ℝ))+2*t*(-(3892522:ℝ)*(-2527714:ℝ)+(-7085818:ℝ)*(-1163425:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(342930:ℝ)+(8200868:ℝ)*(1514090:ℝ))+2*t*(-(492616:ℝ)*(1514090:ℝ)+(8200868:ℝ)*(342930:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 3 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1506509:ℝ)+(-1625730:ℝ)*(-2531385:ℝ))+2*t*(-(-1120869:ℝ)*(-2531385:ℝ)+(-1625730:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1506509:ℝ)+(-8711548:ℝ)*(-2531385:ℝ))+2*t*(-(2771653:ℝ)*(-2531385:ℝ)+(-8711548:ℝ)*(-1506509:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28277411867383:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2467707:ℝ)+(8200868:ℝ)*(447488:ℝ))+2*t*(-(492616:ℝ)*(447488:ℝ)+(8200868:ℝ)*(2467707:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 4 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1506509:ℝ)+(-1625730:ℝ)*(-2531385:ℝ))+2*t*(-(-1120869:ℝ)*(-2531385:ℝ)+(-1625730:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1506509:ℝ)+(-8711548:ℝ)*(-2531385:ℝ))+2*t*(-(2771653:ℝ)*(-2531385:ℝ)+(-8711548:ℝ)*(-1506509:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28277411867383:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2467707:ℝ)+(8200868:ℝ)*(447488:ℝ))+2*t*(-(492616:ℝ)*(447488:ℝ)+(8200868:ℝ)*(2467707:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 5 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1198025:ℝ)+(-1288451:ℝ)*(1882341:ℝ))+2*t*(-(-2771653:ℝ)*(1882341:ℝ)+(-1288451:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-1506509:ℝ)+(-7085818:ℝ)*(-2531385:ℝ))+2*t*(-(3892522:ℝ)*(-2531385:ℝ)+(-7085818:ℝ)*(-1506509:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2467707:ℝ)+(8200868:ℝ)*(447488:ℝ))+2*t*(-(492616:ℝ)*(447488:ℝ)+(8200868:ℝ)*(2467707:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 6 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1882341:ℝ)+(-1625730:ℝ)*(-1198025:ℝ))+2*t*(-(-1120869:ℝ)*(-1198025:ℝ)+(-1625730:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(2531385:ℝ)+(-7085818:ℝ)*(-1506509:ℝ))+2*t*(-(3892522:ℝ)*(-1506509:ℝ)+(-7085818:ℝ)*(2531385:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1619156:ℝ)+(8200868:ℝ)*(2323265:ℝ))+2*t*(-(492616:ℝ)*(2323265:ℝ)+(8200868:ℝ)*(1619156:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 7 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1882341:ℝ)+(-1625730:ℝ)*(-1198025:ℝ))+2*t*(-(-1120869:ℝ)*(-1198025:ℝ)+(-1625730:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1882341:ℝ)+(-8711548:ℝ)*(-1198025:ℝ))+2*t*(-(2771653:ℝ)*(-1198025:ℝ)+(-8711548:ℝ)*(-1882341:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28277411867383:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1619156:ℝ)+(8200868:ℝ)*(2323265:ℝ))+2*t*(-(492616:ℝ)*(2323265:ℝ)+(8200868:ℝ)*(1619156:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 8 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-447488:ℝ)+(-1288451:ℝ)*(2467707:ℝ))+2*t*(-(-2771653:ℝ)*(2467707:ℝ)+(-1288451:ℝ)*(-447488:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-1882341:ℝ)+(-7085818:ℝ)*(-1198025:ℝ))+2*t*(-(3892522:ℝ)*(-1198025:ℝ)+(-7085818:ℝ)*(-1882341:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1619156:ℝ)+(8200868:ℝ)*(2323265:ℝ))+2*t*(-(492616:ℝ)*(2323265:ℝ)+(8200868:ℝ)*(1619156:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 9 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-447488:ℝ)+(-1288451:ℝ)*(2467707:ℝ))+2*t*(-(-2771653:ℝ)*(2467707:ℝ)+(-1288451:ℝ)*(-447488:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-1882341:ℝ)+(-7085818:ℝ)*(-1198025:ℝ))+2*t*(-(3892522:ℝ)*(-1198025:ℝ)+(-7085818:ℝ)*(-1882341:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2527714:ℝ)+(8200868:ℝ)*(-1163425:ℝ))+2*t*(-(492616:ℝ)*(-1163425:ℝ)+(8200868:ℝ)*(2527714:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 10 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(-447488:ℝ))+2*t*(-(-1120869:ℝ)*(-447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(1198025:ℝ)+(-7085818:ℝ)*(-1882341:ℝ))+2*t*(-(3892522:ℝ)*(-1882341:ℝ)+(-7085818:ℝ)*(1198025:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(2531385:ℝ))+2*t*(-(492616:ℝ)*(2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 11 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(1619156:ℝ))+2*t*(-(-1120869:ℝ)*(1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(-447488:ℝ))+2*t*(-(3892522:ℝ)*(-447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(2531385:ℝ))+2*t*(-(492616:ℝ)*(2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 12 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(-2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+2*t*(-(492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(-2531385:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 13 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(-2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+2*t*(-(492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(-2531385:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 14 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 15 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 16 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 17 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 18 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 19 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 20 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+2*t*(-(-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 21 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-2531385:ℝ)+(-1288451:ℝ)*(1506509:ℝ))+2*t*(-(-2771653:ℝ)*(1506509:ℝ)+(-1288451:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+2*t*(-(3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 22 => ((1:ℝ)*((1-t^2)*((-3892522:ℝ)*(-2531385:ℝ)+(-2914181:ℝ)*(1506509:ℝ))+2*t*(-(-3892522:ℝ)*(1506509:ℝ)+(-2914181:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3892522:ℝ)*tx+(-2914181:ℝ)*ty)) ≤ (22673070759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+2*t*(-(3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+2*t*(-(492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 23 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1198025:ℝ)+(-1625730:ℝ)*(-1882341:ℝ))+2*t*(-(-1120869:ℝ)*(-1882341:ℝ)+(-1625730:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(342930:ℝ)+(-7085818:ℝ)*(-1514090:ℝ))+2*t*(-(3892522:ℝ)*(-1514090:ℝ)+(-7085818:ℝ)*(342930:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(89255:ℝ)+(8200868:ℝ)*(2374877:ℝ))+2*t*(-(492616:ℝ)*(2374877:ℝ)+(8200868:ℝ)*(89255:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 24 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1198025:ℝ)+(-1625730:ℝ)*(-1882341:ℝ))+2*t*(-(-1120869:ℝ)*(-1882341:ℝ)+(-1625730:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1198025:ℝ)+(-8711548:ℝ)*(-1882341:ℝ))+2*t*(-(2771653:ℝ)*(-1882341:ℝ)+(-8711548:ℝ)*(-1198025:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28277411867383:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2323265:ℝ)+(8200868:ℝ)*(1619156:ℝ))+2*t*(-(492616:ℝ)*(1619156:ℝ)+(8200868:ℝ)*(2323265:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 25 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1506509:ℝ)+(-1288451:ℝ)*(2531385:ℝ))+2*t*(-(-2771653:ℝ)*(2531385:ℝ)+(-1288451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-1198025:ℝ)+(-7085818:ℝ)*(-1882341:ℝ))+2*t*(-(3892522:ℝ)*(-1882341:ℝ)+(-7085818:ℝ)*(-1198025:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2323265:ℝ)+(8200868:ℝ)*(1619156:ℝ))+2*t*(-(492616:ℝ)*(1619156:ℝ)+(8200868:ℝ)*(2323265:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 26 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1506509:ℝ)+(-1288451:ℝ)*(2531385:ℝ))+2*t*(-(-2771653:ℝ)*(2531385:ℝ)+(-1288451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-1198025:ℝ)+(-7085818:ℝ)*(-1882341:ℝ))+2*t*(-(3892522:ℝ)*(-1882341:ℝ)+(-7085818:ℝ)*(-1198025:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2323265:ℝ)+(8200868:ℝ)*(1619156:ℝ))+2*t*(-(492616:ℝ)*(1619156:ℝ)+(8200868:ℝ)*(2323265:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 27 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2531385:ℝ)+(-1625730:ℝ)*(-1506509:ℝ))+2*t*(-(-1120869:ℝ)*(-1506509:ℝ)+(-1625730:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(1882341:ℝ)+(-7085818:ℝ)*(-1198025:ℝ))+2*t*(-(3892522:ℝ)*(-1198025:ℝ)+(-7085818:ℝ)*(1882341:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(447488:ℝ)+(8200868:ℝ)*(2467707:ℝ))+2*t*(-(492616:ℝ)*(2467707:ℝ)+(8200868:ℝ)*(447488:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 28 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2531385:ℝ)+(-1625730:ℝ)*(-1506509:ℝ))+2*t*(-(-1120869:ℝ)*(-1506509:ℝ)+(-1625730:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-2531385:ℝ)+(-8711548:ℝ)*(-1506509:ℝ))+2*t*(-(2771653:ℝ)*(-1506509:ℝ)+(-8711548:ℝ)*(-2531385:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28277411867383:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(447488:ℝ)+(8200868:ℝ)*(2467707:ℝ))+2*t*(-(492616:ℝ)*(2467707:ℝ)+(8200868:ℝ)*(447488:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 29 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1619156:ℝ)+(-1288451:ℝ)*(2323265:ℝ))+2*t*(-(-2771653:ℝ)*(2323265:ℝ)+(-1288451:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2531385:ℝ)+(-7085818:ℝ)*(-1506509:ℝ))+2*t*(-(3892522:ℝ)*(-1506509:ℝ)+(-7085818:ℝ)*(-2531385:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1514090:ℝ)+(8200868:ℝ)*(342930:ℝ))+2*t*(-(492616:ℝ)*(342930:ℝ)+(8200868:ℝ)*(1514090:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 30 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1619156:ℝ)+(-1288451:ℝ)*(2323265:ℝ))+2*t*(-(-2771653:ℝ)*(2323265:ℝ)+(-1288451:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2531385:ℝ)+(-7085818:ℝ)*(-1506509:ℝ))+2*t*(-(3892522:ℝ)*(-1506509:ℝ)+(-7085818:ℝ)*(-2531385:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(-1198025:ℝ))+2*t*(-(492616:ℝ)*(-1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 31 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2323265:ℝ)+(-1625730:ℝ)*(-1619156:ℝ))+2*t*(-(-1120869:ℝ)*(-1619156:ℝ)+(-1625730:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(1506509:ℝ)+(-7085818:ℝ)*(-2531385:ℝ))+2*t*(-(3892522:ℝ)*(-2531385:ℝ)+(-7085818:ℝ)*(1506509:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+2*t*(-(492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 32 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(447488:ℝ))+2*t*(-(-1120869:ℝ)*(447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+2*t*(-(492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 33 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(447488:ℝ))+2*t*(-(-1120869:ℝ)*(447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+2*t*(-(492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 34 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(447488:ℝ))+2*t*(-(-1120869:ℝ)*(447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1198025:ℝ)+(8200868:ℝ)*(1882341:ℝ))+2*t*(-(492616:ℝ)*(1882341:ℝ)+(8200868:ℝ)*(1198025:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 35 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(447488:ℝ))+2*t*(-(-1120869:ℝ)*(447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(-2531385:ℝ))+2*t*(-(492616:ℝ)*(-2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 36 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(447488:ℝ))+2*t*(-(-1120869:ℝ)*(447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(-2531385:ℝ))+2*t*(-(492616:ℝ)*(-2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 37 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(447488:ℝ))+2*t*(-(-1120869:ℝ)*(447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(-2531385:ℝ))+2*t*(-(492616:ℝ)*(-2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 38 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(447488:ℝ))+2*t*(-(-1120869:ℝ)*(447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(-2531385:ℝ))+2*t*(-(492616:ℝ)*(-2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 39 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(447488:ℝ))+2*t*(-(-1120869:ℝ)*(447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(-1619156:ℝ))+2*t*(-(3892522:ℝ)*(-1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(-2531385:ℝ))+2*t*(-(492616:ℝ)*(-2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 40 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-447488:ℝ)+(-1625730:ℝ)*(-2467707:ℝ))+2*t*(-(-1120869:ℝ)*(-2467707:ℝ)+(-1625730:ℝ)*(-447488:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(1619156:ℝ)+(-7085818:ℝ)*(-2323265:ℝ))+2*t*(-(3892522:ℝ)*(-2323265:ℝ)+(-7085818:ℝ)*(1619156:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+2*t*(-(492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(2531385:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 41 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1882341:ℝ)+(-1288451:ℝ)*(1198025:ℝ))+2*t*(-(-2771653:ℝ)*(1198025:ℝ)+(-1288451:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (14006951112134:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(-447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+2*t*(-(492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(2531385:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | 42 => ((1:ℝ)*((1-t^2)*((-1120869:ℝ)*(-1882341:ℝ)+(-1625730:ℝ)*(1198025:ℝ))+2*t*(-(-1120869:ℝ)*(1198025:ℝ)+(-1625730:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1120869:ℝ)*tx+(-1625730:ℝ)*ty)) ≤ (8814805759905:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892522:ℝ)*(-447488:ℝ)+(-7085818:ℝ)*(-2467707:ℝ))+2*t*(-(3892522:ℝ)*(-2467707:ℝ)+(-7085818:ℝ)*(-447488:ℝ))+(1+t^2)*((3892522:ℝ)*tx+(-7085818:ℝ)*ty)) ≤ (19611292219612:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((492616:ℝ)*(2531385:ℝ)+(8200868:ℝ)*(1506509:ℝ))+2*t*(-(492616:ℝ)*(1506509:ℝ)+(8200868:ℝ)*(2531385:ℝ))+(1+t^2)*((492616:ℝ)*tx+(8200868:ℝ)*ty)) ≤ (2684825260042:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A305004Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A305004Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A305004Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1163425:ℝ) (-2527714:ℝ) (342930:ℝ) (1514090:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A305004Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27021408324372:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (2771653:ℝ) (-8711548:ℝ) (492616:ℝ) (8200868:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8814805759905:ℝ) (28277411867383:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A305004Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27021408324372:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (2771653:ℝ) (-8711548:ℝ) (492616:ℝ) (8200868:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8814805759905:ℝ) (28277411867383:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A305004Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A305004Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A305004Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27021408324372:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (2771653:ℝ) (-8711548:ℝ) (492616:ℝ) (8200868:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (8814805759905:ℝ) (28277411867383:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A305004Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A305004Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A305004Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A305004Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A305004Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (-2531385:ℝ) (1506509:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A305004Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (-2531385:ℝ) (1506509:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A305004Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A305004Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A305004Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A305004Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A305004Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A305004Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A305004Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A305004Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A305004Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (30486486921600:ℝ) (38925216107478:ℝ) (-3892522:ℝ) (-2914181:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (22673070759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A305004Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A305004Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27021408324372:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (2771653:ℝ) (-8711548:ℝ) (492616:ℝ) (8200868:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (8814805759905:ℝ) (28277411867383:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A305004Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A305004Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A305004Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A305004Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27021408324372:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (2771653:ℝ) (-8711548:ℝ) (492616:ℝ) (8200868:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (8814805759905:ℝ) (28277411867383:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_29 (t tx ty : ℝ) (h : support_0 29 t tx ty) : Late768A305004Charts.poly_0 29 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_30 (t tx ty : ℝ) (h : support_0 30 t tx ty) : Late768A305004Charts.poly_0 30 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_31 (t tx ty : ℝ) (h : support_0 31 t tx ty) : Late768A305004Charts.poly_0 31 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_32 (t tx ty : ℝ) (h : support_0 32 t tx ty) : Late768A305004Charts.poly_0 32 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_33 (t tx ty : ℝ) (h : support_0 33 t tx ty) : Late768A305004Charts.poly_0 33 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_34 (t tx ty : ℝ) (h : support_0 34 t tx ty) : Late768A305004Charts.poly_0 34 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_35 (t tx ty : ℝ) (h : support_0 35 t tx ty) : Late768A305004Charts.poly_0 35 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_36 (t tx ty : ℝ) (h : support_0 36 t tx ty) : Late768A305004Charts.poly_0 36 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_37 (t tx ty : ℝ) (h : support_0 37 t tx ty) : Late768A305004Charts.poly_0 37 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_38 (t tx ty : ℝ) (h : support_0 38 t tx ty) : Late768A305004Charts.poly_0 38 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_39 (t tx ty : ℝ) (h : support_0 39 t tx ty) : Late768A305004Charts.poly_0 39 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_40 (t tx ty : ℝ) (h : support_0 40 t tx ty) : Late768A305004Charts.poly_0 40 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_41 (t tx ty : ℝ) (h : support_0 41 t tx ty) : Late768A305004Charts.poly_0 41 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (22095248816988:ℝ) (24654752580576:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (14006951112134:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_42 (t tx ty : ℝ) (h : support_0 42 t tx ty) : Late768A305004Charts.poly_0 42 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35412646428984:ℝ) (8391238104612:ℝ) (14270463526902:ℝ) (-1120869:ℝ) (-1625730:ℝ) (3892522:ℝ) (-7085818:ℝ) (492616:ℝ) (8200868:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (8814805759905:ℝ) (19611292219612:ℝ) (2684825260042:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305004Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
#print axioms row_0_0
end Late768A305004Raw
end

section
namespace Late768A305004CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2771653:ℝ)*x+(-1288451:ℝ)*y ≤ (14006951112134:ℝ)/1
def cap_1 (x y : ℝ) : Prop := (-3892522:ℝ)*x+(-2914181:ℝ)*y ≤ (22673070759905:ℝ)/1
def cap_2 (x y : ℝ) : Prop := (-1120869:ℝ)*x+(-1625730:ℝ)*y ≤ (8814805759905:ℝ)/1
def cap_3 (x y : ℝ) : Prop := (2771653:ℝ)*x+(-8711548:ℝ)*y ≤ (28277411867383:ℝ)/1
def cap_4 (x y : ℝ) : Prop := (3892522:ℝ)*x+(-7085818:ℝ)*y ≤ (19611292219612:ℝ)/1
def cap_5 (x y : ℝ) : Prop := (492616:ℝ)*x+(8200868:ℝ)*y ≤ (2684825260042:ℝ)/1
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
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305004Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305004Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305004Raw.support_0 2 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305004Raw.support_0 3 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305004Raw.support_0 4 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305004Raw.support_0 5 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A305004Raw.support_0 6 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A305004Raw.support_0 7 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A305004Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A305004Raw.support_0 9 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A305004Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A305004Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 12 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 13 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 16 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 17 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 18 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 19 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 20 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305004Raw.support_0 22 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A305004Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A305004Raw.support_0 24 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A305004Raw.support_0 25 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A305004Raw.support_0 26 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A305004Raw.support_0 27 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A305004Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_29 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A305004Raw.support_0 29 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_30 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A305004Raw.support_0 30 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_31 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 31 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_32 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 32 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_33 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 33 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_34 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 34 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_35 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 35 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_36 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 36 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_37 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 37 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_38 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 38 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_39 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305004Raw.support_0 39 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_40 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A305004Raw.support_0 40 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_41 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A305004Raw.support_0 41 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
theorem row_0_42 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A305004Raw.support_0 42 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305004Raw.support_0]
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
end Late768A305004CapRows
end

section
namespace Late768A305004Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A305004CapRows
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
end Late768A305004Position
end

section
namespace Late768A305004Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A305004CapRows Late768A305004Position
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
end Late768A305004Container

end

section
namespace Late768A305004Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A305004Charts.hand_0 j = hand → Late768A305004Charts.quarter_0 j = quarter → Late768A305004Raw.support_0 j t tx ty) : False := by
  apply Late768A305004Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 43 := by
    by_contra hn
    have hout : Late768A305004Charts.hand_0 j = 99 := by
      unfold Late768A305004Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A305004Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A305004Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A305004Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A305004Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A305004Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A305004Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A305004Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A305004Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A305004Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A305004Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A305004Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A305004Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A305004Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A305004Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A305004Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A305004Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A305004Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A305004Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A305004Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A305004Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A305004Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A305004Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A305004Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A305004Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A305004Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A305004Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A305004Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A305004Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A305004Raw.row_0_28 t tx ty (hs 28 hj hk)
  case «29» => exact Late768A305004Raw.row_0_29 t tx ty (hs 29 hj hk)
  case «30» => exact Late768A305004Raw.row_0_30 t tx ty (hs 30 hj hk)
  case «31» => exact Late768A305004Raw.row_0_31 t tx ty (hs 31 hj hk)
  case «32» => exact Late768A305004Raw.row_0_32 t tx ty (hs 32 hj hk)
  case «33» => exact Late768A305004Raw.row_0_33 t tx ty (hs 33 hj hk)
  case «34» => exact Late768A305004Raw.row_0_34 t tx ty (hs 34 hj hk)
  case «35» => exact Late768A305004Raw.row_0_35 t tx ty (hs 35 hj hk)
  case «36» => exact Late768A305004Raw.row_0_36 t tx ty (hs 36 hj hk)
  case «37» => exact Late768A305004Raw.row_0_37 t tx ty (hs 37 hj hk)
  case «38» => exact Late768A305004Raw.row_0_38 t tx ty (hs 38 hj hk)
  case «39» => exact Late768A305004Raw.row_0_39 t tx ty (hs 39 hj hk)
  case «40» => exact Late768A305004Raw.row_0_40 t tx ty (hs 40 hj hk)
  case «41» => exact Late768A305004Raw.row_0_41 t tx ty (hs 41 hj hk)
  case «42» => exact Late768A305004Raw.row_0_42 t tx ty (hs 42 hj hk)
end Late768A305004Terminal
end

section
namespace Late768A305004Exclusion
open FifthStrict FifthStrict.CircleChart Late768A305004CapRows Late768A305004Container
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
  apply Late768A305004Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A305004Charts.hand_0 j) (Late768A305004Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 43 := by
    by_contra hn
    have hout : Late768A305004Charts.hand_0 j = 99 := by
      unfold Late768A305004Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «29» => exact row_0_29 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «30» => exact row_0_30 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «31» => exact row_0_31 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «32» => exact row_0_32 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «33» => exact row_0_33 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «34» => exact row_0_34 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «35» => exact row_0_35 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «36» => exact row_0_36 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «37» => exact row_0_37 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «38» => exact row_0_38 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «39» => exact row_0_39 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «40» => exact row_0_40 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «41» => exact row_0_41 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
  case «42» => exact row_0_42 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305004Charts.hand_0,Late768A305004Charts.quarter_0] using hrow)
end Late768A305004Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A305004CapRows Late768A305004Container
open scoped ENNReal
namespace FifthLate768A305004
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A305004Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans (by norm_num [FifthLate768A305004Caps.budget,U4,U4Q])
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [cap,cap_0,div_one] using FifthLate768A305004Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_1,div_one] using FifthLate768A305004Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_2,div_one] using FifthLate768A305004Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_3,div_one] using FifthLate768A305004Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_4,div_one] using FifthLate768A305004Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_5,div_one] using FifthLate768A305004Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A305004
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A305004
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A305004Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A305004
end
