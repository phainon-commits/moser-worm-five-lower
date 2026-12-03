import ActualHulls
import AngularSound
import CapBounds
import GridRigid
import InnerHull
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import OrdinaryAreaBridge
import WideRectBinding

section
open Set Complex MoserWorm FifthStrict.Inner
namespace FifthLate768A305002
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30631, 2, 0], SHA256 c3fcbd42f84972b75477f0f95895947b221b790a3a04787881516ea783343ff5
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-950145770890691/4503599627370496), (-7521292672019037/36028797018963968), (-881307163589471/2251799813685248), (-28097421321826391/72057594037927936)⟩, ⟨(1161169413963567/18014398509481984), (2381215734757607/36028797018963968), (924768489788465/36028797018963968), (2017688855804887/72057594037927936)⟩, ⟨(-7831270762000001/18014398509481984), (-31199518240190247/72057594037927936), (1990001393983601/36028797018963968), (2071823687444405/36028797018963968)⟩, ⟨(-28799754173386709/72057594037927936), (-28464579360877847/72057594037927936), (942596025246649/18014398509481984), (3988593606140051/72057594037927936)⟩, ⟨(-27073821019868455/72057594037927936), (-26744537692548921/72057594037927936), (-10091875841708237/36028797018963968), (-9985935144494073/36028797018963968)⟩, ⟨(-774796846292433/18014398509481984), (-2764697718211263/72057594037927936), (-21599978913623983/72057594037927936), (-2674157409644255/9007199254740992)⟩, ⟨(1440080514067353/72057594037927936), (1768689240913421/72057594037927936), (989306092423577/36028797018963968), (1100991411986903/36028797018963968)⟩, ⟨(-17450669171469155/36028797018963968), (-34611483383147953/72057594037927936), (-1333640012694763/36028797018963968), (-2634514932264543/72057594037927936)⟩, ⟨(24466769041780513/72057594037927936), (24760156647419137/72057594037927936), (-6198577090464609/72057594037927936), (-3084704351732997/36028797018963968)⟩, ⟨(28065683053078669/72057594037927936), (14177769006434513/36028797018963968), (287008153183455/36028797018963968), (606781399491893/72057594037927936)⟩, ⟨(-31305956977488421/72057594037927936), (-31012569371849797/72057594037927936), (4108910077568361/72057594037927936), (64657476008859/1125899906842624)⟩]
def points : Fin 7 → PQ := ![((-1/2), (0)), ((-3711549/10000000), (-2771653/10000000)), ((-2097361/10000000), (-3892507/10000000)), ((4999999/10000000), (0)), ((1947447/5000000), (3983/500000)), ((-2153547/5000000), (283997/5000000)), ((-4329803/10000000), (34521/625000))]
def triangles : Fin 7 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,11⟩, ⟨0,1,11⟩, ⟨0,11,3⟩, ⟨0,1,11⟩], ![⟨0,11,12⟩, ⟨0,1,4⟩, ⟨0,12,4⟩, ⟨0,1,4⟩], ![⟨0,1,12⟩, ⟨0,1,4⟩, ⟨0,1,4⟩, ⟨0,1,4⟩]]
def cert (j : Fin 7) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A305002
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A305002
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71331897332953441),(344604553604916212,344869090411386463),(3669943671676024,3742001265713952),(-13935491528299065,-13851978418737569),(-7434660120913795,-7334798065236749),(-14361341137461124,-14073110761309414),(-8983794948197474,-8818526913611285),(-3417015353110497,-3128784976958787),(-1030890002543833,-1029608623353800)]
def sourceAngles : Fin 3 → Angle := ![⟨(71199628929804377/72057594037927936),(16533550393633/9007199254740992),⟨(55028287766174143953088936923577627769/100000000000000000000000000000000000000),(5502828776617414395308893692357762777/10000000000000000000000000000000000000)⟩,⟨(83497829585703178576470429117740825387/100000000000000000000000000000000000000),(20874457396425794644117607279435206347/25000000000000000000000000000000000000)⟩,⟨(99999831529994952424519067982868287467/100000000000000000000000000000000000000),(24999957882498738106129766995717071867/25000000000000000000000000000000000000)⟩,⟨(36711836035465453389392153248636047/20000000000000000000000000000000000000),(45889795044331816736740191560795059/25000000000000000000000000000000000000)⟩⟩,⟨(344736822008151337/72057594037927936),(66134201617563/36028797018963968),⟨(7173382147798600759426864300409258283/100000000000000000000000000000000000000),(7173382147798600759426864314179171307/100000000000000000000000000000000000000)⟩,⟨(-49871190552666888216841974024282677867/50000000000000000000000000000000000000),(-99742381105333776433683948034795442711/100000000000000000000000000000000000000)⟩,⟨(49999915764997366595290077271521870567/50000000000000000000000000000000000000),(19999966305998946638116030908608748227/20000000000000000000000000000000000000)⟩,⟨(22944897537095260395799189679856843/12500000000000000000000000000000000000),(36711836059352416633278703487770949/20000000000000000000000000000000000000)⟩⟩,⟨(926493117173747/18014398509481984),(9007199254741/18014398509481984),⟨(49933886653669936062963256732533665347/50000000000000000000000000000000000000),(19973554661467974425185302693013466139/20000000000000000000000000000000000000)⟩,⟨(2570401458613699652018694979378403789/50000000000000000000000000000000000000),(5140802917227399304037389958756807579/100000000000000000000000000000000000000)⟩,⟨(99999987500000260416642292068220148599/100000000000000000000000000000000000000),(499999937500001302083211460341100743/500000000000000000000000000000000000)⟩,⟨(3124999869791671069828038263416711/6250000000000000000000000000000000000),(49999997916666737117248612214667377/100000000000000000000000000000000000000)⟩⟩]
theorem angleChecks : ∀ i, AngleCheck sourceBox (sourceAngles i) i := by decide +kernel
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
end FifthLate768A305002
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305002Caps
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
theorem core0_val1 : core0 1 = (⟨(-3711549/10000000),(-2771653/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-3711549/10000000),(-2771653/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-2097361/10000000),(-3892507/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-2097361/10000000),(-3892507/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(1947447/5000000),(3983/500000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((1947447/5000000),(3983/500000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(-2153547/5000000),(283997/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((-2153547/5000000),(283997/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val6 : core0 6 = (⟨(-4329803/10000000),(34521/625000)⟩ : ℂ) := by
  unfold core0
  rw [show points 6 = ((-4329803/10000000),(34521/625000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A305002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305002Cap00_u_eq : (core0 0-core0 1) = plane ((-1288451/10000000),(2771653/10000000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305002Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A305002Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305002Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (2771653/20000000) := by
  rw [Late768A305002Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A305002Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (2771653/20000000) := by
  rw [Late768A305002Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A305002Cap00_scale (x : ℂ) : (-2771653:ℝ)*(10000000*x.re)+(-1288451:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A305002Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305002Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A305002Cap00_cond : FanConditions Late768A305002Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A305002Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A305002Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A305002Cap00_area_val : shoelace Late768A305002Cap00_chain = (47750568167717/200000000000000) := by
  norm_num [shoelace,Late768A305002Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A305002Cap00_in_half : ∀ p ∈ Late768A305002Cap00_chain, cross (core0 0-core0 1) p ≤ (2771653/20000000) := by
  intro p hp; simp only [Late768A305002Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305002Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2771653:ℝ)*(10000000*x.re)+(-1288451:ℝ)*(10000000*x.im) ≤ (13995502772283) := by
  let K := convexHull ℝ {x | x ∈ Late768A305002Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305002Cap00_chain at hp
    simp only [Late768A305002Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305002Cap00_chain Late768A305002Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A305002Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305002Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap00_chain])
  have g := CapGeometry.straight_cap Late768A305002Cap00_dir Late768A305002Cap00_base_a Late768A305002Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A305002Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47750568167717/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305002Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A305002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305002Cap01_u_eq : (core0 0-core0 2) = plane ((-2902639/10000000),(3892507/10000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305002Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A305002Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305002Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (3892507/20000000) := by
  rw [Late768A305002Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A305002Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (3892507/20000000) := by
  rw [Late768A305002Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A305002Cap01_scale (x : ℂ) : (-3892507:ℝ)*(10000000*x.re)+(-2902639:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A305002Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305002Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A305002Cap01_cond : FanConditions Late768A305002Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A305002Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A305002Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A305002Cap01_area_val : shoelace Late768A305002Cap01_chain = (44720764612107/200000000000000) := by
  norm_num [shoelace,Late768A305002Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A305002Cap01_in_half : ∀ p ∈ Late768A305002Cap01_chain, cross (core0 0-core0 2) p ≤ (3892507/20000000) := by
  intro p hp; simp only [Late768A305002Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305002Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3892507:ℝ)*(10000000*x.re)+(-2902639:ℝ)*(10000000*x.im) ≤ (22629576327893) := by
  let K := convexHull ℝ {x | x ∈ Late768A305002Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305002Cap01_chain at hp
    simp only [Late768A305002Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305002Cap01_chain Late768A305002Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A305002Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305002Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap01_chain])
  have g := CapGeometry.straight_cap Late768A305002Cap01_dir Late768A305002Cap01_base_a Late768A305002Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A305002Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((44720764612107/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305002Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A305002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305002Cap02_u_eq : (core0 1-core0 2) = plane ((-403547/2500000),(560427/5000000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305002Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A305002Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305002Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (863407355561/10000000000000) := by
  rw [Late768A305002Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A305002Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (863407355561/10000000000000) := by
  rw [Late768A305002Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A305002Cap02_scale (x : ℂ) : (-1120854:ℝ)*(10000000*x.re)+(-1614188:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A305002Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305002Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A305002Cap02_cond : FanConditions Late768A305002Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A305002Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A305002Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A305002Cap02_area_val : shoelace Late768A305002Cap02_chain = (47750568167717/200000000000000) := by
  norm_num [shoelace,Late768A305002Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A305002Cap02_in_half : ∀ p ∈ Late768A305002Cap02_chain, cross (core0 1-core0 2) p ≤ (863407355561/10000000000000) := by
  intro p hp; simp only [Late768A305002Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305002Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1120854:ℝ)*(10000000*x.re)+(-1614188:ℝ)*(10000000*x.im) ≤ (8771311327893) := by
  let K := convexHull ℝ {x | x ∈ Late768A305002Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305002Cap02_chain at hp
    simp only [Late768A305002Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305002Cap02_chain Late768A305002Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A305002Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305002Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap02_chain])
  have g := CapGeometry.straight_cap Late768A305002Cap02_dir Late768A305002Cap02_base_a Late768A305002Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A305002Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47750568167717/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305002Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A305002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305002Cap03_u_eq : (core0 1-core0 3) = plane ((-2177887/2500000),(-2771653/10000000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305002Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A305002Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305002Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (13858262228347/100000000000000) := by
  rw [Late768A305002Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A305002Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (13858262228347/100000000000000) := by
  rw [Late768A305002Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A305002Cap03_scale (x : ℂ) : (2771653:ℝ)*(10000000*x.re)+(-8711548:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A305002Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305002Cap03_chain := [core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A305002Cap03_cond : FanConditions Late768A305002Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A305002Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A305002Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A305002Cap03_area_val : shoelace Late768A305002Cap03_chain = (33512225732961/200000000000000) := by
  norm_num [shoelace,Late768A305002Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A305002Cap03_in_half : ∀ p ∈ Late768A305002Cap03_chain, cross (core0 1-core0 3) p ≤ (13858262228347/100000000000000) := by
  intro p hp; simp only [Late768A305002Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305002Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (2771653:ℝ)*(10000000*x.re)+(-8711548:ℝ)*(10000000*x.im) ≤ (28233842435386) := by
  let K := convexHull ℝ {x | x ∈ Late768A305002Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305002Cap03_chain at hp
    simp only [Late768A305002Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305002Cap03_chain Late768A305002Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A305002Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305002Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap03_chain])
  have g := CapGeometry.straight_cap Late768A305002Cap03_dir Late768A305002Cap03_base_a Late768A305002Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A305002Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((33512225732961/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305002Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A305002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305002Cap04_u_eq : (core0 2-core0 3) = plane ((-88717/125000),(-3892507/10000000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305002Cap04_dir : (core0 2-core0 3) ≠ 0 := by
  rw [Late768A305002Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305002Cap04_base_a : cross (core0 2-core0 3) (core0 3) = (19462531107493/100000000000000) := by
  rw [Late768A305002Cap04_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A305002Cap04_base_b : cross (core0 2-core0 3) (core0 2) = (19462531107493/100000000000000) := by
  rw [Late768A305002Cap04_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A305002Cap04_scale (x : ℂ) : (3892507:ℝ)*(10000000*x.re)+(-7097360:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [Late768A305002Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305002Cap04_chain := [core0 3,core0 4,core0 5,core0 6,core0 0,core0 1,core0 2]
private theorem Late768A305002Cap04_cond : FanConditions Late768A305002Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A305002Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A305002Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A305002Cap04_area_val : shoelace Late768A305002Cap04_chain = (47750568167717/200000000000000) := by
  norm_num [shoelace,Late768A305002Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A305002Cap04_in_half : ∀ p ∈ Late768A305002Cap04_chain, cross (core0 2-core0 3) p ≤ (19462531107493/100000000000000) := by
  intro p hp; simp only [Late768A305002Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305002Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3892507:ℝ)*(10000000*x.re)+(-7097360:ℝ)*(10000000*x.im) ≤ (19599768879776) := by
  let K := convexHull ℝ {x | x ∈ Late768A305002Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305002Cap04_chain at hp
    simp only [Late768A305002Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305002Cap04_chain Late768A305002Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A305002Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305002Cap04_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap04_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap04_chain])
  have g := CapGeometry.straight_cap Late768A305002Cap04_dir Late768A305002Cap04_base_a Late768A305002Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A305002Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47750568167717/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305002Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A305002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A305002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A305002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A305002Cap05_u_eq : (core0 4-core0 5) = plane ((2050497/2500000),(-244167/5000000)) := by
  rw [core0_val4,core0_val5]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A305002Cap05_dir : (core0 4-core0 5) ≠ 0 := by
  rw [Late768A305002Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A305002Cap05_base_a : cross (core0 4-core0 5) (core0 5) = (638844882669/25000000000000) := by
  rw [Late768A305002Cap05_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A305002Cap05_base_b : cross (core0 4-core0 5) (core0 4) = (638844882669/25000000000000) := by
  rw [Late768A305002Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A305002Cap05_scale (x : ℂ) : (488334:ℝ)*(10000000*x.re)+(8201988:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 4-core0 5) x := by
  rw [Late768A305002Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A305002Cap05_chain := [core0 5,core0 6,core0 0,core0 1,core0 2,core0 3,core0 4]
private theorem Late768A305002Cap05_cond : FanConditions Late768A305002Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A305002Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A305002Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A305002Cap05_area_val : shoelace Late768A305002Cap05_chain = (47750568167717/200000000000000) := by
  norm_num [shoelace,Late768A305002Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A305002Cap05_in_half : ∀ p ∈ Late768A305002Cap05_chain, cross (core0 4-core0 5) p ≤ (638844882669/25000000000000) := by
  intro p hp; simp only [Late768A305002Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A305002Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (488334:ℝ)*(10000000*x.re)+(8201988:ℝ)*(10000000*x.im) ≤ (2692617302959) := by
  let K := convexHull ℝ {x | x ∈ Late768A305002Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A305002Cap05_chain at hp
    simp only [Late768A305002Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A305002Cap05_chain Late768A305002Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A305002Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A305002Cap05_area_val] at flo
  have memA : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap05_chain])
  have memB : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A305002Cap05_chain])
  have g := CapGeometry.straight_cap Late768A305002Cap05_dir Late768A305002Cap05_base_a Late768A305002Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A305002Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47750568167717/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A305002Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A305002Caps
end

section
namespace Late768A305002OuterData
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
-- source cell 270, route 8951-0-8, SHA256 c3fcbd42f84972b75477f0f95895947b221b790a3a04787881516ea783343ff5, outer precision 32
def data_0_0 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 8771311327893, 19599768879776, 2692617302959, 1, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 8771311327893, 19599768879776, 2692617302959, 1, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1506509, -2531385, -1163425, -2527714, 342930, 1514090, 8771311327893, 19599768879776, 2692617302959, 1, 6, 32⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-1120854, -1614188, 2771653, -8711548, 488334, 8201988, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8771311327893, 28233842435386, 2692617302959, 1, 7, 32⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-1120854, -1614188, 2771653, -8711548, 488334, 8201988, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 8771311327893, 28233842435386, 2692617302959, 1, 1, 4⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 13995502772283, 19599768879776, 2692617302959, 1, 1, 2⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 8771311327893, 19599768879776, 2692617302959, 1, 0, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-1120854, -1614188, 2771653, -8711548, 488334, 8201988, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 8771311327893, 28233842435386, 2692617302959, 1, 1, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 13995502772283, 19599768879776, 2692617302959, 1, 2, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 13995502772283, 19599768879776, 2692617302959, 1, 3, 4⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 8771311327893, 19599768879776, 2692617302959, 1, 0, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 8771311327893, 19599768879776, 2692617302959, 1, 1, 2⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1619156, -2323265, 447488, -2467707, -2531385, 1506509, 8771311327893, 19599768879776, 2692617302959, 1, 0, 256⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8771311327893, 19599768879776, 2692617302959, 1, 1, 256⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8771311327893, 19599768879776, 2692617302959, 1, 1, 128⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8771311327893, 19599768879776, 2692617302959, 1, 1, 64⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8771311327893, 19599768879776, 2692617302959, 1, 1, 32⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8771311327893, 19599768879776, 2692617302959, 1, 1, 16⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 8771311327893, 19599768879776, 2692617302959, 1, 1, 8⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 13995502772283, 19599768879776, 2692617302959, 1, 1, 4⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-3892507, -2902639, 3892507, -7097360, 488334, 8201988, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 22629576327893, 19599768879776, 2692617302959, 1, 1, 2⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 8771311327893, 19599768879776, 2692617302959, 1, 0, 8⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-1120854, -1614188, 2771653, -8711548, 488334, 8201988, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 8771311327893, 28233842435386, 2692617302959, 1, 1, 8⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13995502772283, 19599768879776, 2692617302959, 1, 1, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 13995502772283, 19599768879776, 2692617302959, 1, 1, 2⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 8771311327893, 19599768879776, 2692617302959, 1, 0, 4⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-1120854, -1614188, 2771653, -8711548, 488334, 8201988, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 8771311327893, 28233842435386, 2692617302959, 1, 1, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 13995502772283, 19599768879776, 2692617302959, 1, 2, 4⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 13995502772283, 19599768879776, 2692617302959, 1, 3, 4⟩
theorem row_0_28 : valid data_0_28 = true := by decide +kernel
def data_0_29 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 8771311327893, 19599768879776, 2692617302959, 1, 0, 2⟩
theorem row_0_29 : valid data_0_29 = true := by decide +kernel
def data_0_30 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8771311327893, 19599768879776, 2692617302959, 1, 2, 4⟩
theorem row_0_30 : valid data_0_30 = true := by decide +kernel
def data_0_31 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8771311327893, 19599768879776, 2692617302959, 1, 6, 8⟩
theorem row_0_31 : valid data_0_31 = true := by decide +kernel
def data_0_32 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 8771311327893, 19599768879776, 2692617302959, 1, 224, 256⟩
theorem row_0_32 : valid data_0_32 = true := by decide +kernel
def data_0_33 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8771311327893, 19599768879776, 2692617302959, 1, 225, 256⟩
theorem row_0_33 : valid data_0_33 = true := by decide +kernel
def data_0_34 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8771311327893, 19599768879776, 2692617302959, 1, 113, 128⟩
theorem row_0_34 : valid data_0_34 = true := by decide +kernel
def data_0_35 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8771311327893, 19599768879776, 2692617302959, 1, 57, 64⟩
theorem row_0_35 : valid data_0_35 = true := by decide +kernel
def data_0_36 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8771311327893, 19599768879776, 2692617302959, 1, 29, 32⟩
theorem row_0_36 : valid data_0_36 = true := by decide +kernel
def data_0_37 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 8771311327893, 19599768879776, 2692617302959, 1, 15, 16⟩
theorem row_0_37 : valid data_0_37 = true := by decide +kernel
def data_0_38 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 8771311327893, 19599768879776, 2692617302959, 1, 0, 4⟩
theorem row_0_38 : valid data_0_38 = true := by decide +kernel
def data_0_39 : Row := ⟨-2771653, -1288451, 3892507, -7097360, 488334, 8201988, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 13995502772283, 19599768879776, 2692617302959, 1, 1, 4⟩
theorem row_0_39 : valid data_0_39 = true := by decide +kernel
def data_0_40 : Row := ⟨-1120854, -1614188, 3892507, -7097360, 488334, 8201988, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 8771311327893, 19599768879776, 2692617302959, 1, 1, 2⟩
theorem row_0_40 : valid data_0_40 = true := by decide +kernel
theorem cover_0_0_0 : contiguous [(0, 4), (4, 6), (6, 7), (7, 8), (8, 16), (16, 32)] 0 32 = true := by decide +kernel
theorem cover_0_0_1 : contiguous [(0, 1), (1, 2), (2, 3), (3, 4)] 0 4 = true := by decide +kernel
theorem cover_0_0_2 : contiguous [(0, 1), (1, 2)] 0 2 = true := by decide +kernel
theorem cover_0_0_3 : contiguous [(0, 1), (1, 2), (2, 4), (4, 8), (8, 16), (16, 32), (32, 64), (64, 128), (128, 256)] 0 256 = true := by decide +kernel
theorem cover_0_1_0 : contiguous [(0, 1), (1, 2), (2, 4), (4, 8)] 0 8 = true := by decide +kernel
theorem cover_0_1_1 : contiguous [(0, 1), (1, 2), (2, 3), (3, 4)] 0 4 = true := by decide +kernel
theorem cover_0_1_2 : contiguous [(0, 128), (128, 192), (192, 224), (224, 225), (225, 226), (226, 228), (228, 232), (232, 240), (240, 256)] 0 256 = true := by decide +kernel
theorem cover_0_1_3 : contiguous [(0, 1), (1, 2), (2, 4)] 0 4 = true := by decide +kernel
#print axioms row_0_0
#print axioms cover_0_0_0
end Late768A305002OuterData
end

section
namespace FifthLate768A305002AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (71864573838845425104242104:ℝ)+(-431042591193730559806600416:ℝ)*t+(-1098883877495552040913220648:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (71864573838845425104242104:ℝ) (-431042591193730559806600416:ℝ) (-1098883877495552040913220648:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (14662634245771868845224064:ℝ)+(175082848988796449074139664:ℝ)*t+(-1041681937902478484654202608:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (14662634245771868845224064:ℝ) (175082848988796449074139664:ℝ) (-1041681937902478484654202608:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (6:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (7:ℝ)) : 0 < (-17203343978300138243438336:ℝ)+(334535853915493295702416944:ℝ)*t+(-1009815959678406477565540208:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-17203343978300138243438336:ℝ) (334535853915493295702416944:ℝ) (-1009815959678406477565540208:ℝ) (6:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (7:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (8:ℝ)) : 0 < (-136842310758901051546818584:ℝ)+(886814853927116748169392912:ℝ)*t+(-887870034680923519096892600:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-136842310758901051546818584:ℝ) (886814853927116748169392912:ℝ) (-887870034680923519096892600:ℝ) (7:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-136842310758901051546818584:ℝ)+(886814853927116748169392912:ℝ)*t+(-887870034680923519096892600:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-136842310758901051546818584:ℝ) (886814853927116748169392912:ℝ) (-887870034680923519096892600:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-575491896559956675154311463:ℝ)+(2375370424704733838607867252:ℝ)*t+(-1414576045108621622442872959:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-575491896559956675154311463:ℝ) (2375370424704733838607867252:ℝ) (-1414576045108621622442872959:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (84865528981552584630091456:ℝ)+(262461341858219659779991872:ℝ)*t+(-1111884832638259200439070000:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (84865528981552584630091456:ℝ) (262461341858219659779991872:ℝ) (-1111884832638259200439070000:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-76784228237428938060491984:ℝ)+(768861115390959185363474112:ℝ)*t+(-947928117202395632583219200:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-76784228237428938060491984:ℝ) (768861115390959185363474112:ℝ) (-947928117202395632583219200:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-547743631499609837401546441:ℝ)+(1921383868035143772374940840:ℝ)*t+(-1442324310168968460195637981:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-547743631499609837401546441:ℝ) (1921383868035143772374940840:ℝ) (-1442324310168968460195637981:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1242776359824902937289307917:ℝ)+(2373380551483045904777120976:ℝ)*t+(-747291581843675360307876505:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1242776359824902937289307917:ℝ) (2373380551483045904777120976:ℝ) (-747291581843675360307876505:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (67527163076797438797919576:ℝ)+(543356851378808640483926832:ℝ)*t+(-1094546466733504054606898120:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (67527163076797438797919576:ℝ) (543356851378808640483926832:ℝ) (-1094546466733504054606898120:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-261792331324066345725344504:ℝ)+(1034276338444215423767987472:ℝ)*t+(-765226972332640270083634040:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-261792331324066345725344504:ℝ) (1034276338444215423767987472:ℝ) (-765226972332640270083634040:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (0:ℝ) ≤ (256:ℝ)*t) (hu : (256:ℝ)*t ≤ (1:ℝ)) : 0 < (3628517393754403979504464:ℝ)+(-503434641008573924358289536:ℝ)*t+(-1030647821050461019788483008:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (3628517393754403979504464:ℝ) (-503434641008573924358289536:ℝ) (-1030647821050461019788483008:ℝ) (0:ℝ) (256:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (256:ℝ)*t) (hu : (256:ℝ)*t ≤ (2:ℝ)) : 0 < (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1708149949291867878610784:ℝ) (531748979064998805793473792:ℝ) (-1025311153707414747930367760:ℝ) (1:ℝ) (256:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (1:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (2:ℝ)) : 0 < (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1708149949291867878610784:ℝ) (531748979064998805793473792:ℝ) (-1025311153707414747930367760:ℝ) (1:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (2:ℝ)) : 0 < (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1708149949291867878610784:ℝ) (531748979064998805793473792:ℝ) (-1025311153707414747930367760:ℝ) (1:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (2:ℝ)) : 0 < (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1708149949291867878610784:ℝ) (531748979064998805793473792:ℝ) (-1025311153707414747930367760:ℝ) (1:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (2:ℝ)) : 0 < (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1708149949291867878610784:ℝ) (531748979064998805793473792:ℝ) (-1025311153707414747930367760:ℝ) (1:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1708149949291867878610784:ℝ) (531748979064998805793473792:ℝ) (-1025311153707414747930367760:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-324987501007804826935872217:ℝ)+(2167626195232938461454212136:ℝ)*t+(-1665080440660773470661312205:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-324987501007804826935872217:ℝ) (2167626195232938461454212136:ℝ) (-1665080440660773470661312205:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-580673996322670390564299309:ℝ)+(3344568083988011071447237224:ℝ)*t+(-2426698961699543503276379361:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-580673996322670390564299309:ℝ) (3344568083988011071447237224:ℝ) (-2426698961699543503276379361:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (21057551190890092878872152:ℝ)+(33521530945923619469234496:ℝ)*t+(-1048076854847596708687850696:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (21057551190890092878872152:ℝ) (33521530945923619469234496:ℝ) (-1048076854847596708687850696:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-78958086441988873579778216:ℝ)+(773759319998002153057341264:ℝ)*t+(-945754258997835697063932968:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-78958086441988873579778216:ℝ) (773759319998002153057341264:ℝ) (-945754258997835697063932968:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-414609692719286588576348203:ℝ)+(2235621295476099261921234372:ℝ)*t+(-1575458248949291709020836219:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-414609692719286588576348203:ℝ) (2235621295476099261921234372:ℝ) (-1575458248949291709020836219:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-414609692719286588576348203:ℝ)+(2235621295476099261921234372:ℝ)*t+(-1575458248949291709020836219:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-414609692719286588576348203:ℝ) (2235621295476099261921234372:ℝ) (-1575458248949291709020836219:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (97321572368107701409763488:ℝ)+(93726053834375785878170400:ℝ)*t+(-1124340876024814317218742032:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (97321572368107701409763488:ℝ) (93726053834375785878170400:ℝ) (-1124340876024814317218742032:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-27524140350105017616999152:ℝ)+(640495767978146476188550560:ℝ)*t+(-997188205089719553026712032:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-27524140350105017616999152:ℝ) (640495767978146476188550560:ℝ) (-997188205089719553026712032:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-835916299027431027922126993:ℝ)+(2261830773151205409936880092:ℝ)*t+(-1154151642641147269675057429:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-835916299027431027922126993:ℝ) (2261830773151205409936880092:ℝ) (-1154151642641147269675057429:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-1143489792291205103339437315:ℝ)+(2448111408376591365173318184:ℝ)*t+(-846578149377373194257747107:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-1143489792291205103339437315:ℝ) (2448111408376591365173318184:ℝ) (-846578149377373194257747107:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_29 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (99602116808667267592983784:ℝ)+(376533345726865983599674224:ℝ)*t+(-1126621420465373883401962328:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (99602116808667267592983784:ℝ) (376533345726865983599674224:ℝ) (-1126621420465373883401962328:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_30 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-192448233519768753971270120:ℝ) (954228475924322165797195728:ℝ) (-834571070136937861837708424:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_31 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-192448233519768753971270120:ℝ) (954228475924322165797195728:ℝ) (-834571070136937861837708424:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_32 (t : ℝ) (hl : (224:ℝ) ≤ (256:ℝ)*t) (hu : (256:ℝ)*t ≤ (225:ℝ)) : 0 < (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-192448233519768753971270120:ℝ) (954228475924322165797195728:ℝ) (-834571070136937861837708424:ℝ) (224:ℝ) (256:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_33 (t : ℝ) (hl : (225:ℝ) ≤ (256:ℝ)*t) (hu : (256:ℝ)*t ≤ (226:ℝ)) : 0 < (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-705750223891822421916551912:ℝ) (1087657535961110294214441840:ℝ) (-321269079764884193892426632:ℝ) (225:ℝ) (256:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_34 (t : ℝ) (hl : (113:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (114:ℝ)) : 0 < (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-705750223891822421916551912:ℝ) (1087657535961110294214441840:ℝ) (-321269079764884193892426632:ℝ) (113:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_35 (t : ℝ) (hl : (57:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (58:ℝ)) : 0 < (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-705750223891822421916551912:ℝ) (1087657535961110294214441840:ℝ) (-321269079764884193892426632:ℝ) (57:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_36 (t : ℝ) (hl : (29:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (30:ℝ)) : 0 < (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-705750223891822421916551912:ℝ) (1087657535961110294214441840:ℝ) (-321269079764884193892426632:ℝ) (29:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_37 (t : ℝ) (hl : (15:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (16:ℝ)) : 0 < (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-705750223891822421916551912:ℝ) (1087657535961110294214441840:ℝ) (-321269079764884193892426632:ℝ) (15:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_38 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (30319116152201839202731648:ℝ)+(384481144126938228024125280:ℝ)*t+(-1057338419808908455011710192:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (30319116152201839202731648:ℝ) (384481144126938228024125280:ℝ) (-1057338419808908455011710192:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_39 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-180832163569329709829835769:ℝ)+(1960544880238473650373740208:ℝ)*t+(-1809235778099248587767348653:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-180832163569329709829835769:ℝ) (1960544880238473650373740208:ℝ) (-1809235778099248587767348653:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_40 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-181179678458485296760000856:ℝ)+(1095276255169739221255400064:ℝ)*t+(-845839625198221319048977688:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-181179678458485296760000856:ℝ) (1095276255169739221255400064:ℝ) (-845839625198221319048977688:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A305002AngularRows
end

section
namespace Late768A305002Charts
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
 | 34 => 1
 | 35 => 1
 | 36 => 1
 | 37 => 1
 | 38 => 1
 | 39 => 1
 | 40 => 1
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
 | 21 => 0
 | 22 => 0
 | 23 => 0
 | 24 => 0
 | 25 => 1
 | 26 => 1
 | 27 => 1
 | 28 => 1
 | 29 => 2
 | 30 => 2
 | 31 => 2
 | 32 => 2
 | 33 => 2
 | 34 => 2
 | 35 => 2
 | 36 => 2
 | 37 => 2
 | 38 => 3
 | 39 => 3
 | 40 => 3
 | _ => 99
def poly_0 (j : Nat) (t : ℝ) : ℝ :=
 match j with
 | 0 => (71864573838845425104242104:ℝ)+(-431042591193730559806600416:ℝ)*t+(-1098883877495552040913220648:ℝ)*t^2
 | 1 => (14662634245771868845224064:ℝ)+(175082848988796449074139664:ℝ)*t+(-1041681937902478484654202608:ℝ)*t^2
 | 2 => (-17203343978300138243438336:ℝ)+(334535853915493295702416944:ℝ)*t+(-1009815959678406477565540208:ℝ)*t^2
 | 3 => (-136842310758901051546818584:ℝ)+(886814853927116748169392912:ℝ)*t+(-887870034680923519096892600:ℝ)*t^2
 | 4 => (-136842310758901051546818584:ℝ)+(886814853927116748169392912:ℝ)*t+(-887870034680923519096892600:ℝ)*t^2
 | 5 => (-575491896559956675154311463:ℝ)+(2375370424704733838607867252:ℝ)*t+(-1414576045108621622442872959:ℝ)*t^2
 | 6 => (84865528981552584630091456:ℝ)+(262461341858219659779991872:ℝ)*t+(-1111884832638259200439070000:ℝ)*t^2
 | 7 => (-76784228237428938060491984:ℝ)+(768861115390959185363474112:ℝ)*t+(-947928117202395632583219200:ℝ)*t^2
 | 8 => (-547743631499609837401546441:ℝ)+(1921383868035143772374940840:ℝ)*t+(-1442324310168968460195637981:ℝ)*t^2
 | 9 => (-1242776359824902937289307917:ℝ)+(2373380551483045904777120976:ℝ)*t+(-747291581843675360307876505:ℝ)*t^2
 | 10 => (67527163076797438797919576:ℝ)+(543356851378808640483926832:ℝ)*t+(-1094546466733504054606898120:ℝ)*t^2
 | 11 => (-261792331324066345725344504:ℝ)+(1034276338444215423767987472:ℝ)*t+(-765226972332640270083634040:ℝ)*t^2
 | 12 => (3628517393754403979504464:ℝ)+(-503434641008573924358289536:ℝ)*t+(-1030647821050461019788483008:ℝ)*t^2
 | 13 => (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2
 | 14 => (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2
 | 15 => (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2
 | 16 => (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2
 | 17 => (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2
 | 18 => (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2
 | 19 => (-324987501007804826935872217:ℝ)+(2167626195232938461454212136:ℝ)*t+(-1665080440660773470661312205:ℝ)*t^2
 | 20 => (-580673996322670390564299309:ℝ)+(3344568083988011071447237224:ℝ)*t+(-2426698961699543503276379361:ℝ)*t^2
 | 21 => (21057551190890092878872152:ℝ)+(33521530945923619469234496:ℝ)*t+(-1048076854847596708687850696:ℝ)*t^2
 | 22 => (-78958086441988873579778216:ℝ)+(773759319998002153057341264:ℝ)*t+(-945754258997835697063932968:ℝ)*t^2
 | 23 => (-414609692719286588576348203:ℝ)+(2235621295476099261921234372:ℝ)*t+(-1575458248949291709020836219:ℝ)*t^2
 | 24 => (-414609692719286588576348203:ℝ)+(2235621295476099261921234372:ℝ)*t+(-1575458248949291709020836219:ℝ)*t^2
 | 25 => (97321572368107701409763488:ℝ)+(93726053834375785878170400:ℝ)*t+(-1124340876024814317218742032:ℝ)*t^2
 | 26 => (-27524140350105017616999152:ℝ)+(640495767978146476188550560:ℝ)*t+(-997188205089719553026712032:ℝ)*t^2
 | 27 => (-835916299027431027922126993:ℝ)+(2261830773151205409936880092:ℝ)*t+(-1154151642641147269675057429:ℝ)*t^2
 | 28 => (-1143489792291205103339437315:ℝ)+(2448111408376591365173318184:ℝ)*t+(-846578149377373194257747107:ℝ)*t^2
 | 29 => (99602116808667267592983784:ℝ)+(376533345726865983599674224:ℝ)*t+(-1126621420465373883401962328:ℝ)*t^2
 | 30 => (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2
 | 31 => (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2
 | 32 => (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2
 | 33 => (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2
 | 34 => (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2
 | 35 => (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2
 | 36 => (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2
 | 37 => (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2
 | 38 => (30319116152201839202731648:ℝ)+(384481144126938228024125280:ℝ)*t+(-1057338419808908455011710192:ℝ)*t^2
 | 39 => (-180832163569329709829835769:ℝ)+(1960544880238473650373740208:ℝ)*t+(-1809235778099248587767348653:ℝ)*t^2
 | 40 => (-181179678458485296760000856:ℝ)+(1095276255169739221255400064:ℝ)*t+(-845839625198221319048977688:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (71864573838845425104242104:ℝ)+(-431042591193730559806600416:ℝ)*t+(-1098883877495552040913220648:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (14662634245771868845224064:ℝ)+(175082848988796449074139664:ℝ)*t+(-1041681937902478484654202608:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305002AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/32
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-17203343978300138243438336:ℝ)+(334535853915493295702416944:ℝ)*t+(-1009815959678406477565540208:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/4
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-136842310758901051546818584:ℝ)+(886814853927116748169392912:ℝ)*t+(-887870034680923519096892600:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A305002AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/2
          ·
            have bad := hs 4 (by decide) (by decide)
            change (-136842310758901051546818584:ℝ)+(886814853927116748169392912:ℝ)*t+(-887870034680923519096892600:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A305002AngularRows.row_0_4 t (by linarith) (by linarith)
            linarith
          ·
            have bad := hs 5 (by decide) (by decide)
            change (-575491896559956675154311463:ℝ)+(2375370424704733838607867252:ℝ)*t+(-1414576045108621622442872959:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A305002AngularRows.row_0_5 t (by linarith) (by linarith)
            linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 6 (by decide) (by decide)
    change (84865528981552584630091456:ℝ)+(262461341858219659779991872:ℝ)*t+(-1111884832638259200439070000:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_6 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 7 (by decide) (by decide)
      change (-76784228237428938060491984:ℝ)+(768861115390959185363474112:ℝ)*t+(-947928117202395632583219200:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305002AngularRows.row_0_7 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-547743631499609837401546441:ℝ)+(1921383868035143772374940840:ℝ)*t+(-1442324310168968460195637981:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 9 (by decide) (by decide)
        change (-1242776359824902937289307917:ℝ)+(2373380551483045904777120976:ℝ)*t+(-747291581843675360307876505:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_9 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 10 (by decide) (by decide)
    change (67527163076797438797919576:ℝ)+(543356851378808640483926832:ℝ)*t+(-1094546466733504054606898120:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 11 (by decide) (by decide)
    change (-261792331324066345725344504:ℝ)+(1034276338444215423767987472:ℝ)*t+(-765226972332640270083634040:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/256
  ·
    have bad := hs 12 (by decide) (by decide)
    change (3628517393754403979504464:ℝ)+(-503434641008573924358289536:ℝ)*t+(-1030647821050461019788483008:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_12 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/128
    ·
      have bad := hs 13 (by decide) (by decide)
      change (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305002AngularRows.row_0_13 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/64
      ·
        have bad := hs 14 (by decide) (by decide)
        change (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_14 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/32
        ·
          have bad := hs 15 (by decide) (by decide)
          change (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A305002AngularRows.row_0_15 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/16
          ·
            have bad := hs 16 (by decide) (by decide)
            change (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A305002AngularRows.row_0_16 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (1:ℝ)/8
            ·
              have bad := hs 17 (by decide) (by decide)
              change (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A305002AngularRows.row_0_17 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (1:ℝ)/4
              ·
                have bad := hs 18 (by decide) (by decide)
                change (-1708149949291867878610784:ℝ)+(531748979064998805793473792:ℝ)*t+(-1025311153707414747930367760:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A305002AngularRows.row_0_18 t (by linarith) (by linarith)
                linarith
              ·
                by_cases cut7 : t ≤ (1:ℝ)/2
                ·
                  have bad := hs 19 (by decide) (by decide)
                  change (-324987501007804826935872217:ℝ)+(2167626195232938461454212136:ℝ)*t+(-1665080440660773470661312205:ℝ)*t^2 ≤ 0 at bad
                  have good := FifthLate768A305002AngularRows.row_0_19 t (by linarith) (by linarith)
                  linarith
                ·
                  have bad := hs 20 (by decide) (by decide)
                  change (-580673996322670390564299309:ℝ)+(3344568083988011071447237224:ℝ)*t+(-2426698961699543503276379361:ℝ)*t^2 ≤ 0 at bad
                  have good := FifthLate768A305002AngularRows.row_0_20 t (by linarith) (by linarith)
                  linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 21 (by decide) (by decide)
    change (21057551190890092878872152:ℝ)+(33521530945923619469234496:ℝ)*t+(-1048076854847596708687850696:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_21 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 22 (by decide) (by decide)
      change (-78958086441988873579778216:ℝ)+(773759319998002153057341264:ℝ)*t+(-945754258997835697063932968:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305002AngularRows.row_0_22 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 23 (by decide) (by decide)
        change (-414609692719286588576348203:ℝ)+(2235621295476099261921234372:ℝ)*t+(-1575458248949291709020836219:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_23 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 24 (by decide) (by decide)
        change (-414609692719286588576348203:ℝ)+(2235621295476099261921234372:ℝ)*t+(-1575458248949291709020836219:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_24 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 25 (by decide) (by decide)
    change (97321572368107701409763488:ℝ)+(93726053834375785878170400:ℝ)*t+(-1124340876024814317218742032:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_25 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 26 (by decide) (by decide)
      change (-27524140350105017616999152:ℝ)+(640495767978146476188550560:ℝ)*t+(-997188205089719553026712032:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305002AngularRows.row_0_26 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 27 (by decide) (by decide)
        change (-835916299027431027922126993:ℝ)+(2261830773151205409936880092:ℝ)*t+(-1154151642641147269675057429:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_27 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 28 (by decide) (by decide)
        change (-1143489792291205103339437315:ℝ)+(2448111408376591365173318184:ℝ)*t+(-846578149377373194257747107:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_28 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 29 (by decide) (by decide)
    change (99602116808667267592983784:ℝ)+(376533345726865983599674224:ℝ)*t+(-1126621420465373883401962328:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_29 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 30 (by decide) (by decide)
      change (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305002AngularRows.row_0_30 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 31 (by decide) (by decide)
        change (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A305002AngularRows.row_0_31 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (225:ℝ)/256
        ·
          have bad := hs 32 (by decide) (by decide)
          change (-192448233519768753971270120:ℝ)+(954228475924322165797195728:ℝ)*t+(-834571070136937861837708424:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A305002AngularRows.row_0_32 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (113:ℝ)/128
          ·
            have bad := hs 33 (by decide) (by decide)
            change (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A305002AngularRows.row_0_33 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (57:ℝ)/64
            ·
              have bad := hs 34 (by decide) (by decide)
              change (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A305002AngularRows.row_0_34 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (29:ℝ)/32
              ·
                have bad := hs 35 (by decide) (by decide)
                change (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A305002AngularRows.row_0_35 t (by linarith) (by linarith)
                linarith
              ·
                by_cases cut7 : t ≤ (15:ℝ)/16
                ·
                  have bad := hs 36 (by decide) (by decide)
                  change (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 ≤ 0 at bad
                  have good := FifthLate768A305002AngularRows.row_0_36 t (by linarith) (by linarith)
                  linarith
                ·
                  have bad := hs 37 (by decide) (by decide)
                  change (-705750223891822421916551912:ℝ)+(1087657535961110294214441840:ℝ)*t+(-321269079764884193892426632:ℝ)*t^2 ≤ 0 at bad
                  have good := FifthLate768A305002AngularRows.row_0_37 t (by linarith) (by linarith)
                  linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 38 (by decide) (by decide)
    change (30319116152201839202731648:ℝ)+(384481144126938228024125280:ℝ)*t+(-1057338419808908455011710192:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A305002AngularRows.row_0_38 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 39 (by decide) (by decide)
      change (-180832163569329709829835769:ℝ)+(1960544880238473650373740208:ℝ)*t+(-1809235778099248587767348653:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305002AngularRows.row_0_39 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 40 (by decide) (by decide)
      change (-181179678458485296760000856:ℝ)+(1095276255169739221255400064:ℝ)*t+(-845839625198221319048977688:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A305002AngularRows.row_0_40 t (by linarith) (by linarith)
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
end Late768A305002Charts
end

section
namespace Late768A305002Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1506509:ℝ)+(-1614188:ℝ)*(-2531385:ℝ))+2*t*(-(-1120854:ℝ)*(-2531385:ℝ)+(-1614188:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(-880095:ℝ)+(8201988:ℝ)*(1836895:ℝ))+2*t*(-(488334:ℝ)*(1836895:ℝ)+(8201988:ℝ)*(-880095:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 1 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1506509:ℝ)+(-1614188:ℝ)*(-2531385:ℝ))+2*t*(-(-1120854:ℝ)*(-2531385:ℝ)+(-1614188:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(89255:ℝ)+(-7097360:ℝ)*(-2374877:ℝ))+2*t*(-(3892507:ℝ)*(-2374877:ℝ)+(-7097360:ℝ)*(89255:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(342930:ℝ)+(8201988:ℝ)*(1514090:ℝ))+2*t*(-(488334:ℝ)*(1514090:ℝ)+(8201988:ℝ)*(342930:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 2 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1506509:ℝ)+(-1614188:ℝ)*(-2531385:ℝ))+2*t*(-(-1120854:ℝ)*(-2531385:ℝ)+(-1614188:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-1163425:ℝ)+(-7097360:ℝ)*(-2527714:ℝ))+2*t*(-(3892507:ℝ)*(-2527714:ℝ)+(-7097360:ℝ)*(-1163425:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(342930:ℝ)+(8201988:ℝ)*(1514090:ℝ))+2*t*(-(488334:ℝ)*(1514090:ℝ)+(8201988:ℝ)*(342930:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 3 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1506509:ℝ)+(-1614188:ℝ)*(-2531385:ℝ))+2*t*(-(-1120854:ℝ)*(-2531385:ℝ)+(-1614188:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1506509:ℝ)+(-8711548:ℝ)*(-2531385:ℝ))+2*t*(-(2771653:ℝ)*(-2531385:ℝ)+(-8711548:ℝ)*(-1506509:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28233842435386:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2467707:ℝ)+(8201988:ℝ)*(447488:ℝ))+2*t*(-(488334:ℝ)*(447488:ℝ)+(8201988:ℝ)*(2467707:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 4 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1506509:ℝ)+(-1614188:ℝ)*(-2531385:ℝ))+2*t*(-(-1120854:ℝ)*(-2531385:ℝ)+(-1614188:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1506509:ℝ)+(-8711548:ℝ)*(-2531385:ℝ))+2*t*(-(2771653:ℝ)*(-2531385:ℝ)+(-8711548:ℝ)*(-1506509:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28233842435386:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2467707:ℝ)+(8201988:ℝ)*(447488:ℝ))+2*t*(-(488334:ℝ)*(447488:ℝ)+(8201988:ℝ)*(2467707:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 5 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1198025:ℝ)+(-1288451:ℝ)*(1882341:ℝ))+2*t*(-(-2771653:ℝ)*(1882341:ℝ)+(-1288451:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-1506509:ℝ)+(-7097360:ℝ)*(-2531385:ℝ))+2*t*(-(3892507:ℝ)*(-2531385:ℝ)+(-7097360:ℝ)*(-1506509:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2467707:ℝ)+(8201988:ℝ)*(447488:ℝ))+2*t*(-(488334:ℝ)*(447488:ℝ)+(8201988:ℝ)*(2467707:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 6 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1882341:ℝ)+(-1614188:ℝ)*(-1198025:ℝ))+2*t*(-(-1120854:ℝ)*(-1198025:ℝ)+(-1614188:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(2531385:ℝ)+(-7097360:ℝ)*(-1506509:ℝ))+2*t*(-(3892507:ℝ)*(-1506509:ℝ)+(-7097360:ℝ)*(2531385:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1619156:ℝ)+(8201988:ℝ)*(2323265:ℝ))+2*t*(-(488334:ℝ)*(2323265:ℝ)+(8201988:ℝ)*(1619156:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 7 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1882341:ℝ)+(-1614188:ℝ)*(-1198025:ℝ))+2*t*(-(-1120854:ℝ)*(-1198025:ℝ)+(-1614188:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1882341:ℝ)+(-8711548:ℝ)*(-1198025:ℝ))+2*t*(-(2771653:ℝ)*(-1198025:ℝ)+(-8711548:ℝ)*(-1882341:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28233842435386:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1619156:ℝ)+(8201988:ℝ)*(2323265:ℝ))+2*t*(-(488334:ℝ)*(2323265:ℝ)+(8201988:ℝ)*(1619156:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 8 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-447488:ℝ)+(-1288451:ℝ)*(2467707:ℝ))+2*t*(-(-2771653:ℝ)*(2467707:ℝ)+(-1288451:ℝ)*(-447488:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-1882341:ℝ)+(-7097360:ℝ)*(-1198025:ℝ))+2*t*(-(3892507:ℝ)*(-1198025:ℝ)+(-7097360:ℝ)*(-1882341:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1619156:ℝ)+(8201988:ℝ)*(2323265:ℝ))+2*t*(-(488334:ℝ)*(2323265:ℝ)+(8201988:ℝ)*(1619156:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 9 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-447488:ℝ)+(-1288451:ℝ)*(2467707:ℝ))+2*t*(-(-2771653:ℝ)*(2467707:ℝ)+(-1288451:ℝ)*(-447488:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-1882341:ℝ)+(-7097360:ℝ)*(-1198025:ℝ))+2*t*(-(3892507:ℝ)*(-1198025:ℝ)+(-7097360:ℝ)*(-1882341:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2527714:ℝ)+(8201988:ℝ)*(-1163425:ℝ))+2*t*(-(488334:ℝ)*(-1163425:ℝ)+(8201988:ℝ)*(2527714:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 10 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(-447488:ℝ))+2*t*(-(-1120854:ℝ)*(-447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(1198025:ℝ)+(-7097360:ℝ)*(-1882341:ℝ))+2*t*(-(3892507:ℝ)*(-1882341:ℝ)+(-7097360:ℝ)*(1198025:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(2531385:ℝ))+2*t*(-(488334:ℝ)*(2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 11 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(1619156:ℝ))+2*t*(-(-1120854:ℝ)*(1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(-447488:ℝ))+2*t*(-(3892507:ℝ)*(-447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(2531385:ℝ))+2*t*(-(488334:ℝ)*(2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 12 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+2*t*(-(-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(-2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+2*t*(-(488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(-2531385:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 13 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+2*t*(-(-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+2*t*(-(488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 14 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+2*t*(-(-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+2*t*(-(488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 15 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+2*t*(-(-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+2*t*(-(488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 16 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+2*t*(-(-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+2*t*(-(488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 17 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+2*t*(-(-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+2*t*(-(488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 18 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+2*t*(-(-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+2*t*(-(488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 19 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-2531385:ℝ)+(-1288451:ℝ)*(1506509:ℝ))+2*t*(-(-2771653:ℝ)*(1506509:ℝ)+(-1288451:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+2*t*(-(3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+2*t*(-(488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 20 => ((1:ℝ)*((1-t^2)*((-3892507:ℝ)*(-2531385:ℝ)+(-2902639:ℝ)*(1506509:ℝ))+2*t*(-(-3892507:ℝ)*(1506509:ℝ)+(-2902639:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3892507:ℝ)*tx+(-2902639:ℝ)*ty)) ≤ (22629576327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+2*t*(-(3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+2*t*(-(488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 21 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1198025:ℝ)+(-1614188:ℝ)*(-1882341:ℝ))+2*t*(-(-1120854:ℝ)*(-1882341:ℝ)+(-1614188:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(342930:ℝ)+(-7097360:ℝ)*(-1514090:ℝ))+2*t*(-(3892507:ℝ)*(-1514090:ℝ)+(-7097360:ℝ)*(342930:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(89255:ℝ)+(8201988:ℝ)*(2374877:ℝ))+2*t*(-(488334:ℝ)*(2374877:ℝ)+(8201988:ℝ)*(89255:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 22 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1198025:ℝ)+(-1614188:ℝ)*(-1882341:ℝ))+2*t*(-(-1120854:ℝ)*(-1882341:ℝ)+(-1614188:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-1198025:ℝ)+(-8711548:ℝ)*(-1882341:ℝ))+2*t*(-(2771653:ℝ)*(-1882341:ℝ)+(-8711548:ℝ)*(-1198025:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28233842435386:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2323265:ℝ)+(8201988:ℝ)*(1619156:ℝ))+2*t*(-(488334:ℝ)*(1619156:ℝ)+(8201988:ℝ)*(2323265:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 23 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1506509:ℝ)+(-1288451:ℝ)*(2531385:ℝ))+2*t*(-(-2771653:ℝ)*(2531385:ℝ)+(-1288451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-1198025:ℝ)+(-7097360:ℝ)*(-1882341:ℝ))+2*t*(-(3892507:ℝ)*(-1882341:ℝ)+(-7097360:ℝ)*(-1198025:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2323265:ℝ)+(8201988:ℝ)*(1619156:ℝ))+2*t*(-(488334:ℝ)*(1619156:ℝ)+(8201988:ℝ)*(2323265:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 24 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1506509:ℝ)+(-1288451:ℝ)*(2531385:ℝ))+2*t*(-(-2771653:ℝ)*(2531385:ℝ)+(-1288451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-1198025:ℝ)+(-7097360:ℝ)*(-1882341:ℝ))+2*t*(-(3892507:ℝ)*(-1882341:ℝ)+(-7097360:ℝ)*(-1198025:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2323265:ℝ)+(8201988:ℝ)*(1619156:ℝ))+2*t*(-(488334:ℝ)*(1619156:ℝ)+(8201988:ℝ)*(2323265:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 25 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2531385:ℝ)+(-1614188:ℝ)*(-1506509:ℝ))+2*t*(-(-1120854:ℝ)*(-1506509:ℝ)+(-1614188:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(1882341:ℝ)+(-7097360:ℝ)*(-1198025:ℝ))+2*t*(-(3892507:ℝ)*(-1198025:ℝ)+(-7097360:ℝ)*(1882341:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(447488:ℝ)+(8201988:ℝ)*(2467707:ℝ))+2*t*(-(488334:ℝ)*(2467707:ℝ)+(8201988:ℝ)*(447488:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 26 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2531385:ℝ)+(-1614188:ℝ)*(-1506509:ℝ))+2*t*(-(-1120854:ℝ)*(-1506509:ℝ)+(-1614188:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((2771653:ℝ)*(-2531385:ℝ)+(-8711548:ℝ)*(-1506509:ℝ))+2*t*(-(2771653:ℝ)*(-1506509:ℝ)+(-8711548:ℝ)*(-2531385:ℝ))+(1+t^2)*((2771653:ℝ)*tx+(-8711548:ℝ)*ty)) ≤ (28233842435386:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(447488:ℝ)+(8201988:ℝ)*(2467707:ℝ))+2*t*(-(488334:ℝ)*(2467707:ℝ)+(8201988:ℝ)*(447488:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 27 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1619156:ℝ)+(-1288451:ℝ)*(2323265:ℝ))+2*t*(-(-2771653:ℝ)*(2323265:ℝ)+(-1288451:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2531385:ℝ)+(-7097360:ℝ)*(-1506509:ℝ))+2*t*(-(3892507:ℝ)*(-1506509:ℝ)+(-7097360:ℝ)*(-2531385:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1514090:ℝ)+(8201988:ℝ)*(342930:ℝ))+2*t*(-(488334:ℝ)*(342930:ℝ)+(8201988:ℝ)*(1514090:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 28 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1619156:ℝ)+(-1288451:ℝ)*(2323265:ℝ))+2*t*(-(-2771653:ℝ)*(2323265:ℝ)+(-1288451:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2531385:ℝ)+(-7097360:ℝ)*(-1506509:ℝ))+2*t*(-(3892507:ℝ)*(-1506509:ℝ)+(-7097360:ℝ)*(-2531385:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(-1198025:ℝ))+2*t*(-(488334:ℝ)*(-1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 29 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2323265:ℝ)+(-1614188:ℝ)*(-1619156:ℝ))+2*t*(-(-1120854:ℝ)*(-1619156:ℝ)+(-1614188:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(1506509:ℝ)+(-7097360:ℝ)*(-2531385:ℝ))+2*t*(-(3892507:ℝ)*(-2531385:ℝ)+(-7097360:ℝ)*(1506509:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+2*t*(-(488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 30 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(447488:ℝ))+2*t*(-(-1120854:ℝ)*(447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+2*t*(-(488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 31 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(447488:ℝ))+2*t*(-(-1120854:ℝ)*(447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+2*t*(-(488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 32 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(447488:ℝ))+2*t*(-(-1120854:ℝ)*(447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1198025:ℝ)+(8201988:ℝ)*(1882341:ℝ))+2*t*(-(488334:ℝ)*(1882341:ℝ)+(8201988:ℝ)*(1198025:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 33 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(447488:ℝ))+2*t*(-(-1120854:ℝ)*(447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(-2531385:ℝ))+2*t*(-(488334:ℝ)*(-2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 34 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(447488:ℝ))+2*t*(-(-1120854:ℝ)*(447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(-2531385:ℝ))+2*t*(-(488334:ℝ)*(-2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 35 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(447488:ℝ))+2*t*(-(-1120854:ℝ)*(447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(-2531385:ℝ))+2*t*(-(488334:ℝ)*(-2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 36 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(447488:ℝ))+2*t*(-(-1120854:ℝ)*(447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(-2531385:ℝ))+2*t*(-(488334:ℝ)*(-2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 37 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(447488:ℝ))+2*t*(-(-1120854:ℝ)*(447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(-1619156:ℝ))+2*t*(-(3892507:ℝ)*(-1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(-2531385:ℝ))+2*t*(-(488334:ℝ)*(-2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 38 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-447488:ℝ)+(-1614188:ℝ)*(-2467707:ℝ))+2*t*(-(-1120854:ℝ)*(-2467707:ℝ)+(-1614188:ℝ)*(-447488:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(1619156:ℝ)+(-7097360:ℝ)*(-2323265:ℝ))+2*t*(-(3892507:ℝ)*(-2323265:ℝ)+(-7097360:ℝ)*(1619156:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+2*t*(-(488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(2531385:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 39 => ((1:ℝ)*((1-t^2)*((-2771653:ℝ)*(-1882341:ℝ)+(-1288451:ℝ)*(1198025:ℝ))+2*t*(-(-2771653:ℝ)*(1198025:ℝ)+(-1288451:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2771653:ℝ)*tx+(-1288451:ℝ)*ty)) ≤ (13995502772283:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(-447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+2*t*(-(488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(2531385:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | 40 => ((1:ℝ)*((1-t^2)*((-1120854:ℝ)*(-1882341:ℝ)+(-1614188:ℝ)*(1198025:ℝ))+2*t*(-(-1120854:ℝ)*(1198025:ℝ)+(-1614188:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1120854:ℝ)*tx+(-1614188:ℝ)*ty)) ≤ (8771311327893:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((3892507:ℝ)*(-447488:ℝ)+(-7097360:ℝ)*(-2467707:ℝ))+2*t*(-(3892507:ℝ)*(-2467707:ℝ)+(-7097360:ℝ)*(-447488:ℝ))+(1+t^2)*((3892507:ℝ)*tx+(-7097360:ℝ)*ty)) ≤ (19599768879776:ℝ)*(1+t^2)) ∧ ((1:ℝ)*((1-t^2)*((488334:ℝ)*(2531385:ℝ)+(8201988:ℝ)*(1506509:ℝ))+2*t*(-(488334:ℝ)*(1506509:ℝ)+(8201988:ℝ)*(2531385:ℝ))+(1+t^2)*((488334:ℝ)*tx+(8201988:ℝ)*ty)) ≤ (2692617302959:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A305002Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A305002Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A305002Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1163425:ℝ) (-2527714:ℝ) (342930:ℝ) (1514090:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A305002Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26987209727196:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (2771653:ℝ) (-8711548:ℝ) (488334:ℝ) (8201988:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8771311327893:ℝ) (28233842435386:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A305002Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26987209727196:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (2771653:ℝ) (-8711548:ℝ) (488334:ℝ) (8201988:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (8771311327893:ℝ) (28233842435386:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A305002Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A305002Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A305002Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26987209727196:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (2771653:ℝ) (-8711548:ℝ) (488334:ℝ) (8201988:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (8771311327893:ℝ) (28233842435386:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A305002Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A305002Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A305002Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A305002Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A305002Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (-2531385:ℝ) (1506509:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A305002Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A305002Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A305002Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A305002Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A305002Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A305002Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A305002Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A305002Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (30508838390490:ℝ) (38925066107493:ℝ) (-3892507:ℝ) (-2902639:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (22629576327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A305002Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A305002Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26987209727196:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (2771653:ℝ) (-8711548:ℝ) (488334:ℝ) (8201988:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (8771311327893:ℝ) (28233842435386:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A305002Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A305002Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A305002Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A305002Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (26987209727196:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (2771653:ℝ) (-8711548:ℝ) (488334:ℝ) (8201988:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (8771311327893:ℝ) (28233842435386:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A305002Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A305002Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_29 (t tx ty : ℝ) (h : support_0 29 t tx ty) : Late768A305002Charts.poly_0 29 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_30 (t tx ty : ℝ) (h : support_0 30 t tx ty) : Late768A305002Charts.poly_0 30 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_31 (t tx ty : ℝ) (h : support_0 31 t tx ty) : Late768A305002Charts.poly_0 31 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_32 (t tx ty : ℝ) (h : support_0 32 t tx ty) : Late768A305002Charts.poly_0 32 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_33 (t tx ty : ℝ) (h : support_0 33 t tx ty) : Late768A305002Charts.poly_0 33 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_34 (t tx ty : ℝ) (h : support_0 34 t tx ty) : Late768A305002Charts.poly_0 34 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_35 (t tx ty : ℝ) (h : support_0 35 t tx ty) : Late768A305002Charts.poly_0 35 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_36 (t tx ty : ℝ) (h : support_0 36 t tx ty) : Late768A305002Charts.poly_0 36 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_37 (t tx ty : ℝ) (h : support_0 37 t tx ty) : Late768A305002Charts.poly_0 37 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_38 (t tx ty : ℝ) (h : support_0 38 t tx ty) : Late768A305002Charts.poly_0 38 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_39 (t tx ty : ℝ) (h : support_0 39 t tx ty) : Late768A305002Charts.poly_0 39 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (22103870215530:ℝ) (24686723672737:ℝ) (-2771653:ℝ) (-1288451:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (13995502772283:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
theorem row_0_40 (t tx ty : ℝ) (h : support_0 40 t tx ty) : Late768A305002Charts.poly_0 40 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35392177902156:ℝ) (8404968174960:ℝ) (14238342434756:ℝ) (-1120854:ℝ) (-1614188:ℝ) (3892507:ℝ) (-7097360:ℝ) (488334:ℝ) (8201988:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (8771311327893:ℝ) (19599768879776:ℝ) (2692617302959:ℝ) (1:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A305002Charts.poly_0]
  norm_num at q ⊢
  first | exact q | linarith only [q] | nlinarith only [q]
#print axioms row_0_0
end Late768A305002Raw
end

section
namespace Late768A305002CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2771653:ℝ)*x+(-1288451:ℝ)*y ≤ (13995502772283:ℝ)/1
def cap_1 (x y : ℝ) : Prop := (-3892507:ℝ)*x+(-2902639:ℝ)*y ≤ (22629576327893:ℝ)/1
def cap_2 (x y : ℝ) : Prop := (-1120854:ℝ)*x+(-1614188:ℝ)*y ≤ (8771311327893:ℝ)/1
def cap_3 (x y : ℝ) : Prop := (2771653:ℝ)*x+(-8711548:ℝ)*y ≤ (28233842435386:ℝ)/1
def cap_4 (x y : ℝ) : Prop := (3892507:ℝ)*x+(-7097360:ℝ)*y ≤ (19599768879776:ℝ)/1
def cap_5 (x y : ℝ) : Prop := (488334:ℝ)*x+(8201988:ℝ)*y ≤ (2692617302959:ℝ)/1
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
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305002Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305002Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305002Raw.support_0 2 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305002Raw.support_0 3 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305002Raw.support_0 4 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A305002Raw.support_0 5 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A305002Raw.support_0 6 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A305002Raw.support_0 7 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A305002Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A305002Raw.support_0 9 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A305002Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A305002Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 12 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 13 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 16 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 17 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 18 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 19 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A305002Raw.support_0 20 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A305002Raw.support_0 21 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A305002Raw.support_0 22 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A305002Raw.support_0 23 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A305002Raw.support_0 24 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A305002Raw.support_0 25 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A305002Raw.support_0 26 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A305002Raw.support_0 27 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A305002Raw.support_0 28 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_29 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 29 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_30 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 30 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_31 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 31 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_32 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 32 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_33 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 33 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_34 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 34 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_35 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 35 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_36 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 36 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_37 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A305002Raw.support_0 37 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_38 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A305002Raw.support_0 38 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_39 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A305002Raw.support_0 39 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
theorem row_0_40 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A305002Raw.support_0 40 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A305002Raw.support_0]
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
end Late768A305002CapRows
end

section
namespace Late768A305002Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A305002CapRows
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
end Late768A305002Position
end

section
namespace Late768A305002Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A305002CapRows Late768A305002Position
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
end Late768A305002Container

end

section
namespace Late768A305002Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A305002Charts.hand_0 j = hand → Late768A305002Charts.quarter_0 j = quarter → Late768A305002Raw.support_0 j t tx ty) : False := by
  apply Late768A305002Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 41 := by
    by_contra hn
    have hout : Late768A305002Charts.hand_0 j = 99 := by
      unfold Late768A305002Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A305002Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A305002Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A305002Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A305002Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A305002Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A305002Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A305002Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A305002Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A305002Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A305002Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A305002Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A305002Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A305002Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A305002Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A305002Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A305002Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A305002Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A305002Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A305002Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A305002Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A305002Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A305002Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A305002Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A305002Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A305002Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A305002Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A305002Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A305002Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A305002Raw.row_0_28 t tx ty (hs 28 hj hk)
  case «29» => exact Late768A305002Raw.row_0_29 t tx ty (hs 29 hj hk)
  case «30» => exact Late768A305002Raw.row_0_30 t tx ty (hs 30 hj hk)
  case «31» => exact Late768A305002Raw.row_0_31 t tx ty (hs 31 hj hk)
  case «32» => exact Late768A305002Raw.row_0_32 t tx ty (hs 32 hj hk)
  case «33» => exact Late768A305002Raw.row_0_33 t tx ty (hs 33 hj hk)
  case «34» => exact Late768A305002Raw.row_0_34 t tx ty (hs 34 hj hk)
  case «35» => exact Late768A305002Raw.row_0_35 t tx ty (hs 35 hj hk)
  case «36» => exact Late768A305002Raw.row_0_36 t tx ty (hs 36 hj hk)
  case «37» => exact Late768A305002Raw.row_0_37 t tx ty (hs 37 hj hk)
  case «38» => exact Late768A305002Raw.row_0_38 t tx ty (hs 38 hj hk)
  case «39» => exact Late768A305002Raw.row_0_39 t tx ty (hs 39 hj hk)
  case «40» => exact Late768A305002Raw.row_0_40 t tx ty (hs 40 hj hk)
end Late768A305002Terminal
end

section
namespace Late768A305002Exclusion
open FifthStrict FifthStrict.CircleChart Late768A305002CapRows Late768A305002Container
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
  apply Late768A305002Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A305002Charts.hand_0 j) (Late768A305002Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 41 := by
    by_contra hn
    have hout : Late768A305002Charts.hand_0 j = 99 := by
      unfold Late768A305002Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «29» => exact row_0_29 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «30» => exact row_0_30 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «31» => exact row_0_31 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «32» => exact row_0_32 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «33» => exact row_0_33 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «34» => exact row_0_34 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «35» => exact row_0_35 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «36» => exact row_0_36 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «37» => exact row_0_37 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «38» => exact row_0_38 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «39» => exact row_0_39 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
  case «40» => exact row_0_40 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A305002Charts.hand_0,Late768A305002Charts.quarter_0] using hrow)
end Late768A305002Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A305002CapRows Late768A305002Container
open scoped ENNReal
namespace FifthLate768A305002
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A305002Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans (by norm_num [FifthLate768A305002Caps.budget,U4,U4Q])
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [cap,cap_0,div_one] using FifthLate768A305002Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_1,div_one] using FifthLate768A305002Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_2,div_one] using FifthLate768A305002Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_3,div_one] using FifthLate768A305002Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_4,div_one] using FifthLate768A305002Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · simpa only [cap,cap_5,div_one] using FifthLate768A305002Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A305002
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A305002
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A305002Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A305002
end
