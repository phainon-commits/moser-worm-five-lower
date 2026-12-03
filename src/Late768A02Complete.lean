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
namespace FifthLate768A02
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30631, 2, 0], SHA256 c7a5259e3390561bd97853197e68bfbbb42da3c21b72261f7a7a865521a3d648
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-950145770890691/4503599627370496), (-14959072234476577/72057594037927936), (-14150845645270059/36028797018963968), (-28097421321826391/72057594037927936)⟩, ⟨(1161169413963567/18014398509481984), (4845944579076711/72057594037927936), (437418730974971/18014398509481984), (2017688855804887/72057594037927936)⟩, ⟨(-7831270762000001/18014398509481984), (-15558002565314375/36028797018963968), (970035183072539/18014398509481984), (2071823687444405/36028797018963968)⟩, ⟨(-28799754173386709/72057594037927936), (-28464579360877847/72057594037927936), (3647421759421075/72057594037927936), (3823325571553863/72057594037927936)⟩, ⟨(-27073821019868455/72057594037927936), (-26744537692548921/72057594037927936), (-20306714024981995/72057594037927936), (-10068569161787167/36028797018963968)⟩, ⟨(-774796846292433/18014398509481984), (-2764697718211263/72057594037927936), (-21213809819521/70368744177664), (-5389631827935057/18014398509481984)⟩, ⟨(1440080514067353/72057594037927936), (1768689240913421/72057594037927936), (1855649843281633/72057594037927936), (1018357394693809/36028797018963968)⟩, ⟨(-4362873317094793/9007199254740992), (-34608147640313453/72057594037927936), (-170640323602747/4503599627370496), (-2603029816004455/72057594037927936)⟩, ⟨(1528849213394191/4503599627370496), (24770432754930775/72057594037927936), (-3113233960873977/36028797018963968), (-6113620584777339/72057594037927936)⟩, ⟨(28062347310244169/72057594037927936), (7089296551672265/18014398509481984), (271265595053411/36028797018963968), (669746551746319/72057594037927936)⟩, ⟨(-31316233085000059/72057594037927936), (-7751846936094085/18014398509481984), (2026560979439853/36028797018963968), (4165969295850321/72057594037927936)⟩]
def points : Fin 7 → PQ := ![((-1/2), (0)), ((-74231/200000), (-2794589/10000000)), ((-2090991/10000000), (-3889167/10000000)), ((-430099/10000000), (-1495923/5000000)), ((4999999/10000000), (0)), ((3894433/10000000), (75291/10000000)), ((-269129/625000), (280061/5000000))]
def triangles : Fin 7 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,7⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,2,1⟩, ⟨0,7,1⟩, ⟨0,2,1⟩, ⟨0,2,1⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,11⟩, ⟨0,1,11⟩, ⟨0,11,3⟩, ⟨0,1,11⟩], ![⟨0,11,12⟩, ⟨0,1,4⟩, ⟨0,1,12⟩, ⟨0,1,4⟩]]
def cert (j : Fin 7) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A02
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A02
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71331897332953441),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13768465309176072),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8983794948197473),(-3417015353110497,-3128784976958787),(-1030890002543833,-1029608623353800)]
def sourceAngles : Fin 3 → Angle := ![⟨(71199628929804377/72057594037927936),(16533550393633/9007199254740992),⟨(55028287766174143953088936923577627769/100000000000000000000000000000000000000),(5502828776617414395308893692357762777/10000000000000000000000000000000000000)⟩,⟨(83497829585703178576470429117740825387/100000000000000000000000000000000000000),(20874457396425794644117607279435206347/25000000000000000000000000000000000000)⟩,⟨(99999831529994952424519067982868287467/100000000000000000000000000000000000000),(24999957882498738106129766995717071867/25000000000000000000000000000000000000)⟩,⟨(36711836035465453389392153248636047/20000000000000000000000000000000000000),(45889795044331816736740191560795059/25000000000000000000000000000000000000)⟩⟩,⟨(344736822008151337/72057594037927936),(66134201617563/36028797018963968),⟨(7173382147798600759426864300409258283/100000000000000000000000000000000000000),(7173382147798600759426864314179171307/100000000000000000000000000000000000000)⟩,⟨(-49871190552666888216841974024282677867/50000000000000000000000000000000000000),(-99742381105333776433683948034795442711/100000000000000000000000000000000000000)⟩,⟨(49999915764997366595290077271521870567/50000000000000000000000000000000000000),(19999966305998946638116030908608748227/20000000000000000000000000000000000000)⟩,⟨(22944897537095260395799189679856843/12500000000000000000000000000000000000),(36711836059352416633278703487770949/20000000000000000000000000000000000000)⟩⟩,⟨(116937539553561/2251799813685248),(144115188075855/72057594037927936),⟨(1248314880281461939228078788813874857/1250000000000000000000000000000000000),(99865190422516955138246303105109988561/100000000000000000000000000000000000000)⟩,⟨(2595368079600069716984815454445701659/50000000000000000000000000000000000000),(5190736159200139433969630908891403319/100000000000000000000000000000000000000)⟩,⟨(49999900000033333330099031496428705999/50000000000000000000000000000000000000),(99999800000066666660198062992857411999/100000000000000000000000000000000000000)⟩,⟨(19999986666669212319011709490103607/10000000000000000000000000000000000000),(199999866666692123190117094901036071/100000000000000000000000000000000000000)⟩⟩]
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
end FifthLate768A02
end

section
open FifthStrict FifthStrict.Inner FifthLate768A02 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A02Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def budget : ℝ := U4+1/2^32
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
theorem core0_val1 : core0 1 = (⟨(-74231/200000),(-2794589/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-74231/200000),(-2794589/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-2090991/10000000),(-3889167/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-2090991/10000000),(-3889167/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(-430099/10000000),(-1495923/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((-430099/10000000),(-1495923/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(3894433/10000000),(75291/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((3894433/10000000),(75291/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val6 : core0 6 = (⟨(-269129/625000),(280061/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 6 = ((-269129/625000),(280061/5000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A02Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A02 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A02Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A02Cap00_u_eq : (core0 0-core0 1) = plane ((-25769/200000),(2794589/10000000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A02Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A02Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A02Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (2794589/20000000) := by
  rw [Late768A02Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A02Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (2794589/20000000) := by
  rw [Late768A02Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A02Cap00_scale (x : ℂ) : (-2794589:ℝ)*(10000000*x.re)+(-1288450:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A02Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A02Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A02Cap00_cond : FanConditions Late768A02Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A02Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A02Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A02Cap00_area_val : shoelace Late768A02Cap00_chain = (47789375951317/200000000000000) := by
  norm_num [shoelace,Late768A02Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A02Cap00_in_half : ∀ p ∈ Late768A02Cap00_chain, cross (core0 0-core0 1) p ≤ (2794589/20000000) := by
  intro p hp; simp only [Late768A02Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A02Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2794589:ℝ)*(10000000*x.re)+(-1288450:ℝ)*(10000000*x.im) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A02Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A02Cap00_chain at hp
    simp only [Late768A02Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A02Cap00_chain Late768A02Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A02Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A02Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap00_chain])
  have g := CapGeometry.straight_cap Late768A02Cap00_dir Late768A02Cap00_base_a Late768A02Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A02Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47789375951317/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A02Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A02Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A02 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A02Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A02Cap01_u_eq : (core0 0-core0 2) = plane ((-2909009/10000000),(3889167/10000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A02Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A02Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A02Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (3889167/20000000) := by
  rw [Late768A02Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A02Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (3889167/20000000) := by
  rw [Late768A02Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A02Cap01_scale (x : ℂ) : (-3889167:ℝ)*(10000000*x.re)+(-2909009:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A02Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A02Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A02Cap01_cond : FanConditions Late768A02Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A02Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A02Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A02Cap01_area_val : shoelace Late768A02Cap01_chain = (22335444310083/100000000000000) := by
  norm_num [shoelace,Late768A02Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A02Cap01_in_half : ∀ p ∈ Late768A02Cap01_chain, cross (core0 0-core0 2) p ≤ (3889167/20000000) := by
  intro p hp; simp only [Late768A02Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A02Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3889167:ℝ)*(10000000*x.re)+(-2909009:ℝ)*(10000000*x.im) ≤ (7082110110478470760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A02Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A02Cap01_chain at hp
    simp only [Late768A02Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A02Cap01_chain Late768A02Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A02Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A02Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap01_chain])
  have g := CapGeometry.straight_cap Late768A02Cap01_dir Late768A02Cap01_base_a Late768A02Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A02Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((22335444310083/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A02Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A02Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A02 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A02Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A02Cap02_u_eq : (core0 1-core0 2) = plane ((-1620559/10000000),(547289/5000000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A02Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A02Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A02Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (8591377331151/100000000000000) := by
  rw [Late768A02Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A02Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (8591377331151/100000000000000) := by
  rw [Late768A02Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A02Cap02_scale (x : ℂ) : (-1094578:ℝ)*(10000000*x.re)+(-1620559:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A02Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A02Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A02Cap02_cond : FanConditions Late768A02Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A02Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A02Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A02Cap02_area_val : shoelace Late768A02Cap02_chain = (47789375951317/200000000000000) := by
  norm_num [shoelace,Late768A02Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A02Cap02_in_half : ∀ p ∈ Late768A02Cap02_chain, cross (core0 1-core0 2) p ≤ (8591377331151/100000000000000) := by
  intro p hp; simp only [Late768A02Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A02Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1094578:ℝ)*(10000000*x.re)+(-1620559:ℝ)*(10000000*x.im) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A02Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A02Cap02_chain at hp
    simp only [Late768A02Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A02Cap02_chain Late768A02Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A02Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A02Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap02_chain])
  have g := CapGeometry.straight_cap Late768A02Cap02_dir Late768A02Cap02_base_a Late768A02Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A02Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47789375951317/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A02Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A02Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A02 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A02Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A02Cap03_u_eq : (core0 1-core0 3) = plane ((-3281451/10000000),(197257/10000000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A02Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A02Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A02Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (9902436086989/100000000000000) := by
  rw [Late768A02Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A02Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (9902436086989/100000000000000) := by
  rw [Late768A02Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A02Cap03_scale (x : ℂ) : (-197257:ℝ)*(10000000*x.re)+(-3281451:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A02Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A02Cap03_chain := [core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A02Cap03_cond : FanConditions Late768A02Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A02Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A02Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A02Cap03_area_val : shoelace Late768A02Cap03_chain = (22258619242651/100000000000000) := by
  norm_num [shoelace,Late768A02Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A02Cap03_in_half : ∀ p ∈ Late768A02Cap03_chain, cross (core0 1-core0 3) p ≤ (9902436086989/100000000000000) := by
  intro p hp; simp only [Late768A02Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A02Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-197257:ℝ)*(10000000*x.re)+(-3281451:ℝ)*(10000000*x.im) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A02Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A02Cap03_chain at hp
    simp only [Late768A02Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A02Cap03_chain Late768A02Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A02Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A02Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap03_chain])
  have g := CapGeometry.straight_cap Late768A02Cap03_dir Late768A02Cap03_base_a Late768A02Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A02Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((22258619242651/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A02Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A02Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A02 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A02Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A02Cap04_u_eq : (core0 1-core0 4) = plane ((-8711549/10000000),(-2794589/10000000)) := by
  rw [core0_val1,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A02Cap04_dir : (core0 1-core0 4) ≠ 0 := by
  rw [Late768A02Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A02Cap04_base_a : cross (core0 1-core0 4) (core0 4) = (13972942205411/100000000000000) := by
  rw [Late768A02Cap04_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A02Cap04_base_b : cross (core0 1-core0 4) (core0 1) = (13972942205411/100000000000000) := by
  rw [Late768A02Cap04_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A02Cap04_scale (x : ℂ) : (2794589:ℝ)*(10000000*x.re)+(-8711549:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 4) x := by
  rw [Late768A02Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A02Cap04_chain := [core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A02Cap04_cond : FanConditions Late768A02Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A02Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A02Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A02Cap04_area_val : shoelace Late768A02Cap04_chain = (3362851759557/20000000000000) := by
  norm_num [shoelace,Late768A02Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A02Cap04_in_half : ∀ p ∈ Late768A02Cap04_chain, cross (core0 1-core0 4) p ≤ (13972942205411/100000000000000) := by
  intro p hp; simp only [Late768A02Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A02Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (2794589:ℝ)*(10000000*x.re)+(-8711549:ℝ)*(10000000*x.im) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A02Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A02Cap04_chain at hp
    simp only [Late768A02Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A02Cap04_chain Late768A02Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A02Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A02Cap04_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap04_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap04_chain])
  have g := CapGeometry.straight_cap Late768A02Cap04_dir Late768A02Cap04_base_a Late768A02Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A02Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((3362851759557/20000000000000):ℝ)) flo budget_pos upper
  rw [Late768A02Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A02Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A02 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A02Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A02Cap05_u_eq : (core0 2-core0 4) = plane ((-709099/1000000),(-3889167/10000000)) := by
  rw [core0_val2,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A02Cap05_dir : (core0 2-core0 4) ≠ 0 := by
  rw [Late768A02Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A02Cap05_base_a : cross (core0 2-core0 4) (core0 4) = (19445831110833/100000000000000) := by
  rw [Late768A02Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A02Cap05_base_b : cross (core0 2-core0 4) (core0 2) = (19445831110833/100000000000000) := by
  rw [Late768A02Cap05_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A02Cap05_scale (x : ℂ) : (3889167:ℝ)*(10000000*x.re)+(-7090990:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 4) x := by
  rw [Late768A02Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A02Cap05_chain := [core0 4,core0 5,core0 6,core0 0,core0 1,core0 2]
private theorem Late768A02Cap05_cond : FanConditions Late768A02Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A02Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A02Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A02Cap05_area_val : shoelace Late768A02Cap05_chain = (47692783832143/200000000000000) := by
  norm_num [shoelace,Late768A02Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A02Cap05_in_half : ∀ p ∈ Late768A02Cap05_chain, cross (core0 2-core0 4) p ≤ (19445831110833/100000000000000) := by
  intro p hp; simp only [Late768A02Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A02Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3889167:ℝ)*(10000000*x.re)+(-7090990:ℝ)*(10000000*x.im) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A02Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A02Cap05_chain at hp
    simp only [Late768A02Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A02Cap05_chain Late768A02Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A02Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A02Cap05_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap05_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap05_chain])
  have g := CapGeometry.straight_cap Late768A02Cap05_dir Late768A02Cap05_base_a Late768A02Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A02Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47692783832143/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A02Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A02Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A02 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A02Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A02Cap06_u_eq : (core0 5-core0 6) = plane ((8200497/10000000),(-484831/10000000)) := by
  rw [core0_val5,core0_val6]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A02Cap06_dir : (core0 5-core0 6) ≠ 0 := by
  rw [Late768A02Cap06_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A02Cap06_base_a : cross (core0 5-core0 6) (core0 6) = (50111309309/2000000000000) := by
  rw [Late768A02Cap06_u_eq,core0_val6]; norm_num [plane,cross]
private theorem Late768A02Cap06_base_b : cross (core0 5-core0 6) (core0 5) = (50111309309/2000000000000) := by
  rw [Late768A02Cap06_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A02Cap06_scale (x : ℂ) : (484831:ℝ)*(10000000*x.re)+(8200497:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 5-core0 6) x := by
  rw [Late768A02Cap06_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A02Cap06_chain := [core0 6,core0 0,core0 1,core0 2,core0 3,core0 4,core0 5]
private theorem Late768A02Cap06_cond : FanConditions Late768A02Cap06_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A02Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A02Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A02Cap06_area_val : shoelace Late768A02Cap06_chain = (47789375951317/200000000000000) := by
  norm_num [shoelace,Late768A02Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A02Cap06_in_half : ∀ p ∈ Late768A02Cap06_chain, cross (core0 5-core0 6) p ≤ (50111309309/2000000000000) := by
  intro p hp; simp only [Late768A02Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A02Cap06_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_6 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (484831:ℝ)*(10000000*x.re)+(8200497:ℝ)*(10000000*x.im) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A02Cap06_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A02Cap06_chain at hp
    simp only [Late768A02Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A02Cap06_chain Late768A02Cap06_cond (convex_convexHull ℝ {x | x ∈ Late768A02Cap06_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A02Cap06_area_val] at flo
  have memA : core0 6 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap06_chain])
  have memB : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A02Cap06_chain])
  have g := CapGeometry.straight_cap Late768A02Cap06_dir Late768A02Cap06_base_a Late768A02Cap06_base_b (CapGeometry.support_of_vertices _ _ Late768A02Cap06_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47789375951317/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A02Cap06_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_6
end FifthLate768A02Caps
end

section
namespace Late768A02OuterData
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
-- source cell 270, route 8951-0-8, SHA256 c7a5259e3390561bd97853197e68bfbbb42da3c21b72261f7a7a865521a3d648, outer precision 32
def data_0_0 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-197257, -3281451, 3889167, -7090990, 484831, 8200497, -1506509, -2531385, -1163425, -2527714, 2467707, 447488, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-197257, -3281451, 2794589, -8711549, 484831, 8200497, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-197257, -3281451, 2794589, -8711549, 484831, 8200497, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1619156, -2323265, 447488, -2467707, -2531385, 1506509, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 128⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 128⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 64⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 32⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 16⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 8⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-3889167, -2909009, 3889167, -7090990, 484831, 8200497, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 7082110110478470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-197257, -3281451, 2794589, -8711549, 484831, 8200497, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 8⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-197257, -3281451, 2794589, -8711549, 484831, 8200497, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_28 : valid data_0_28 = true := by decide +kernel
def data_0_29 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 6, 8⟩
theorem row_0_29 : valid data_0_29 = true := by decide +kernel
def data_0_30 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 7, 8⟩
theorem row_0_30 : valid data_0_30 = true := by decide +kernel
def data_0_31 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_31 : valid data_0_31 = true := by decide +kernel
def data_0_32 : Row := ⟨-2794589, -1288450, 3889167, -7090990, 484831, 8200497, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_32 : valid data_0_32 = true := by decide +kernel
def data_0_33 : Row := ⟨-1094578, -1620559, 3889167, -7090990, 484831, 8200497, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589, 6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589, 813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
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
end Late768A02OuterData
end

section
namespace FifthLate768A02AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (22682976294431753079284825447081077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(-130639334473430152383501260625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-338001315245417369218178323302918922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (22682976294431753079284825447081077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (-130639334473430152383501260625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-338001315245417369218178323302918922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (5132423527661239785328203572081077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(55033640276249090900449988750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-320450762478646855924221701427918922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (5132423527661239785328203572081077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (55033640276249090900449988750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-320450762478646855924221701427918922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-41594414998142907155922737899202757554962481846023970728554063889352505275100107087680347921494682218605176:ℝ)+(275620663553944744654871479375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-274872650546066726819067264774202757554962481846023970728554063889352505275100107087680347921494682218605176:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-41594414998142907155922737899202757554962481846023970728554063889352505275100107087680347921494682218605176:ℝ) (275620663553944744654871479375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-274872650546066726819067264774202757554962481846023970728554063889352505275100107087680347921494682218605176:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-31991169906809916790432755679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(211964580222589468402099842500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-211349242729647106934978358179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-31991169906809916790432755679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (211964580222589468402099842500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-211349242729647106934978358179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-180218988437712678860374734238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(746894421516063473357657491250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-444560518592821208924199956738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-180218988437712678860374734238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (746894421516063473357657491250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-444560518592821208924199956738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (26250306455309955399762243259581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(83323030651147102816922339375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-341568645406295571538655741115418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (26250306455309955399762243259581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (83323030651147102816922339375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-341568645406295571538655741115418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-17635411701273197857727655679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(183793340622481274482655567500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225705000935183825867683458179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-17635411701273197857727655679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (183793340622481274482655567500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-225705000935183825867683458179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-171599659265965610188334312050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(604455732105738588438390163750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-453179847764568277596240378925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-171599659265965610188334312050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (604455732105738588438390163750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-453179847764568277596240378925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-390019437422485323386174412050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(746299051993177024826821513750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234760069608048564398400278925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-390019437422485323386174412050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (746299051993177024826821513750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-234760069608048564398400278925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (20705002826293219569495200759581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(169285690960567402869135390000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-336023341777278835708388698615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (20705002826293219569495200759581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (169285690960567402869135390000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-336023341777278835708388698615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-80549529825794209191125869865418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(318563793988410994016515939375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234768809125191406947767627990418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-80549529825794209191125869865418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (318563793988410994016515939375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-234768809125191406947767627990418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (1:ℝ)) : 0 < (1622727518712688938811220759581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(-154219279299397197756641758125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-316941066469698305077704718615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (1622727518712688938811220759581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (-154219279299397197756641758125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-316941066469698305077704718615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (0:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (2:ℝ)) : 0 < (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (1:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (2:ℝ)) : 0 < (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (1:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (1:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (2:ℝ)) : 0 < (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (1:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (2:ℝ)) : 0 < (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (1:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-101514263957606139016386117675637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(681356549239831287957641777500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-523265243072927748768188573300637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-101514263957606139016386117675637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (681356549239831287957641777500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-523265243072927748768188573300637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-181211375143048298126701277394206168430821359071193439658388825707437088429672998943353838011231351807621738:ℝ)+(1043961821477300091163134136250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-756712949290932479837939386144206168430821359071193439658388825707437088429672998943353838011231351807621738:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-181211375143048298126701277394206168430821359071193439658388825707437088429672998943353838011231351807621738:ℝ) (1043961821477300091163134136250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-756712949290932479837939386144206168430821359071193439658388825707437088429672998943353838011231351807621738:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (7177562049781299229518942634581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(11382713227551906841340416875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-322495901000766915368412440490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (7177562049781299229518942634581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (11382713227551906841340416875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-322495901000766915368412440490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-18155062897586495694398598179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(184963256760783109339990647500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225185349738870528031012515679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-18155062897586495694398598179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (184963256760783109339990647500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-225185349738870528031012515679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-129634752557382428930404594238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(702882251270546093918295766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-495144754473151458854170096738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-129634752557382428930404594238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (702882251270546093918295766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-495144754473151458854170096738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-129634752557382428930404594238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(702882251270546093918295766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-495144754473151458854170096738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-129634752557382428930404594238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (702882251270546093918295766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-495144754473151458854170096738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (30263386236490500389970260134581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(31437109515283046122636868125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-345581725187476116528863757990418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (30263386236490500389970260134581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (31437109515283046122636868125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-345581725187476116528863757990418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-5859144408296967331251938179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(153132273909965651274606762500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-237481268228160056394159175679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-5859144408296967331251938179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (153132273909965651274606762500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-237481268228160056394159175679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-262131494407415107942317229550637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(711245957764691844057531352500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-362648012623118779842257461425637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-262131494407415107942317229550637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (711245957764691844057531352500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-362648012623118779842257461425637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-358788110527903904161457867050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(769698097986673912473143552500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-265991396502629983623116823925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-358788110527903904161457867050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (769698097986673912473143552500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-265991396502629983623116823925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (30723853603082603224857889509581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(118050570707884431093133718750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-346042192554068219363751387365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (30723853603082603224857889509581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (118050570707884431093133718750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-346042192554068219363751387365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-59187098102643275309499515490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(294025625254174215500475043125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256131240848342340829393982365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-59187098102643275309499515490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (294025625254174215500475043125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-256131240848342340829393982365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_29 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-59187098102643275309499515490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(294025625254174215500475043125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256131240848342340829393982365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-59187098102643275309499515490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (294025625254174215500475043125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-256131240848342340829393982365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_30 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-217608681651008985256186113615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(335072479038401365166957131875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-97709657299976630882707384240418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-217608681651008985256186113615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (335072479038401365166957131875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-97709657299976630882707384240418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_31 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (9877070043707874514031817009581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(119899024351032354373478729375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-325195408994693490652925314865418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (9877070043707874514031817009581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ) (119899024351032354373478729375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-325195408994693490652925314865418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_32 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-56204035772618076370735903925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(616192565473083244659837951250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-568575471257915811413838787050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-56204035772618076370735903925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (616192565473083244659837951250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-568575471257915811413838787050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_33 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-56322091303126665253023033615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(337739482325093216693595970000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-258996247647858950885870464240418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-56322091303126665253023033615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (337739482325093216693595970000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-258996247647858950885870464240418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A02AngularRows
end

section
namespace Late768A02Charts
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
 | 0 => (22682976294431753079284825447081077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(-130639334473430152383501260625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-338001315245417369218178323302918922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 1 => (5132423527661239785328203572081077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(55033640276249090900449988750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-320450762478646855924221701427918922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 2 => (-41594414998142907155922737899202757554962481846023970728554063889352505275100107087680347921494682218605176:ℝ)+(275620663553944744654871479375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-274872650546066726819067264774202757554962481846023970728554063889352505275100107087680347921494682218605176:ℝ)*t^2
 | 3 => (-31991169906809916790432755679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(211964580222589468402099842500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-211349242729647106934978358179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2
 | 4 => (-180218988437712678860374734238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(746894421516063473357657491250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-444560518592821208924199956738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 5 => (26250306455309955399762243259581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(83323030651147102816922339375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-341568645406295571538655741115418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 6 => (-17635411701273197857727655679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(183793340622481274482655567500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225705000935183825867683458179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2
 | 7 => (-171599659265965610188334312050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(604455732105738588438390163750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-453179847764568277596240378925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 8 => (-390019437422485323386174412050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(746299051993177024826821513750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234760069608048564398400278925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 9 => (20705002826293219569495200759581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(169285690960567402869135390000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-336023341777278835708388698615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 10 => (-80549529825794209191125869865418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(318563793988410994016515939375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234768809125191406947767627990418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 11 => (1622727518712688938811220759581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(-154219279299397197756641758125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-316941066469698305077704718615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 12 => (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 13 => (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 14 => (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 15 => (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 16 => (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 17 => (-101514263957606139016386117675637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(681356549239831287957641777500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-523265243072927748768188573300637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 18 => (-181211375143048298126701277394206168430821359071193439658388825707437088429672998943353838011231351807621738:ℝ)+(1043961821477300091163134136250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-756712949290932479837939386144206168430821359071193439658388825707437088429672998943353838011231351807621738:ℝ)*t^2
 | 19 => (7177562049781299229518942634581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(11382713227551906841340416875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-322495901000766915368412440490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 20 => (-18155062897586495694398598179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(184963256760783109339990647500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225185349738870528031012515679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2
 | 21 => (-129634752557382428930404594238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(702882251270546093918295766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-495144754473151458854170096738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 22 => (-129634752557382428930404594238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(702882251270546093918295766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-495144754473151458854170096738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 23 => (30263386236490500389970260134581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(31437109515283046122636868125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-345581725187476116528863757990418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 24 => (-5859144408296967331251938179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(153132273909965651274606762500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-237481268228160056394159175679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2
 | 25 => (-262131494407415107942317229550637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(711245957764691844057531352500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-362648012623118779842257461425637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 26 => (-358788110527903904161457867050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(769698097986673912473143552500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-265991396502629983623116823925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 27 => (30723853603082603224857889509581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(118050570707884431093133718750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-346042192554068219363751387365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 28 => (-59187098102643275309499515490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(294025625254174215500475043125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256131240848342340829393982365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 29 => (-59187098102643275309499515490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(294025625254174215500475043125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256131240848342340829393982365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 30 => (-217608681651008985256186113615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(335072479038401365166957131875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-97709657299976630882707384240418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 31 => (9877070043707874514031817009581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(119899024351032354373478729375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-325195408994693490652925314865418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | 32 => (-56204035772618076370735903925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(616192565473083244659837951250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-568575471257915811413838787050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2
 | 33 => (-56322091303126665253023033615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(337739482325093216693595970000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-258996247647858950885870464240418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (22682976294431753079284825447081077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(-130639334473430152383501260625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-338001315245417369218178323302918922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (5132423527661239785328203572081077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(55033640276249090900449988750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-320450762478646855924221701427918922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A02AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-41594414998142907155922737899202757554962481846023970728554063889352505275100107087680347921494682218605176:ℝ)+(275620663553944744654871479375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-274872650546066726819067264774202757554962481846023970728554063889352505275100107087680347921494682218605176:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-31991169906809916790432755679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(211964580222589468402099842500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-211349242729647106934978358179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A02AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-180218988437712678860374734238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(746894421516063473357657491250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-444560518592821208924199956738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A02AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (26250306455309955399762243259581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(83323030651147102816922339375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-341568645406295571538655741115418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-17635411701273197857727655679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(183793340622481274482655567500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225705000935183825867683458179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A02AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-171599659265965610188334312050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(604455732105738588438390163750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-453179847764568277596240378925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-390019437422485323386174412050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(746299051993177024826821513750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234760069608048564398400278925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (20705002826293219569495200759581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(169285690960567402869135390000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-336023341777278835708388698615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-80549529825794209191125869865418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(318563793988410994016515939375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234768809125191406947767627990418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/128
  ·
    have bad := hs 11 (by decide) (by decide)
    change (1622727518712688938811220759581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(-154219279299397197756641758125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-316941066469698305077704718615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/64
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A02AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/32
      ·
        have bad := hs 13 (by decide) (by decide)
        change (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_13 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/16
        ·
          have bad := hs 14 (by decide) (by decide)
          change (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A02AngularRows.row_0_14 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/8
          ·
            have bad := hs 15 (by decide) (by decide)
            change (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A02AngularRows.row_0_15 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (1:ℝ)/4
            ·
              have bad := hs 16 (by decide) (by decide)
              change (-90523933972501256766487365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(165253248188195198013605053125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-315227815017013114882127010490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A02AngularRows.row_0_16 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (1:ℝ)/2
              ·
                have bad := hs 17 (by decide) (by decide)
                change (-101514263957606139016386117675637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(681356549239831287957641777500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-523265243072927748768188573300637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A02AngularRows.row_0_17 t (by linarith) (by linarith)
                linarith
              ·
                have bad := hs 18 (by decide) (by decide)
                change (-181211375143048298126701277394206168430821359071193439658388825707437088429672998943353838011231351807621738:ℝ)+(1043961821477300091163134136250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-756712949290932479837939386144206168430821359071193439658388825707437088429672998943353838011231351807621738:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A02AngularRows.row_0_18 t (by linarith) (by linarith)
                linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 19 (by decide) (by decide)
    change (7177562049781299229518942634581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(11382713227551906841340416875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-322495901000766915368412440490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_19 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 20 (by decide) (by decide)
      change (-18155062897586495694398598179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(184963256760783109339990647500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225185349738870528031012515679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A02AngularRows.row_0_20 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-129634752557382428930404594238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(702882251270546093918295766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-495144754473151458854170096738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 22 (by decide) (by decide)
        change (-129634752557382428930404594238137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(702882251270546093918295766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-495144754473151458854170096738137490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_22 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 23 (by decide) (by decide)
    change (30263386236490500389970260134581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(31437109515283046122636868125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-345581725187476116528863757990418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_23 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 24 (by decide) (by decide)
      change (-5859144408296967331251938179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(153132273909965651274606762500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-237481268228160056394159175679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A02AngularRows.row_0_24 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-262131494407415107942317229550637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(711245957764691844057531352500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-362648012623118779842257461425637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 26 (by decide) (by decide)
        change (-358788110527903904161457867050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(769698097986673912473143552500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-265991396502629983623116823925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_26 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 27 (by decide) (by decide)
    change (30723853603082603224857889509581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(118050570707884431093133718750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-346042192554068219363751387365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_27 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-59187098102643275309499515490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(294025625254174215500475043125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256131240848342340829393982365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A02AngularRows.row_0_28 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 29 (by decide) (by decide)
        change (-59187098102643275309499515490418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(294025625254174215500475043125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256131240848342340829393982365418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_29 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 30 (by decide) (by decide)
        change (-217608681651008985256186113615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(335072479038401365166957131875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-97709657299976630882707384240418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A02AngularRows.row_0_30 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 31 (by decide) (by decide)
    change (9877070043707874514031817009581077026512103485734669275474892685621583655021097559749485372327037769740589:ℝ)+(119899024351032354373478729375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-325195408994693490652925314865418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A02AngularRows.row_0_31 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 32 (by decide) (by decide)
      change (-56204035772618076370735903925637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)+(616192565473083244659837951250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-568575471257915811413838787050637490790459491485680144708746094273278198936903852068420868598486414928950148:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A02AngularRows.row_0_32 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 33 (by decide) (by decide)
      change (-56322091303126665253023033615418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)+(337739482325093216693595970000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-258996247647858950885870464240418922973487896514265330724525107314378416344978902440250514627672962230259411:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A02AngularRows.row_0_33 t (by linarith) (by linarith)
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
end Late768A02Charts
end

section
namespace Late768A02Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1506509:ℝ)+(-1620559:ℝ)*(-2531385:ℝ))+2*t*(-(-1094578:ℝ)*(-2531385:ℝ)+(-1620559:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(2323265:ℝ)+(-7090990:ℝ)*(-1619156:ℝ))+2*t*(-(3889167:ℝ)*(-1619156:ℝ)+(-7090990:ℝ)*(2323265:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(-880095:ℝ)+(8200497:ℝ)*(1836895:ℝ))+2*t*(-(484831:ℝ)*(1836895:ℝ)+(8200497:ℝ)*(-880095:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 1 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1506509:ℝ)+(-1620559:ℝ)*(-2531385:ℝ))+2*t*(-(-1094578:ℝ)*(-2531385:ℝ)+(-1620559:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(89255:ℝ)+(-7090990:ℝ)*(-2374877:ℝ))+2*t*(-(3889167:ℝ)*(-2374877:ℝ)+(-7090990:ℝ)*(89255:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(342930:ℝ)+(8200497:ℝ)*(1514090:ℝ))+2*t*(-(484831:ℝ)*(1514090:ℝ)+(8200497:ℝ)*(342930:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 2 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-1506509:ℝ)+(-3281451:ℝ)*(-2531385:ℝ))+2*t*(-(-197257:ℝ)*(-2531385:ℝ)+(-3281451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-1163425:ℝ)+(-7090990:ℝ)*(-2527714:ℝ))+2*t*(-(3889167:ℝ)*(-2527714:ℝ)+(-7090990:ℝ)*(-1163425:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+2*t*(-(484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 3 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-1506509:ℝ)+(-3281451:ℝ)*(-2531385:ℝ))+2*t*(-(-197257:ℝ)*(-2531385:ℝ)+(-3281451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((2794589:ℝ)*(-1506509:ℝ)+(-8711549:ℝ)*(-2531385:ℝ))+2*t*(-(2794589:ℝ)*(-2531385:ℝ)+(-8711549:ℝ)*(-1506509:ℝ))+(1+t^2)*((2794589:ℝ)*tx+(-8711549:ℝ)*ty)) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+2*t*(-(484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 4 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1198025:ℝ)+(-1288450:ℝ)*(1882341:ℝ))+2*t*(-(-2794589:ℝ)*(1882341:ℝ)+(-1288450:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-1506509:ℝ)+(-7090990:ℝ)*(-2531385:ℝ))+2*t*(-(3889167:ℝ)*(-2531385:ℝ)+(-7090990:ℝ)*(-1506509:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+2*t*(-(484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 5 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1882341:ℝ)+(-1620559:ℝ)*(-1198025:ℝ))+2*t*(-(-1094578:ℝ)*(-1198025:ℝ)+(-1620559:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(2531385:ℝ)+(-7090990:ℝ)*(-1506509:ℝ))+2*t*(-(3889167:ℝ)*(-1506509:ℝ)+(-7090990:ℝ)*(2531385:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+2*t*(-(484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 6 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-1882341:ℝ)+(-3281451:ℝ)*(-1198025:ℝ))+2*t*(-(-197257:ℝ)*(-1198025:ℝ)+(-3281451:ℝ)*(-1882341:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((2794589:ℝ)*(-1882341:ℝ)+(-8711549:ℝ)*(-1198025:ℝ))+2*t*(-(2794589:ℝ)*(-1198025:ℝ)+(-8711549:ℝ)*(-1882341:ℝ))+(1+t^2)*((2794589:ℝ)*tx+(-8711549:ℝ)*ty)) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+2*t*(-(484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 7 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-447488:ℝ)+(-1288450:ℝ)*(2467707:ℝ))+2*t*(-(-2794589:ℝ)*(2467707:ℝ)+(-1288450:ℝ)*(-447488:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-1882341:ℝ)+(-7090990:ℝ)*(-1198025:ℝ))+2*t*(-(3889167:ℝ)*(-1198025:ℝ)+(-7090990:ℝ)*(-1882341:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+2*t*(-(484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 8 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-447488:ℝ)+(-1288450:ℝ)*(2467707:ℝ))+2*t*(-(-2794589:ℝ)*(2467707:ℝ)+(-1288450:ℝ)*(-447488:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-1882341:ℝ)+(-7090990:ℝ)*(-1198025:ℝ))+2*t*(-(3889167:ℝ)*(-1198025:ℝ)+(-7090990:ℝ)*(-1882341:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2527714:ℝ)+(8200497:ℝ)*(-1163425:ℝ))+2*t*(-(484831:ℝ)*(-1163425:ℝ)+(8200497:ℝ)*(2527714:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 9 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-2467707:ℝ)+(-1620559:ℝ)*(-447488:ℝ))+2*t*(-(-1094578:ℝ)*(-447488:ℝ)+(-1620559:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(1198025:ℝ)+(-7090990:ℝ)*(-1882341:ℝ))+2*t*(-(3889167:ℝ)*(-1882341:ℝ)+(-7090990:ℝ)*(1198025:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+2*t*(-(484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 10 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-2323265:ℝ)+(-1620559:ℝ)*(1619156:ℝ))+2*t*(-(-1094578:ℝ)*(1619156:ℝ)+(-1620559:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(-447488:ℝ))+2*t*(-(3889167:ℝ)*(-447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+2*t*(-(484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 11 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1619156:ℝ)+(-1620559:ℝ)*(-2323265:ℝ))+2*t*(-(-1094578:ℝ)*(-2323265:ℝ)+(-1620559:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+2*t*(-(3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(447488:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(-2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+2*t*(-(484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(-2531385:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 12 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1619156:ℝ)+(-1620559:ℝ)*(-2323265:ℝ))+2*t*(-(-1094578:ℝ)*(-2323265:ℝ)+(-1620559:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+2*t*(-(3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(447488:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 13 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1619156:ℝ)+(-1620559:ℝ)*(-2323265:ℝ))+2*t*(-(-1094578:ℝ)*(-2323265:ℝ)+(-1620559:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+2*t*(-(3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(447488:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 14 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1619156:ℝ)+(-1620559:ℝ)*(-2323265:ℝ))+2*t*(-(-1094578:ℝ)*(-2323265:ℝ)+(-1620559:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+2*t*(-(3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(447488:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 15 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1619156:ℝ)+(-1620559:ℝ)*(-2323265:ℝ))+2*t*(-(-1094578:ℝ)*(-2323265:ℝ)+(-1620559:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+2*t*(-(3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(447488:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 16 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1619156:ℝ)+(-1620559:ℝ)*(-2323265:ℝ))+2*t*(-(-1094578:ℝ)*(-2323265:ℝ)+(-1620559:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+2*t*(-(3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(447488:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 17 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-2531385:ℝ)+(-1288450:ℝ)*(1506509:ℝ))+2*t*(-(-2794589:ℝ)*(1506509:ℝ)+(-1288450:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-1619156:ℝ)+(-7090990:ℝ)*(-2323265:ℝ))+2*t*(-(3889167:ℝ)*(-2323265:ℝ)+(-7090990:ℝ)*(-1619156:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 18 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-3889167:ℝ)*(-2531385:ℝ)+(-2909009:ℝ)*(1506509:ℝ))+2*t*(-(-3889167:ℝ)*(1506509:ℝ)+(-2909009:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3889167:ℝ)*tx+(-2909009:ℝ)*ty)) ≤ (7082110110478470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-1619156:ℝ)+(-7090990:ℝ)*(-2323265:ℝ))+2*t*(-(3889167:ℝ)*(-2323265:ℝ)+(-7090990:ℝ)*(-1619156:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 19 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1198025:ℝ)+(-1620559:ℝ)*(-1882341:ℝ))+2*t*(-(-1094578:ℝ)*(-1882341:ℝ)+(-1620559:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(342930:ℝ)+(-7090990:ℝ)*(-1514090:ℝ))+2*t*(-(3889167:ℝ)*(-1514090:ℝ)+(-7090990:ℝ)*(342930:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(89255:ℝ)+(8200497:ℝ)*(2374877:ℝ))+2*t*(-(484831:ℝ)*(2374877:ℝ)+(8200497:ℝ)*(89255:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 20 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-1198025:ℝ)+(-3281451:ℝ)*(-1882341:ℝ))+2*t*(-(-197257:ℝ)*(-1882341:ℝ)+(-3281451:ℝ)*(-1198025:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((2794589:ℝ)*(-1198025:ℝ)+(-8711549:ℝ)*(-1882341:ℝ))+2*t*(-(2794589:ℝ)*(-1882341:ℝ)+(-8711549:ℝ)*(-1198025:ℝ))+(1+t^2)*((2794589:ℝ)*tx+(-8711549:ℝ)*ty)) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+2*t*(-(484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 21 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1506509:ℝ)+(-1288450:ℝ)*(2531385:ℝ))+2*t*(-(-2794589:ℝ)*(2531385:ℝ)+(-1288450:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-1198025:ℝ)+(-7090990:ℝ)*(-1882341:ℝ))+2*t*(-(3889167:ℝ)*(-1882341:ℝ)+(-7090990:ℝ)*(-1198025:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+2*t*(-(484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 22 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1506509:ℝ)+(-1288450:ℝ)*(2531385:ℝ))+2*t*(-(-2794589:ℝ)*(2531385:ℝ)+(-1288450:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-1198025:ℝ)+(-7090990:ℝ)*(-1882341:ℝ))+2*t*(-(3889167:ℝ)*(-1882341:ℝ)+(-7090990:ℝ)*(-1198025:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+2*t*(-(484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 23 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-2531385:ℝ)+(-1620559:ℝ)*(-1506509:ℝ))+2*t*(-(-1094578:ℝ)*(-1506509:ℝ)+(-1620559:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(1882341:ℝ)+(-7090990:ℝ)*(-1198025:ℝ))+2*t*(-(3889167:ℝ)*(-1198025:ℝ)+(-7090990:ℝ)*(1882341:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+2*t*(-(484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 24 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-2531385:ℝ)+(-3281451:ℝ)*(-1506509:ℝ))+2*t*(-(-197257:ℝ)*(-1506509:ℝ)+(-3281451:ℝ)*(-2531385:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((2794589:ℝ)*(-2531385:ℝ)+(-8711549:ℝ)*(-1506509:ℝ))+2*t*(-(2794589:ℝ)*(-1506509:ℝ)+(-8711549:ℝ)*(-2531385:ℝ))+(1+t^2)*((2794589:ℝ)*tx+(-8711549:ℝ)*ty)) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+2*t*(-(484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 25 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1619156:ℝ)+(-1288450:ℝ)*(2323265:ℝ))+2*t*(-(-2794589:ℝ)*(2323265:ℝ)+(-1288450:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-2531385:ℝ)+(-7090990:ℝ)*(-1506509:ℝ))+2*t*(-(3889167:ℝ)*(-1506509:ℝ)+(-7090990:ℝ)*(-2531385:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1514090:ℝ)+(8200497:ℝ)*(342930:ℝ))+2*t*(-(484831:ℝ)*(342930:ℝ)+(8200497:ℝ)*(1514090:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 26 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1619156:ℝ)+(-1288450:ℝ)*(2323265:ℝ))+2*t*(-(-2794589:ℝ)*(2323265:ℝ)+(-1288450:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-2531385:ℝ)+(-7090990:ℝ)*(-1506509:ℝ))+2*t*(-(3889167:ℝ)*(-1506509:ℝ)+(-7090990:ℝ)*(-2531385:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(-1198025:ℝ))+2*t*(-(484831:ℝ)*(-1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 27 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-2323265:ℝ)+(-1620559:ℝ)*(-1619156:ℝ))+2*t*(-(-1094578:ℝ)*(-1619156:ℝ)+(-1620559:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(1506509:ℝ)+(-7090990:ℝ)*(-2531385:ℝ))+2*t*(-(3889167:ℝ)*(-2531385:ℝ)+(-7090990:ℝ)*(1506509:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+2*t*(-(484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 28 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-2467707:ℝ)+(-1620559:ℝ)*(447488:ℝ))+2*t*(-(-1094578:ℝ)*(447488:ℝ)+(-1620559:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-2323265:ℝ)+(-7090990:ℝ)*(-1619156:ℝ))+2*t*(-(3889167:ℝ)*(-1619156:ℝ)+(-7090990:ℝ)*(-2323265:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+2*t*(-(484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 29 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-2467707:ℝ)+(-1620559:ℝ)*(447488:ℝ))+2*t*(-(-1094578:ℝ)*(447488:ℝ)+(-1620559:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-2323265:ℝ)+(-7090990:ℝ)*(-1619156:ℝ))+2*t*(-(3889167:ℝ)*(-1619156:ℝ)+(-7090990:ℝ)*(-2323265:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+2*t*(-(484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 30 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-2467707:ℝ)+(-1620559:ℝ)*(447488:ℝ))+2*t*(-(-1094578:ℝ)*(447488:ℝ)+(-1620559:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-2323265:ℝ)+(-7090990:ℝ)*(-1619156:ℝ))+2*t*(-(3889167:ℝ)*(-1619156:ℝ)+(-7090990:ℝ)*(-2323265:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(-2531385:ℝ))+2*t*(-(484831:ℝ)*(-2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 31 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-447488:ℝ)+(-1620559:ℝ)*(-2467707:ℝ))+2*t*(-(-1094578:ℝ)*(-2467707:ℝ)+(-1620559:ℝ)*(-447488:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(1619156:ℝ)+(-7090990:ℝ)*(-2323265:ℝ))+2*t*(-(3889167:ℝ)*(-2323265:ℝ)+(-7090990:ℝ)*(1619156:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+2*t*(-(484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 32 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1882341:ℝ)+(-1288450:ℝ)*(1198025:ℝ))+2*t*(-(-2794589:ℝ)*(1198025:ℝ)+(-1288450:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+2*t*(-(3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(-447488:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+2*t*(-(484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 33 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1094578:ℝ)*(-1882341:ℝ)+(-1620559:ℝ)*(1198025:ℝ))+2*t*(-(-1094578:ℝ)*(1198025:ℝ)+(-1620559:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1094578:ℝ)*tx+(-1620559:ℝ)*ty)) ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3889167:ℝ)*(-447488:ℝ)+(-7090990:ℝ)*(-2467707:ℝ))+2*t*(-(3889167:ℝ)*(-2467707:ℝ)+(-7090990:ℝ)*(-447488:ℝ))+(1+t^2)*((3889167:ℝ)*tx+(-7090990:ℝ)*ty)) ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+2*t*(-(484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A02Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A02Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A02Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (26656266948:ℝ) (14160858355747:ℝ) (-197257:ℝ) (-3281451:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1163425:ℝ) (-2527714:ℝ) (2467707:ℝ) (447488:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A02Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27140647723952:ℝ) (26656266948:ℝ) (10888720889732:ℝ) (-197257:ℝ) (-3281451:ℝ) (2794589:ℝ) (-8711549:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A02Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A02Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A02Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27140647723952:ℝ) (26656266948:ℝ) (10888720889732:ℝ) (-197257:ℝ) (-3281451:ℝ) (2794589:ℝ) (-8711549:ℝ) (484831:ℝ) (8200497:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A02Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A02Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A02Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A02Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A02Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (-2531385:ℝ) (1506509:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A02Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A02Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A02Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A02Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A02Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A02Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A02Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (30482724573520:ℝ) (38891666110833:ℝ) (-3889167:ℝ) (-2909009:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (7082110110478470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A02Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A02Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27140647723952:ℝ) (26656266948:ℝ) (10888720889732:ℝ) (-197257:ℝ) (-3281451:ℝ) (2794589:ℝ) (-8711549:ℝ) (484831:ℝ) (8200497:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A02Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A02Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A02Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A02Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27140647723952:ℝ) (26656266948:ℝ) (10888720889732:ℝ) (-197257:ℝ) (-3281451:ℝ) (2794589:ℝ) (-8711549:ℝ) (484831:ℝ) (8200497:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A02Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A02Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A02Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A02Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_29 (t tx ty : ℝ) (h : support_0 29 t tx ty) : Late768A02Charts.poly_0 29 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_30 (t tx ty : ℝ) (h : support_0 30 t tx ty) : Late768A02Charts.poly_0 30 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_31 (t tx ty : ℝ) (h : support_0 31 t tx ty) : Late768A02Charts.poly_0 31 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_32 (t tx ty : ℝ) (h : support_0 32 t tx ty) : Late768A02Charts.poly_0 32 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (22292338208783:ℝ) (24827399874260:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_33 (t tx ty : ℝ) (h : support_0 33 t tx ty) : Late768A02Charts.poly_0 33 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35331034088689:ℝ) (8190386364737:ℝ) (14064266236573:ℝ) (-1094578:ℝ) (-1620559:ℝ) (3889167:ℝ) (-7090990:ℝ) (484831:ℝ) (8200497:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A02Charts.poly_0]
  norm_num at q ⊢
  nlinarith
#print axioms row_0_0
end Late768A02Raw
end

section
namespace Late768A02CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2794589:ℝ)*x+(-1288450:ℝ)*y ≤ (4397304694493783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_1 (x y : ℝ) : Prop := (-3889167:ℝ)*x+(-2909009:ℝ)*y ≤ (7082110110478470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_2 (x y : ℝ) : Prop := (-1094578:ℝ)*x+(-1620559:ℝ)*y ≤ (2715564797978470760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_3 (x y : ℝ) : Prop := (-197257:ℝ)*x+(-3281451:ℝ)*y ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_4 (x y : ℝ) : Prop := (2794589:ℝ)*x+(-8711549:ℝ)*y ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_5 (x y : ℝ) : Prop := (3889167:ℝ)*x+(-7090990:ℝ)*y ≤ (6137766641370970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_6 (x y : ℝ) : Prop := (484831:ℝ)*x+(8200497:ℝ)*y ≤ (813748589946908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap (j : Nat) (x y : ℝ) : Prop :=
 match j with
 | 0 => cap_0 x y
 | 1 => cap_1 x y
 | 2 => cap_2 x y
 | 3 => cap_3 x y
 | 4 => cap_4 x y
 | 5 => cap_5 x y
 | 6 => cap_6 x y
 | _ => True
def xx (h k i : Nat) (t tx : ℝ) : ℝ := let p := coord h k i; ((1-t^2)*(p.1:ℝ)-2*t*(p.2:ℝ))/(1+t^2)+tx
def yy (h k i : Nat) (t ty : ℝ) : ℝ := let p := coord h k i; (2*t*(p.1:ℝ)+(1-t^2)*(p.2:ℝ))/(1+t^2)+ty
def caps (ids : List Nat) (h k : Nat) (t tx ty : ℝ) : Prop := ∀ c ∈ ids, ∀ i : Fin 10, cap c (xx h k i t tx) (yy h k i t ty)
def ids_0 : List Nat := [0, 1, 2, 3, 4, 5, 6]
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A02Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A02Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A02Raw.support_0 2 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A02Raw.support_0 3 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A02Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A02Raw.support_0 5 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A02Raw.support_0 6 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A02Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A02Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A02Raw.support_0 9 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A02Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A02Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A02Raw.support_0 12 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A02Raw.support_0 13 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A02Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A02Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A02Raw.support_0 16 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A02Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A02Raw.support_0 18 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A02Raw.support_0 19 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A02Raw.support_0 20 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A02Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A02Raw.support_0 22 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A02Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A02Raw.support_0 24 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A02Raw.support_0 25 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A02Raw.support_0 26 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A02Raw.support_0 27 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A02Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_29 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A02Raw.support_0 29 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_30 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A02Raw.support_0 30 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_31 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A02Raw.support_0 31 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_32 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A02Raw.support_0 32 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
theorem row_0_33 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A02Raw.support_0 33 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A02Raw.support_0]
  repeat' constructor
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
  · apply raw_support_of_geometric
    · norm_num
    · have aux := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 312500000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num)
      norm_num at aux
      simp only [div_eq_mul_inv] at aux ⊢
      nlinarith [aux]
end
end Late768A02CapRows
end

section
namespace Late768A02Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A02CapRows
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
end Late768A02Position
end

section
namespace Late768A02Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A02CapRows Late768A02Position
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
end Late768A02Container

end

section
namespace Late768A02Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A02Charts.hand_0 j = hand → Late768A02Charts.quarter_0 j = quarter → Late768A02Raw.support_0 j t tx ty) : False := by
  apply Late768A02Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 34 := by
    by_contra hn
    have hout : Late768A02Charts.hand_0 j = 99 := by
      unfold Late768A02Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A02Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A02Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A02Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A02Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A02Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A02Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A02Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A02Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A02Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A02Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A02Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A02Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A02Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A02Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A02Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A02Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A02Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A02Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A02Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A02Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A02Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A02Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A02Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A02Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A02Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A02Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A02Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A02Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A02Raw.row_0_28 t tx ty (hs 28 hj hk)
  case «29» => exact Late768A02Raw.row_0_29 t tx ty (hs 29 hj hk)
  case «30» => exact Late768A02Raw.row_0_30 t tx ty (hs 30 hj hk)
  case «31» => exact Late768A02Raw.row_0_31 t tx ty (hs 31 hj hk)
  case «32» => exact Late768A02Raw.row_0_32 t tx ty (hs 32 hj hk)
  case «33» => exact Late768A02Raw.row_0_33 t tx ty (hs 33 hj hk)
end Late768A02Terminal
end

section
namespace Late768A02Exclusion
open FifthStrict FifthStrict.CircleChart Late768A02CapRows Late768A02Container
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
  apply Late768A02Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A02Charts.hand_0 j) (Late768A02Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 34 := by
    by_contra hn
    have hout : Late768A02Charts.hand_0 j = 99 := by
      unfold Late768A02Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «29» => exact row_0_29 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «30» => exact row_0_30 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «31» => exact row_0_31 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «32» => exact row_0_32 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
  case «33» => exact row_0_33 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A02Charts.hand_0,Late768A02Charts.quarter_0] using hrow)
end Late768A02Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A02CapRows Late768A02Container
open scoped ENNReal
namespace FifthLate768A02
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A02Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  unfold FifthLate768A02Caps.budget
  linarith
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FifthLate768A02Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A02Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A02Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A02Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A02Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A02Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A02Caps.cap_6 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A02
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A02
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A02Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A02
end
