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
namespace FifthLate768A06
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30631, 2, 0], SHA256 24715681bbe2a4df0eed6be4cca25df4ccabaebf378c54da8058082761ba6adb
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-58731664512219/281474976710656), (-3709467019361965/18014398509481984), (-14150845645270059/36028797018963968), (-28097421321826391/72057594037927936)⟩, ⟨(1202925968744315/18014398509481984), (1241787184026357/18014398509481984), (437418730974971/18014398509481984), (2017688855804887/72057594037927936)⟩, ⟨(-7789514207219253/18014398509481984), (-30994800973600033/72057594037927936), (970035183072539/18014398509481984), (2071823687444405/36028797018963968)⟩, ⟨(-28799754173386709/72057594037927936), (-28464579360877847/72057594037927936), (3647421759421075/72057594037927936), (3823325571553863/72057594037927936)⟩, ⟨(-27073821019868455/72057594037927936), (-26744537692548921/72057594037927936), (-20306714024981995/72057594037927936), (-10068569161787167/36028797018963968)⟩, ⟨(-774796846292433/18014398509481984), (-2764697718211263/72057594037927936), (-21213809819521/70368744177664), (-5389631827935057/18014398509481984)⟩, ⟨(1440080514067353/72057594037927936), (1768689240913421/72057594037927936), (1855649843281633/72057594037927936), (1018357394693809/36028797018963968)⟩, ⟨(-4362873317094793/9007199254740992), (-34608147640313453/72057594037927936), (-170640323602747/4503599627370496), (-2603029816004455/72057594037927936)⟩, ⟨(1528849213394191/4503599627370496), (24770432754930775/72057594037927936), (-3113233960873977/36028797018963968), (-6113620584777339/72057594037927936)⟩, ⟨(28062347310244169/72057594037927936), (7089296551672265/18014398509481984), (271265595053411/36028797018963968), (669746551746319/72057594037927936)⟩, ⟨(-31316233085000059/72057594037927936), (-7751846936094085/18014398509481984), (2026560979439853/36028797018963968), (4165969295850321/72057594037927936)⟩]
def points : Fin 7 → PQ := ![((-1/2), (0)), ((-74231/200000), (-2794589/10000000)), ((-517877/2500000), (-77821/200000)), ((-430099/10000000), (-1495923/5000000)), ((4999999/10000000), (0)), ((3894433/10000000), (75291/10000000)), ((-269129/625000), (280061/5000000))]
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
end FifthLate768A06
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A06
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71067360526655314,71331897332953441),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13768465309176073,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8983794948197473),(-3417015353110497,-3128784976958787),(-1030890002543833,-1029608623353800)]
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
end FifthLate768A06
end

section
open FifthStrict FifthStrict.Inner FifthLate768A06 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A06Caps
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
theorem core0_val2 : core0 2 = (⟨(-517877/2500000),(-77821/200000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-517877/2500000),(-77821/200000)) by decide +kernel]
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
end FifthLate768A06Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A06 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A06Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A06Cap00_u_eq : (core0 0-core0 1) = plane ((-25769/200000),(2794589/10000000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A06Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A06Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A06Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (2794589/20000000) := by
  rw [Late768A06Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A06Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (2794589/20000000) := by
  rw [Late768A06Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A06Cap00_scale (x : ℂ) : (-2794589:ℝ)*(10000000*x.re)+(-1288450:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A06Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A06Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A06Cap00_cond : FanConditions Late768A06Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A06Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A06Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A06Cap00_area_val : shoelace Late768A06Cap00_chain = (47791711765419/200000000000000) := by
  norm_num [shoelace,Late768A06Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A06Cap00_in_half : ∀ p ∈ Late768A06Cap00_chain, cross (core0 0-core0 1) p ≤ (2794589/20000000) := by
  intro p hp; simp only [Late768A06Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A06Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2794589:ℝ)*(10000000*x.re)+(-1288450:ℝ)*(10000000*x.im) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A06Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A06Cap00_chain at hp
    simp only [Late768A06Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A06Cap00_chain Late768A06Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A06Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A06Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap00_chain])
  have g := CapGeometry.straight_cap Late768A06Cap00_dir Late768A06Cap00_base_a Late768A06Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A06Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47791711765419/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A06Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A06Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A06 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A06Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A06Cap01_u_eq : (core0 0-core0 2) = plane ((-732123/2500000),(77821/200000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A06Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A06Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A06Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (77821/400000) := by
  rw [Late768A06Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A06Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (77821/400000) := by
  rw [Late768A06Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A06Cap01_scale (x : ℂ) : (-3891050:ℝ)*(10000000*x.re)+(-2928492:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A06Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A06Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0]
private theorem Late768A06Cap01_cond : FanConditions Late768A06Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A06Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A06Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A06Cap01_area_val : shoelace Late768A06Cap01_chain = (44621203608131/200000000000000) := by
  norm_num [shoelace,Late768A06Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A06Cap01_in_half : ∀ p ∈ Late768A06Cap01_chain, cross (core0 0-core0 2) p ≤ (77821/400000) := by
  intro p hp; simp only [Late768A06Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A06Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3891050:ℝ)*(10000000*x.re)+(-2928492:ℝ)*(10000000*x.im) ≤ (7100578864239408260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A06Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A06Cap01_chain at hp
    simp only [Late768A06Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A06Cap01_chain Late768A06Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A06Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A06Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap01_chain])
  have g := CapGeometry.straight_cap Late768A06Cap01_dir Late768A06Cap01_base_a Late768A06Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A06Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((44621203608131/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A06Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A06Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A06 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A06Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A06Cap02_u_eq : (core0 1-core0 2) = plane ((-820021/5000000),(1096461/10000000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A06Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A06Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A06Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (1081601644661/12500000000000) := by
  rw [Late768A06Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A06Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (1081601644661/12500000000000) := by
  rw [Late768A06Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A06Cap02_scale (x : ℂ) : (-1096461:ℝ)*(10000000*x.re)+(-1640042:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A06Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A06Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A06Cap02_cond : FanConditions Late768A06Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A06Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A06Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A06Cap02_area_val : shoelace Late768A06Cap02_chain = (47791711765419/200000000000000) := by
  norm_num [shoelace,Late768A06Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A06Cap02_in_half : ∀ p ∈ Late768A06Cap02_chain, cross (core0 1-core0 2) p ≤ (1081601644661/12500000000000) := by
  intro p hp; simp only [Late768A06Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A06Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1096461:ℝ)*(10000000*x.re)+(-1640042:ℝ)*(10000000*x.im) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A06Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A06Cap02_chain at hp
    simp only [Late768A06Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A06Cap02_chain Late768A06Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A06Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A06Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap02_chain])
  have g := CapGeometry.straight_cap Late768A06Cap02_dir Late768A06Cap02_base_a Late768A06Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A06Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47791711765419/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A06Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A06Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A06 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A06Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A06Cap03_u_eq : (core0 1-core0 3) = plane ((-3281451/10000000),(197257/10000000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A06Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A06Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A06Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (9902436086989/100000000000000) := by
  rw [Late768A06Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A06Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (9902436086989/100000000000000) := by
  rw [Late768A06Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A06Cap03_scale (x : ℂ) : (-197257:ℝ)*(10000000*x.re)+(-3281451:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A06Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A06Cap03_chain := [core0 3,core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A06Cap03_cond : FanConditions Late768A06Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A06Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A06Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A06Cap03_area_val : shoelace Late768A06Cap03_chain = (22258619242651/100000000000000) := by
  norm_num [shoelace,Late768A06Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A06Cap03_in_half : ∀ p ∈ Late768A06Cap03_chain, cross (core0 1-core0 3) p ≤ (9902436086989/100000000000000) := by
  intro p hp; simp only [Late768A06Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A06Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-197257:ℝ)*(10000000*x.re)+(-3281451:ℝ)*(10000000*x.im) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A06Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A06Cap03_chain at hp
    simp only [Late768A06Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A06Cap03_chain Late768A06Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A06Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A06Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap03_chain])
  have g := CapGeometry.straight_cap Late768A06Cap03_dir Late768A06Cap03_base_a Late768A06Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A06Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((22258619242651/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A06Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A06Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A06 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A06Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A06Cap04_u_eq : (core0 1-core0 4) = plane ((-8711549/10000000),(-2794589/10000000)) := by
  rw [core0_val1,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A06Cap04_dir : (core0 1-core0 4) ≠ 0 := by
  rw [Late768A06Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A06Cap04_base_a : cross (core0 1-core0 4) (core0 4) = (13972942205411/100000000000000) := by
  rw [Late768A06Cap04_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A06Cap04_base_b : cross (core0 1-core0 4) (core0 1) = (13972942205411/100000000000000) := by
  rw [Late768A06Cap04_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A06Cap04_scale (x : ℂ) : (2794589:ℝ)*(10000000*x.re)+(-8711549:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 4) x := by
  rw [Late768A06Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A06Cap04_chain := [core0 4,core0 5,core0 6,core0 0,core0 1]
private theorem Late768A06Cap04_cond : FanConditions Late768A06Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [Late768A06Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [Late768A06Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A06Cap04_area_val : shoelace Late768A06Cap04_chain = (3362851759557/20000000000000) := by
  norm_num [shoelace,Late768A06Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A06Cap04_in_half : ∀ p ∈ Late768A06Cap04_chain, cross (core0 1-core0 4) p ≤ (13972942205411/100000000000000) := by
  intro p hp; simp only [Late768A06Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [Late768A06Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (2794589:ℝ)*(10000000*x.re)+(-8711549:ℝ)*(10000000*x.im) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A06Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A06Cap04_chain at hp
    simp only [Late768A06Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A06Cap04_chain Late768A06Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A06Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A06Cap04_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap04_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap04_chain])
  have g := CapGeometry.straight_cap Late768A06Cap04_dir Late768A06Cap04_base_a Late768A06Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A06Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((3362851759557/20000000000000):ℝ)) flo budget_pos upper
  rw [Late768A06Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A06Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A06 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A06Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A06Cap05_u_eq : (core0 2-core0 4) = plane ((-7071507/10000000),(-77821/200000)) := by
  rw [core0_val2,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A06Cap05_dir : (core0 2-core0 4) ≠ 0 := by
  rw [Late768A06Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A06Cap05_base_a : cross (core0 2-core0 4) (core0 4) = (389104922179/2000000000000) := by
  rw [Late768A06Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A06Cap05_base_b : cross (core0 2-core0 4) (core0 2) = (389104922179/2000000000000) := by
  rw [Late768A06Cap05_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A06Cap05_scale (x : ℂ) : (3891050:ℝ)*(10000000*x.re)+(-7071507:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 4) x := by
  rw [Late768A06Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A06Cap05_chain := [core0 4,core0 5,core0 6,core0 0,core0 1,core0 2]
private theorem Late768A06Cap05_cond : FanConditions Late768A06Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A06Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A06Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A06Cap05_area_val : shoelace Late768A06Cap05_chain = (47763634656397/200000000000000) := by
  norm_num [shoelace,Late768A06Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A06Cap05_in_half : ∀ p ∈ Late768A06Cap05_chain, cross (core0 2-core0 4) p ≤ (389104922179/2000000000000) := by
  intro p hp; simp only [Late768A06Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A06Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3891050:ℝ)*(10000000*x.re)+(-7071507:ℝ)*(10000000*x.im) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A06Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A06Cap05_chain at hp
    simp only [Late768A06Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A06Cap05_chain Late768A06Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A06Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A06Cap05_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap05_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap05_chain])
  have g := CapGeometry.straight_cap Late768A06Cap05_dir Late768A06Cap05_base_a Late768A06Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A06Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47763634656397/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A06Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A06Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A06 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A06Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A06Cap06_u_eq : (core0 5-core0 6) = plane ((8200497/10000000),(-484831/10000000)) := by
  rw [core0_val5,core0_val6]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A06Cap06_dir : (core0 5-core0 6) ≠ 0 := by
  rw [Late768A06Cap06_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A06Cap06_base_a : cross (core0 5-core0 6) (core0 6) = (50111309309/2000000000000) := by
  rw [Late768A06Cap06_u_eq,core0_val6]; norm_num [plane,cross]
private theorem Late768A06Cap06_base_b : cross (core0 5-core0 6) (core0 5) = (50111309309/2000000000000) := by
  rw [Late768A06Cap06_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A06Cap06_scale (x : ℂ) : (484831:ℝ)*(10000000*x.re)+(8200497:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 5-core0 6) x := by
  rw [Late768A06Cap06_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A06Cap06_chain := [core0 6,core0 0,core0 1,core0 2,core0 3,core0 4,core0 5]
private theorem Late768A06Cap06_cond : FanConditions Late768A06Cap06_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A06Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A06Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,cross]
private theorem Late768A06Cap06_area_val : shoelace Late768A06Cap06_chain = (47791711765419/200000000000000) := by
  norm_num [shoelace,Late768A06Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,Finset.sum_range_succ,cross]
private theorem Late768A06Cap06_in_half : ∀ p ∈ Late768A06Cap06_chain, cross (core0 5-core0 6) p ≤ (50111309309/2000000000000) := by
  intro p hp; simp only [Late768A06Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A06Cap06_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6,plane,cross]

theorem cap_6 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (484831:ℝ)*(10000000*x.re)+(8200497:ℝ)*(10000000*x.im) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A06Cap06_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A06Cap06_chain at hp
    simp only [Late768A06Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A06Cap06_chain Late768A06Cap06_cond (convex_convexHull ℝ {x | x ∈ Late768A06Cap06_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A06Cap06_area_val] at flo
  have memA : core0 6 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap06_chain])
  have memB : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A06Cap06_chain])
  have g := CapGeometry.straight_cap Late768A06Cap06_dir Late768A06Cap06_base_a Late768A06Cap06_base_b (CapGeometry.support_of_vertices _ _ Late768A06Cap06_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47791711765419/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A06Cap06_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_6
end FifthLate768A06Caps
end

section
namespace Late768A06OuterData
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
-- source cell 270, route 8951-0-8, SHA256 24715681bbe2a4df0eed6be4cca25df4ccabaebf378c54da8058082761ba6adb, outer precision 32
def data_0_0 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-197257, -3281451, 3891050, -7071507, 484831, 8200497, -1506509, -2531385, -1163425, -2527714, 2467707, 447488, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-197257, -3281451, 2794589, -8711549, 484831, 8200497, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-197257, -3281451, 2794589, -8711549, 484831, 8200497, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-3891050, -2928492, 3891050, -7071507, 484831, 8200497, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 7100578864239408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-197257, -3281451, 2794589, -8711549, 484831, 8200497, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 8⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-197257, -3281451, 2794589, -8711549, 484831, 8200497, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589, 8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 6, 8⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 7, 8⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-2794589, -1288450, 3891050, -7071507, 484831, 8200497, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1096461, -1640042, 3891050, -7071507, 484831, 8200497, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589, 6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589, 813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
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
end Late768A06OuterData
end

section
namespace FifthLate768A06AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (22966925441525102932900399362236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(-130247268062489027314376321250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-339476641993043231498791346262763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (22966925441525102932900399362236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (-130247268062489027314376321250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-339476641993043231498791346262763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (5316164778851157334589379049736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(55731453404075666701516216250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-321825881330369285900480325950263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (5316164778851157334589379049736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (55731453404075666701516216250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-321825881330369285900480325950263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-41591090568757851225265823415992461910672146883182442878992877374180077074380520492696774499824030942889796:ℝ)+(275666244774414570436188710625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-274907813399913666367937646540992461910672146883182442878992877374180077074380520492696774499824030942889796:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-41591090568757851225265823415992461910672146883182442878992877374180077074380520492696774499824030942889796:ℝ) (275666244774414570436188710625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-274907813399913666367937646540992461910672146883182442878992877374180077074380520492696774499824030942889796:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-31983221773120236167745048179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(211964580222589468402099842500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-211341294595957426312290650679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-31983221773120236167745048179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (211964580222589468402099842500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-211341294595957426312290650679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-180171870052683421701510143559541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(745926492511937222462123928125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-443631977190348312300305630434541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-180171870052683421701510143559541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (745926492511937222462123928125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-443631977190348312300305630434541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (26373705929577099345945532487236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(84849648170135147834996301875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-342883422481095227911836479387763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (26373705929577099345945532487236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (84849648170135147834996301875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-342883422481095227911836479387763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-17627463567583517235039948179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(183793340622481274482655567500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225697052801494145244995750679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-17627463567583517235039948179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (183793340622481274482655567500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-225697052801494145244995750679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-171625217417598953996205883247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(603609119876550201848467564375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-452178629825432780005609890747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-171625217417598953996205883247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (603609119876550201848467564375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-452178629825432780005609890747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-389587340831297915535170738247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(745155235597626886253687606875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234216506411733818466645035747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-389587340831297915535170738247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (745155235597626886253687606875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-234216506411733818466645035747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (20684689358721757416549540299736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(170968114570854579790765183125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-337194405910239885982440487200263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (20684689358721757416549540299736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (170968114570854579790765183125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-337194405910239885982440487200263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-81015901820570287857723751887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(319974399923196522956507276875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-235493814730947840708167195012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-81015901820570287857723751887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (319974399923196522956507276875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-235493814730947840708167195012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (10459475207925468894998112236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(166604004752163633787392495625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-316520176026726054034785945012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (10459475207925468894998112236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (166604004752163633787392495625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-316520176026726054034785945012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-101527928821988078239721362622041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(680522986855107920888604780625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-522275918421043655762094411372041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-101527928821988078239721362622041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (680522986855107920888604780625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-522275918421043655762094411372041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-181984158372785703889436168458663891261921191540936397630307466302700245640268794867593529848823410513019735:ℝ)+(1044897212212080578969665316250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-756207102991585470758142645958663891261921191540936397630307466302700245640268794867593529848823410513019735:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-181984158372785703889436168458663891261921191540936397630307466302700245640268794867593529848823410513019735:ℝ) (1044897212212080578969665316250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-756207102991585470758142645958663891261921191540936397630307466302700245640268794867593529848823410513019735:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (7400803877656857267145306862236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(11862699934240863880431018125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-323910520429174985833036253762763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (7400803877656857267145306862236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (11862699934240863880431018125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-323910520429174985833036253762763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-18147114763896815071710890679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(184963256760783109339990647500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225177401605180847408324808179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-18147114763896815071710890679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (184963256760783109339990647500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-225177401605180847408324808179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-129650505687966067544154552934541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(702046299792574424122218291875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-494153341555065666457661221059541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-129650505687966067544154552934541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (702046299792574424122218291875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-494153341555065666457661221059541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-129650505687966067544154552934541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(702046299792574424122218291875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-494153341555065666457661221059541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-129650505687966067544154552934541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (702046299792574424122218291875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-494153341555065666457661221059541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (30486003370173899865159553112236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(32749278536825746322350478125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-346995719921692028431050500012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (30486003370173899865159553112236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (32749278536825746322350478125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-346995719921692028431050500012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-5851196274607286708564230679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(153132273909965651274606762500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-237473320094470375771471468179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-5851196274607286708564230679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (153132273909965651274606762500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-237473320094470375771471468179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-261936122687266850442248369184541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(710232195765129793168621456250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-361867724555764883559567404809541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-261936122687266850442248369184541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (710232195765129793168621456250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-361867724555764883559567404809541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-358390214296624391228229819809541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(768561861276138370847209766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-265413632946407342773585954184541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-358390214296624391228229819809541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (768561861276138370847209766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-265413632946407342773585954184541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (30814692676382528415752282174736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(119556657627165409679514125625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-347324409227900656981643229075263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (30814692676382528415752282174736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (119556657627165409679514125625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-347324409227900656981643229075263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-59556841798434850589245970012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(295386598245378002521229085625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256952874753083277976644976887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-59556841798434850589245970012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (295386598245378002521229085625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-256952874753083277976644976887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-59556841798434850589245970012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(295386598245378002521229085625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256952874753083277976644976887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-59556841798434850589245970012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (295386598245378002521229085625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-256952874753083277976644976887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-218776497538070499835932246887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(336640231635076738192484246875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-97733219013447628729958700012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-218776497538070499835932246887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (336640231635076738192484246875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-97733219013447628729958700012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (10065257541779304813296649987236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(121043278524622871105973546875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-326574974093297433379187596887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (10065257541779304813296649987236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ) (121043278524622871105973546875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-326574974093297433379187596887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-56270829252185467470513485747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(615506291676623138626383138125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-567533017990846266531302288247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-56270829252185467470513485747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (615506291676623138626383138125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-567533017990846266531302288247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-56931243856839887640841827200263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(339529490822829897077750513125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-259578472694678240925049119700263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-56931243856839887640841827200263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (339529490822829897077750513125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-259578472694678240925049119700263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A06AngularRows
end

section
namespace Late768A06Charts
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
 | 0 => (22966925441525102932900399362236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(-130247268062489027314376321250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-339476641993043231498791346262763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 1 => (5316164778851157334589379049736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(55731453404075666701516216250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-321825881330369285900480325950263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 2 => (-41591090568757851225265823415992461910672146883182442878992877374180077074380520492696774499824030942889796:ℝ)+(275666244774414570436188710625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-274907813399913666367937646540992461910672146883182442878992877374180077074380520492696774499824030942889796:ℝ)*t^2
 | 3 => (-31983221773120236167745048179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(211964580222589468402099842500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-211341294595957426312290650679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2
 | 4 => (-180171870052683421701510143559541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(745926492511937222462123928125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-443631977190348312300305630434541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 5 => (26373705929577099345945532487236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(84849648170135147834996301875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-342883422481095227911836479387763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 6 => (-17627463567583517235039948179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(183793340622481274482655567500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225697052801494145244995750679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2
 | 7 => (-171625217417598953996205883247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(603609119876550201848467564375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-452178629825432780005609890747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 8 => (-389587340831297915535170738247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(745155235597626886253687606875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234216506411733818466645035747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 9 => (20684689358721757416549540299736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(170968114570854579790765183125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-337194405910239885982440487200263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 10 => (-81015901820570287857723751887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(319974399923196522956507276875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-235493814730947840708167195012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 11 => (10459475207925468894998112236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(166604004752163633787392495625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-316520176026726054034785945012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 12 => (-101527928821988078239721362622041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(680522986855107920888604780625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-522275918421043655762094411372041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 13 => (-181984158372785703889436168458663891261921191540936397630307466302700245640268794867593529848823410513019735:ℝ)+(1044897212212080578969665316250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-756207102991585470758142645958663891261921191540936397630307466302700245640268794867593529848823410513019735:ℝ)*t^2
 | 14 => (7400803877656857267145306862236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(11862699934240863880431018125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-323910520429174985833036253762763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 15 => (-18147114763896815071710890679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(184963256760783109339990647500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225177401605180847408324808179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2
 | 16 => (-129650505687966067544154552934541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(702046299792574424122218291875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-494153341555065666457661221059541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 17 => (-129650505687966067544154552934541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(702046299792574424122218291875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-494153341555065666457661221059541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 18 => (30486003370173899865159553112236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(32749278536825746322350478125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-346995719921692028431050500012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 19 => (-5851196274607286708564230679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(153132273909965651274606762500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-237473320094470375771471468179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2
 | 20 => (-261936122687266850442248369184541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(710232195765129793168621456250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-361867724555764883559567404809541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 21 => (-358390214296624391228229819809541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(768561861276138370847209766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-265413632946407342773585954184541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 22 => (30814692676382528415752282174736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(119556657627165409679514125625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-347324409227900656981643229075263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 23 => (-59556841798434850589245970012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(295386598245378002521229085625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256952874753083277976644976887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 24 => (-59556841798434850589245970012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(295386598245378002521229085625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256952874753083277976644976887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 25 => (-218776497538070499835932246887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(336640231635076738192484246875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-97733219013447628729958700012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 26 => (10065257541779304813296649987236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(121043278524622871105973546875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-326574974093297433379187596887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | 27 => (-56270829252185467470513485747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(615506291676623138626383138125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-567533017990846266531302288247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2
 | 28 => (-56931243856839887640841827200263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(339529490822829897077750513125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-259578472694678240925049119700263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (22966925441525102932900399362236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(-130247268062489027314376321250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-339476641993043231498791346262763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (5316164778851157334589379049736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(55731453404075666701516216250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-321825881330369285900480325950263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-41591090568757851225265823415992461910672146883182442878992877374180077074380520492696774499824030942889796:ℝ)+(275666244774414570436188710625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-274907813399913666367937646540992461910672146883182442878992877374180077074380520492696774499824030942889796:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-31983221773120236167745048179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(211964580222589468402099842500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-211341294595957426312290650679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A06AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-180171870052683421701510143559541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(745926492511937222462123928125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-443631977190348312300305630434541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A06AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (26373705929577099345945532487236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(84849648170135147834996301875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-342883422481095227911836479387763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-17627463567583517235039948179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(183793340622481274482655567500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225697052801494145244995750679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-171625217417598953996205883247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(603609119876550201848467564375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-452178629825432780005609890747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-389587340831297915535170738247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(745155235597626886253687606875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234216506411733818466645035747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (20684689358721757416549540299736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(170968114570854579790765183125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-337194405910239885982440487200263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-81015901820570287857723751887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(319974399923196522956507276875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-235493814730947840708167195012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 11 (by decide) (by decide)
    change (10459475207925468894998112236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(166604004752163633787392495625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-316520176026726054034785945012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-101527928821988078239721362622041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(680522986855107920888604780625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-522275918421043655762094411372041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 13 (by decide) (by decide)
      change (-181984158372785703889436168458663891261921191540936397630307466302700245640268794867593529848823410513019735:ℝ)+(1044897212212080578969665316250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-756207102991585470758142645958663891261921191540936397630307466302700245640268794867593529848823410513019735:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_13 t (by linarith) (by linarith)
      linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 14 (by decide) (by decide)
    change (7400803877656857267145306862236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(11862699934240863880431018125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-323910520429174985833036253762763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_14 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 15 (by decide) (by decide)
      change (-18147114763896815071710890679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(184963256760783109339990647500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-225177401605180847408324808179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_15 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 16 (by decide) (by decide)
        change (-129650505687966067544154552934541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(702046299792574424122218291875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-494153341555065666457661221059541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_16 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 17 (by decide) (by decide)
        change (-129650505687966067544154552934541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(702046299792574424122218291875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-494153341555065666457661221059541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_17 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 18 (by decide) (by decide)
    change (30486003370173899865159553112236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(32749278536825746322350478125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-346995719921692028431050500012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_18 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 19 (by decide) (by decide)
      change (-5851196274607286708564230679352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)+(153132273909965651274606762500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-237473320094470375771471468179352804799230797923993468008931988176080631434602399704452105871822312109492248:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_19 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 20 (by decide) (by decide)
        change (-261936122687266850442248369184541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(710232195765129793168621456250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-361867724555764883559567404809541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_20 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-358390214296624391228229819809541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(768561861276138370847209766250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-265413632946407342773585954184541066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 22 (by decide) (by decide)
    change (30814692676382528415752282174736884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(119556657627165409679514125625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-347324409227900656981643229075263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_22 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 23 (by decide) (by decide)
      change (-59556841798434850589245970012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(295386598245378002521229085625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256952874753083277976644976887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_23 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 24 (by decide) (by decide)
        change (-59556841798434850589245970012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(295386598245378002521229085625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-256952874753083277976644976887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_24 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-218776497538070499835932246887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(336640231635076738192484246875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-97733219013447628729958700012763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A06AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 26 (by decide) (by decide)
    change (10065257541779304813296649987236884888938824230488962642026089001872486627633025185943430825643864867197899:ℝ)+(121043278524622871105973546875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-326574974093297433379187596887763115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A06AngularRows.row_0_26 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 27 (by decide) (by decide)
      change (-56270829252185467470513485747041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)+(615506291676623138626383138125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-567533017990846266531302288247041066094844725405684943699701038136378941261108116089006557001554187086283997:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_27 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-56931243856839887640841827200263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)+(339529490822829897077750513125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-259578472694678240925049119700263115111061175769511037357973910998127513372366974814056569174356135132802101:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A06AngularRows.row_0_28 t (by linarith) (by linarith)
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
end Late768A06Charts
end

section
namespace Late768A06Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-1506509:ℝ)+(-1640042:ℝ)*(-2531385:ℝ))+2*t*(-(-1096461:ℝ)*(-2531385:ℝ)+(-1640042:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(2323265:ℝ)+(-7071507:ℝ)*(-1619156:ℝ))+2*t*(-(3891050:ℝ)*(-1619156:ℝ)+(-7071507:ℝ)*(2323265:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(-880095:ℝ)+(8200497:ℝ)*(1836895:ℝ))+2*t*(-(484831:ℝ)*(1836895:ℝ)+(8200497:ℝ)*(-880095:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 1 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-1506509:ℝ)+(-1640042:ℝ)*(-2531385:ℝ))+2*t*(-(-1096461:ℝ)*(-2531385:ℝ)+(-1640042:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(89255:ℝ)+(-7071507:ℝ)*(-2374877:ℝ))+2*t*(-(3891050:ℝ)*(-2374877:ℝ)+(-7071507:ℝ)*(89255:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(342930:ℝ)+(8200497:ℝ)*(1514090:ℝ))+2*t*(-(484831:ℝ)*(1514090:ℝ)+(8200497:ℝ)*(342930:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 2 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-1506509:ℝ)+(-3281451:ℝ)*(-2531385:ℝ))+2*t*(-(-197257:ℝ)*(-2531385:ℝ)+(-3281451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-1163425:ℝ)+(-7071507:ℝ)*(-2527714:ℝ))+2*t*(-(3891050:ℝ)*(-2527714:ℝ)+(-7071507:ℝ)*(-1163425:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+2*t*(-(484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 3 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-1506509:ℝ)+(-3281451:ℝ)*(-2531385:ℝ))+2*t*(-(-197257:ℝ)*(-2531385:ℝ)+(-3281451:ℝ)*(-1506509:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((2794589:ℝ)*(-1506509:ℝ)+(-8711549:ℝ)*(-2531385:ℝ))+2*t*(-(2794589:ℝ)*(-2531385:ℝ)+(-8711549:ℝ)*(-1506509:ℝ))+(1+t^2)*((2794589:ℝ)*tx+(-8711549:ℝ)*ty)) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+2*t*(-(484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 4 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1198025:ℝ)+(-1288450:ℝ)*(1882341:ℝ))+2*t*(-(-2794589:ℝ)*(1882341:ℝ)+(-1288450:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-1506509:ℝ)+(-7071507:ℝ)*(-2531385:ℝ))+2*t*(-(3891050:ℝ)*(-2531385:ℝ)+(-7071507:ℝ)*(-1506509:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+2*t*(-(484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 5 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-1882341:ℝ)+(-1640042:ℝ)*(-1198025:ℝ))+2*t*(-(-1096461:ℝ)*(-1198025:ℝ)+(-1640042:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(2531385:ℝ)+(-7071507:ℝ)*(-1506509:ℝ))+2*t*(-(3891050:ℝ)*(-1506509:ℝ)+(-7071507:ℝ)*(2531385:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+2*t*(-(484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 6 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-1882341:ℝ)+(-3281451:ℝ)*(-1198025:ℝ))+2*t*(-(-197257:ℝ)*(-1198025:ℝ)+(-3281451:ℝ)*(-1882341:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((2794589:ℝ)*(-1882341:ℝ)+(-8711549:ℝ)*(-1198025:ℝ))+2*t*(-(2794589:ℝ)*(-1198025:ℝ)+(-8711549:ℝ)*(-1882341:ℝ))+(1+t^2)*((2794589:ℝ)*tx+(-8711549:ℝ)*ty)) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+2*t*(-(484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 7 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-447488:ℝ)+(-1288450:ℝ)*(2467707:ℝ))+2*t*(-(-2794589:ℝ)*(2467707:ℝ)+(-1288450:ℝ)*(-447488:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-1882341:ℝ)+(-7071507:ℝ)*(-1198025:ℝ))+2*t*(-(3891050:ℝ)*(-1198025:ℝ)+(-7071507:ℝ)*(-1882341:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+2*t*(-(484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 8 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-447488:ℝ)+(-1288450:ℝ)*(2467707:ℝ))+2*t*(-(-2794589:ℝ)*(2467707:ℝ)+(-1288450:ℝ)*(-447488:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-1882341:ℝ)+(-7071507:ℝ)*(-1198025:ℝ))+2*t*(-(3891050:ℝ)*(-1198025:ℝ)+(-7071507:ℝ)*(-1882341:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2527714:ℝ)+(8200497:ℝ)*(-1163425:ℝ))+2*t*(-(484831:ℝ)*(-1163425:ℝ)+(8200497:ℝ)*(2527714:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 9 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-2467707:ℝ)+(-1640042:ℝ)*(-447488:ℝ))+2*t*(-(-1096461:ℝ)*(-447488:ℝ)+(-1640042:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(1198025:ℝ)+(-7071507:ℝ)*(-1882341:ℝ))+2*t*(-(3891050:ℝ)*(-1882341:ℝ)+(-7071507:ℝ)*(1198025:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+2*t*(-(484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 10 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-2323265:ℝ)+(-1640042:ℝ)*(1619156:ℝ))+2*t*(-(-1096461:ℝ)*(1619156:ℝ)+(-1640042:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-2467707:ℝ)+(-7071507:ℝ)*(-447488:ℝ))+2*t*(-(3891050:ℝ)*(-447488:ℝ)+(-7071507:ℝ)*(-2467707:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+2*t*(-(484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 11 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-1619156:ℝ)+(-1640042:ℝ)*(-2323265:ℝ))+2*t*(-(-1096461:ℝ)*(-2323265:ℝ)+(-1640042:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(447488:ℝ)+(-7071507:ℝ)*(-2467707:ℝ))+2*t*(-(3891050:ℝ)*(-2467707:ℝ)+(-7071507:ℝ)*(447488:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 12 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-2531385:ℝ)+(-1288450:ℝ)*(1506509:ℝ))+2*t*(-(-2794589:ℝ)*(1506509:ℝ)+(-1288450:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-1619156:ℝ)+(-7071507:ℝ)*(-2323265:ℝ))+2*t*(-(3891050:ℝ)*(-2323265:ℝ)+(-7071507:ℝ)*(-1619156:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 13 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-3891050:ℝ)*(-2531385:ℝ)+(-2928492:ℝ)*(1506509:ℝ))+2*t*(-(-3891050:ℝ)*(1506509:ℝ)+(-2928492:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3891050:ℝ)*tx+(-2928492:ℝ)*ty)) ≤ (7100578864239408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-1619156:ℝ)+(-7071507:ℝ)*(-2323265:ℝ))+2*t*(-(3891050:ℝ)*(-2323265:ℝ)+(-7071507:ℝ)*(-1619156:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+2*t*(-(484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 14 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-1198025:ℝ)+(-1640042:ℝ)*(-1882341:ℝ))+2*t*(-(-1096461:ℝ)*(-1882341:ℝ)+(-1640042:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(342930:ℝ)+(-7071507:ℝ)*(-1514090:ℝ))+2*t*(-(3891050:ℝ)*(-1514090:ℝ)+(-7071507:ℝ)*(342930:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(89255:ℝ)+(8200497:ℝ)*(2374877:ℝ))+2*t*(-(484831:ℝ)*(2374877:ℝ)+(8200497:ℝ)*(89255:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 15 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-1198025:ℝ)+(-3281451:ℝ)*(-1882341:ℝ))+2*t*(-(-197257:ℝ)*(-1882341:ℝ)+(-3281451:ℝ)*(-1198025:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((2794589:ℝ)*(-1198025:ℝ)+(-8711549:ℝ)*(-1882341:ℝ))+2*t*(-(2794589:ℝ)*(-1882341:ℝ)+(-8711549:ℝ)*(-1198025:ℝ))+(1+t^2)*((2794589:ℝ)*tx+(-8711549:ℝ)*ty)) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+2*t*(-(484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 16 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1506509:ℝ)+(-1288450:ℝ)*(2531385:ℝ))+2*t*(-(-2794589:ℝ)*(2531385:ℝ)+(-1288450:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-1198025:ℝ)+(-7071507:ℝ)*(-1882341:ℝ))+2*t*(-(3891050:ℝ)*(-1882341:ℝ)+(-7071507:ℝ)*(-1198025:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+2*t*(-(484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 17 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1506509:ℝ)+(-1288450:ℝ)*(2531385:ℝ))+2*t*(-(-2794589:ℝ)*(2531385:ℝ)+(-1288450:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-1198025:ℝ)+(-7071507:ℝ)*(-1882341:ℝ))+2*t*(-(3891050:ℝ)*(-1882341:ℝ)+(-7071507:ℝ)*(-1198025:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2323265:ℝ)+(8200497:ℝ)*(1619156:ℝ))+2*t*(-(484831:ℝ)*(1619156:ℝ)+(8200497:ℝ)*(2323265:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 18 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-2531385:ℝ)+(-1640042:ℝ)*(-1506509:ℝ))+2*t*(-(-1096461:ℝ)*(-1506509:ℝ)+(-1640042:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(1882341:ℝ)+(-7071507:ℝ)*(-1198025:ℝ))+2*t*(-(3891050:ℝ)*(-1198025:ℝ)+(-7071507:ℝ)*(1882341:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+2*t*(-(484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 19 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-197257:ℝ)*(-2531385:ℝ)+(-3281451:ℝ)*(-1506509:ℝ))+2*t*(-(-197257:ℝ)*(-1506509:ℝ)+(-3281451:ℝ)*(-2531385:ℝ))+(1+t^2)*((-197257:ℝ)*tx+(-3281451:ℝ)*ty)) ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((2794589:ℝ)*(-2531385:ℝ)+(-8711549:ℝ)*(-1506509:ℝ))+2*t*(-(2794589:ℝ)*(-1506509:ℝ)+(-8711549:ℝ)*(-2531385:ℝ))+(1+t^2)*((2794589:ℝ)*tx+(-8711549:ℝ)*ty)) ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(447488:ℝ)+(8200497:ℝ)*(2467707:ℝ))+2*t*(-(484831:ℝ)*(2467707:ℝ)+(8200497:ℝ)*(447488:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 20 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1619156:ℝ)+(-1288450:ℝ)*(2323265:ℝ))+2*t*(-(-2794589:ℝ)*(2323265:ℝ)+(-1288450:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-2531385:ℝ)+(-7071507:ℝ)*(-1506509:ℝ))+2*t*(-(3891050:ℝ)*(-1506509:ℝ)+(-7071507:ℝ)*(-2531385:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1514090:ℝ)+(8200497:ℝ)*(342930:ℝ))+2*t*(-(484831:ℝ)*(342930:ℝ)+(8200497:ℝ)*(1514090:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 21 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1619156:ℝ)+(-1288450:ℝ)*(2323265:ℝ))+2*t*(-(-2794589:ℝ)*(2323265:ℝ)+(-1288450:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-2531385:ℝ)+(-7071507:ℝ)*(-1506509:ℝ))+2*t*(-(3891050:ℝ)*(-1506509:ℝ)+(-7071507:ℝ)*(-2531385:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(-1198025:ℝ))+2*t*(-(484831:ℝ)*(-1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 22 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-2323265:ℝ)+(-1640042:ℝ)*(-1619156:ℝ))+2*t*(-(-1096461:ℝ)*(-1619156:ℝ)+(-1640042:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(1506509:ℝ)+(-7071507:ℝ)*(-2531385:ℝ))+2*t*(-(3891050:ℝ)*(-2531385:ℝ)+(-7071507:ℝ)*(1506509:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+2*t*(-(484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 23 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-2467707:ℝ)+(-1640042:ℝ)*(447488:ℝ))+2*t*(-(-1096461:ℝ)*(447488:ℝ)+(-1640042:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-2323265:ℝ)+(-7071507:ℝ)*(-1619156:ℝ))+2*t*(-(3891050:ℝ)*(-1619156:ℝ)+(-7071507:ℝ)*(-2323265:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+2*t*(-(484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 24 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-2467707:ℝ)+(-1640042:ℝ)*(447488:ℝ))+2*t*(-(-1096461:ℝ)*(447488:ℝ)+(-1640042:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-2323265:ℝ)+(-7071507:ℝ)*(-1619156:ℝ))+2*t*(-(3891050:ℝ)*(-1619156:ℝ)+(-7071507:ℝ)*(-2323265:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1198025:ℝ)+(8200497:ℝ)*(1882341:ℝ))+2*t*(-(484831:ℝ)*(1882341:ℝ)+(8200497:ℝ)*(1198025:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 25 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-2467707:ℝ)+(-1640042:ℝ)*(447488:ℝ))+2*t*(-(-1096461:ℝ)*(447488:ℝ)+(-1640042:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-2323265:ℝ)+(-7071507:ℝ)*(-1619156:ℝ))+2*t*(-(3891050:ℝ)*(-1619156:ℝ)+(-7071507:ℝ)*(-2323265:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(-2531385:ℝ))+2*t*(-(484831:ℝ)*(-2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 26 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-447488:ℝ)+(-1640042:ℝ)*(-2467707:ℝ))+2*t*(-(-1096461:ℝ)*(-2467707:ℝ)+(-1640042:ℝ)*(-447488:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(1619156:ℝ)+(-7071507:ℝ)*(-2323265:ℝ))+2*t*(-(3891050:ℝ)*(-2323265:ℝ)+(-7071507:ℝ)*(1619156:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+2*t*(-(484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 27 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2794589:ℝ)*(-1882341:ℝ)+(-1288450:ℝ)*(1198025:ℝ))+2*t*(-(-2794589:ℝ)*(1198025:ℝ)+(-1288450:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2794589:ℝ)*tx+(-1288450:ℝ)*ty)) ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-447488:ℝ)+(-7071507:ℝ)*(-2467707:ℝ))+2*t*(-(3891050:ℝ)*(-2467707:ℝ)+(-7071507:ℝ)*(-447488:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+2*t*(-(484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 28 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1096461:ℝ)*(-1882341:ℝ)+(-1640042:ℝ)*(1198025:ℝ))+2*t*(-(-1096461:ℝ)*(1198025:ℝ)+(-1640042:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1096461:ℝ)*tx+(-1640042:ℝ)*ty)) ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3891050:ℝ)*(-447488:ℝ)+(-7071507:ℝ)*(-2467707:ℝ))+2*t*(-(3891050:ℝ)*(-2467707:ℝ)+(-7071507:ℝ)*(-447488:ℝ))+(1+t^2)*((3891050:ℝ)*tx+(-7071507:ℝ)*ty)) ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((484831:ℝ)*(2531385:ℝ)+(8200497:ℝ)*(1506509:ℝ))+2*t*(-(484831:ℝ)*(1506509:ℝ)+(8200497:ℝ)*(2531385:ℝ))+(1+t^2)*((484831:ℝ)*tx+(8200497:ℝ)*ty)) ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A06Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A06Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A06Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (26656266948:ℝ) (14163194169849:ℝ) (-197257:ℝ) (-3281451:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1163425:ℝ) (-2527714:ℝ) (2467707:ℝ) (447488:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A06Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27140647723952:ℝ) (26656266948:ℝ) (10888720889732:ℝ) (-197257:ℝ) (-3281451:ℝ) (2794589:ℝ) (-8711549:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A06Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A06Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A06Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27140647723952:ℝ) (26656266948:ℝ) (10888720889732:ℝ) (-197257:ℝ) (-3281451:ℝ) (2794589:ℝ) (-8711549:ℝ) (484831:ℝ) (8200497:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A06Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A06Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A06Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A06Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A06Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A06Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A06Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (30488720146998:ℝ) (38910496108950:ℝ) (-3891050:ℝ) (-2928492:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (7100578864239408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A06Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A06Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27140647723952:ℝ) (26656266948:ℝ) (10888720889732:ℝ) (-197257:ℝ) (-3281451:ℝ) (2794589:ℝ) (-8711549:ℝ) (484831:ℝ) (8200497:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A06Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A06Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A06Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A06Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (27140647723952:ℝ) (26656266948:ℝ) (10888720889732:ℝ) (-197257:ℝ) (-3281451:ℝ) (2794589:ℝ) (-8711549:ℝ) (484831:ℝ) (8200497:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A06Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A06Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A06Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A06Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A06Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A06Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A06Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A06Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (22292338208783:ℝ) (24775379048123:ℝ) (-2794589:ℝ) (-1288450:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A06Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (35337029662167:ℝ) (8196381938215:ℝ) (14135117060827:ℝ) (-1096461:ℝ) (-1640042:ℝ) (3891050:ℝ) (-7071507:ℝ) (484831:ℝ) (8200497:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A06Charts.poly_0]
  norm_num at q ⊢
  nlinarith
#print axioms row_0_0
end Late768A06Raw
end

section
namespace Late768A06CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2794589:ℝ)*x+(-1288450:ℝ)*y ≤ (4396574752586908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_1 (x y : ℝ) : Prop := (-3891050:ℝ)*x+(-2928492:ℝ)*y ≤ (7100578864239408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_2 (x y : ℝ) : Prop := (-1096461:ℝ)*x+(-1640042:ℝ)*y ≤ (2734033551739408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_3 (x y : ℝ) : Prop := (-197257:ℝ)*x+(-3281451:ℝ)*y ≤ (4147813617307533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_4 (x y : ℝ) : Prop := (2794589:ℝ)*x+(-8711549:ℝ)*y ≤ (8822572057355658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_5 (x y : ℝ) : Prop := (3891050:ℝ)*x+(-7071507:ℝ)*y ≤ (6118567945703158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_6 (x y : ℝ) : Prop := (484831:ℝ)*x+(8200497:ℝ)*y ≤ (813018648040033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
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
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A06Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A06Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A06Raw.support_0 2 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A06Raw.support_0 3 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A06Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A06Raw.support_0 5 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A06Raw.support_0 6 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A06Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A06Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A06Raw.support_0 9 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A06Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A06Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A06Raw.support_0 12 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A06Raw.support_0 13 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A06Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A06Raw.support_0 15 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A06Raw.support_0 16 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A06Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A06Raw.support_0 18 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A06Raw.support_0 19 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A06Raw.support_0 20 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A06Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A06Raw.support_0 22 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A06Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A06Raw.support_0 24 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A06Raw.support_0 25 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A06Raw.support_0 26 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A06Raw.support_0 27 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A06Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A06Raw.support_0]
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
end Late768A06CapRows
end

section
namespace Late768A06Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A06CapRows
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
end Late768A06Position
end

section
namespace Late768A06Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A06CapRows Late768A06Position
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
end Late768A06Container

end

section
namespace Late768A06Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A06Charts.hand_0 j = hand → Late768A06Charts.quarter_0 j = quarter → Late768A06Raw.support_0 j t tx ty) : False := by
  apply Late768A06Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 29 := by
    by_contra hn
    have hout : Late768A06Charts.hand_0 j = 99 := by
      unfold Late768A06Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A06Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A06Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A06Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A06Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A06Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A06Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A06Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A06Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A06Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A06Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A06Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A06Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A06Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A06Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A06Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A06Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A06Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A06Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A06Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A06Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A06Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A06Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A06Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A06Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A06Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A06Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A06Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A06Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A06Raw.row_0_28 t tx ty (hs 28 hj hk)
end Late768A06Terminal
end

section
namespace Late768A06Exclusion
open FifthStrict FifthStrict.CircleChart Late768A06CapRows Late768A06Container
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
  apply Late768A06Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A06Charts.hand_0 j) (Late768A06Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 29 := by
    by_contra hn
    have hout : Late768A06Charts.hand_0 j = 99 := by
      unfold Late768A06Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A06Charts.hand_0,Late768A06Charts.quarter_0] using hrow)
end Late768A06Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A06CapRows Late768A06Container
open scoped ENNReal
namespace FifthLate768A06
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A06Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  unfold FifthLate768A06Caps.budget
  linarith
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FifthLate768A06Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A06Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A06Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A06Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A06Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A06Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A06Caps.cap_6 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A06
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A06
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A06Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A06
end
