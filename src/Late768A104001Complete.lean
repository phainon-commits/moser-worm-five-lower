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
namespace FifthLate768A104001
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30631, 2, 0], SHA256 a5f0bf1aa823da21623f52b0267eae2eae414e2da86e9e398784db076b581b28
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-7521604048841213/36028797018963968), (-7495083249788421/36028797018963968), (-28223790865289107/72057594037927936), (-28099562535973075/72057594037927936)⟩, ⟨(2390572352188829/36028797018963968), (4827647749774801/72057594037927936), (232221054589801/9007199254740992), (1991922277074063/72057594037927936)⟩, ⟨(-31185695818479727/72057594037927936), (-31137980079752723/72057594037927936), (3980419317284629/72057594037927936), (514234133321191/9007199254740992)⟩, ⟨(-14318965443503465/36028797018963968), (-28486513230318673/72057594037927936), (3790375827982553/72057594037927936), (970312170824117/18014398509481984)⟩, ⟨(-26910546280228045/72057594037927936), (-26760042719435465/72057594037927936), (-20166166667297261/72057594037927936), (-20076280693025493/72057594037927936)⟩, ⟨(-2933461048589509/72057594037927936), (-695537262372705/18014398509481984), (-21580633130198211/72057594037927936), (-5372887169236721/18014398509481984)⟩, ⟨(1599449106801379/72057594037927936), (874923632744665/36028797018963968), (2005753389261371/72057594037927936), (1048713875260019/36028797018963968)⟩, ⟨(-34900181299241953/72057594037927936), (-34755129746273433/72057594037927936), (-2984862051248927/72057594037927936), (-2946515075603681/72057594037927936)⟩, ⟨(24470453132859279/72057594037927936), (769297077744887/2251799813685248), (-6487245522462545/72057594037927936), (-1612737995272199/18014398509481984)⟩, ⟨(14032607114064147/36028797018963968), (14105132890548407/36028797018963968), (17994845155561/4503599627370496), (163132249067111/36028797018963968)⟩, ⟨(-31307422005981523/72057594037927936), (-15580184325502209/36028797018963968), (3792354427974091/72057594037927936), (14955656130265/281474976710656)⟩]
def points : Fin 9 → PQ := ![((-1/2), (0)), ((-4823243/10000000), (-408911/10000000)), ((-1856851/5000000), (-2786143/10000000)), ((-260447/1250000), (-1948683/5000000)), ((-4071/100000), (-2982551/10000000)), ((3395957/10000000), (-895249/10000000)), ((4999999/10000000), (0)), ((663517/10000000), (257817/10000000)), ((-4321709/10000000), (552029/10000000))]
def triangles : Fin 9 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,9,1⟩, ⟨0,9,2⟩, ⟨0,9,1⟩, ⟨0,9,1⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,7⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,2,1⟩, ⟨0,7,1⟩, ⟨0,2,1⟩, ⟨0,2,7⟩], ![⟨0,10,1⟩, ⟨0,10,1⟩, ⟨0,10,1⟩, ⟨0,2,10⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,3,4⟩, ⟨0,1,3⟩], ![⟨0,3,4⟩, ⟨0,1,4⟩, ⟨0,1,4⟩, ⟨0,1,4⟩]]
def cert (j : Fin 9) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A104001
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A104001
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-13811964224234046,-13770788456212374),(-7458325369301768,-7334798065236749),(-14217225949385269,-14073110761309414),(-8983794948197474,-8901160930904380),(-3417015353110497,-3272900165034642),(-1339477174419162,-1319120378695543)]
def sourceAngles : Fin 3 → Angle := ![⟨(71211475714731169/72057594037927936),(5146971002709/18014398509481984),⟨(6876819922611083457174316744844622007/12500000000000000000000000000000000000),(55014559380888667657394533958756976057/100000000000000000000000000000000000000)⟩,⟨(16701375100424126090529011622707750653/20000000000000000000000000000000000000),(41753437751060315226322529056769376633/50000000000000000000000000000000000000)⟩,⟨(4999999795918368735260164228210054091/5000000000000000000000000000000000000),(99999995918367374705203284564201081821/100000000000000000000000000000000000000)⟩,⟨(28571428182700886036159124024537641/100000000000000000000000000000000000000),(14285714091350443018079562012268821/50000000000000000000000000000000000000)⟩⟩,⟨(344748668792992067/72057594037927936),(5146971002709/18014398509481984),⟨(1797445103251873840407124780953393823/25000000000000000000000000000000000000),(7189780413007495361628499137606220231/100000000000000000000000000000000000000)⟩,⟨(-49870600200951897530548784231177395257/50000000000000000000000000000000000000),(-3989648016076151802443902737942485823/4000000000000000000000000000000000000)⟩,⟨(4999999795918368735260164228210054091/5000000000000000000000000000000000000),(99999995918367374705203284564201081821/100000000000000000000000000000000000000)⟩,⟨(28571428182700886036159124024537641/100000000000000000000000000000000000000),(14285714091350443018079562012268821/50000000000000000000000000000000000000)⟩⟩,⟨(116937539553561/2251799813685248),(5146971002709/18014398509481984),⟨(1248314880281461939228078788813874857/1250000000000000000000000000000000000),(99865190422516955138246303105109988561/100000000000000000000000000000000000000)⟩,⟨(2595368079600069716984815454445701659/50000000000000000000000000000000000000),(5190736159200139433969630908891403319/100000000000000000000000000000000000000)⟩,⟨(4999999795918368735260164228210054091/5000000000000000000000000000000000000),(99999995918367374705203284564201081821/100000000000000000000000000000000000000)⟩,⟨(28571428182700886036159124024537641/100000000000000000000000000000000000000),(14285714091350443018079562012268821/50000000000000000000000000000000000000)⟩⟩]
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
end FifthLate768A104001
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def budget : ℝ := U4+1/2^32
theorem budget_pos : 0 ≤ budget := by norm_num [budget,U4,U4Q]
def qcross (u v : PQ) := u.1*v.2-u.2*v.1
theorem cross_plane (u v : PQ) : cross (plane u) (plane v) = (qcross u v : ℝ) := by simp [plane,cross,qcross]

noncomputable def core0 (j : Fin 9) := plane (points j)
theorem core0_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i)) (j : Fin 9) :
    core0 j ∈ convexHull ℝ (range vtx) :=
  inner (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core0_val0 : core0 0 = (⟨(-1/2),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 0 = ((-1/2),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val1 : core0 1 = (⟨(-4823243/10000000),(-408911/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-4823243/10000000),(-408911/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-1856851/5000000),(-2786143/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-1856851/5000000),(-2786143/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(-260447/1250000),(-1948683/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((-260447/1250000),(-1948683/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(-4071/100000),(-2982551/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((-4071/100000),(-2982551/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(3395957/10000000),(-895249/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((3395957/10000000),(-895249/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val6 : core0 6 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 6 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val7 : core0 7 = (⟨(663517/10000000),(257817/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 7 = ((663517/10000000),(257817/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val8 : core0 8 = (⟨(-4321709/10000000),(552029/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 8 = ((-4321709/10000000),(552029/10000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap00_u_eq : (core0 0-core0 2) = plane ((-643149/5000000),(2786143/10000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap00_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A104001Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap00_base_a : cross (core0 0-core0 2) (core0 2) = (2786143/20000000) := by
  rw [Late768A104001Cap00_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104001Cap00_base_b : cross (core0 0-core0 2) (core0 0) = (2786143/20000000) := by
  rw [Late768A104001Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A104001Cap00_scale (x : ℂ) : (-2786143:ℝ)*(10000000*x.re)+(-1286298:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A104001Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap00_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 7,core0 8,core0 0]
private theorem Late768A104001Cap00_cond : FanConditions Late768A104001Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap00_area_val : shoelace Late768A104001Cap00_chain = (47726019541727/200000000000000) := by
  norm_num [shoelace,Late768A104001Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap00_in_half : ∀ p ∈ Late768A104001Cap00_chain, cross (core0 0-core0 2) p ≤ (2786143/20000000) := by
  intro p hp; simp only [Late768A104001Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2786143:ℝ)*(10000000*x.re)+(-1286298:ℝ)*(10000000*x.im) ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap00_chain at hp
    simp only [Late768A104001Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap00_chain Late768A104001Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap00_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap00_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap00_dir Late768A104001Cap00_base_a Late768A104001Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47726019541727/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap01_u_eq : (core0 1-core0 2) = plane ((-1109541/10000000),(148577/625000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap01_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A104001Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap01_base_a : cross (core0 1-core0 2) (core0 2) = (11919671123227/100000000000000) := by
  rw [Late768A104001Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104001Cap01_base_b : cross (core0 1-core0 2) (core0 1) = (11919671123227/100000000000000) := by
  rw [Late768A104001Cap01_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A104001Cap01_scale (x : ℂ) : (-2377232:ℝ)*(10000000*x.re)+(-1109541:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A104001Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1]
private theorem Late768A104001Cap01_cond : FanConditions Late768A104001Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 9 at h2
    interval_cases i <;> norm_num [Late768A104001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 9 at h2
    have ub : i < 8 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap01_area_val : shoelace Late768A104001Cap01_chain = (23879765332477/100000000000000) := by
  norm_num [shoelace,Late768A104001Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap01_in_half : ∀ p ∈ Late768A104001Cap01_chain, cross (core0 1-core0 2) p ≤ (11919671123227/100000000000000) := by
  intro p hp; simp only [Late768A104001Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2377232:ℝ)*(10000000*x.re)+(-1109541:ℝ)*(10000000*x.im) ≤ (3764983259990658260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap01_chain at hp
    simp only [Late768A104001Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap01_chain Late768A104001Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap01_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap01_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap01_dir Late768A104001Cap01_base_a Late768A104001Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23879765332477/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap02_u_eq : (core0 1-core0 3) = plane ((-2739667/10000000),(697691/2000000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap02_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A104001Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap02_base_a : cross (core0 1-core0 3) (core0 3) = (8972973066101/50000000000000) := by
  rw [Late768A104001Cap02_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A104001Cap02_base_b : cross (core0 1-core0 3) (core0 1) = (8972973066101/50000000000000) := by
  rw [Late768A104001Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A104001Cap02_scale (x : ℂ) : (-3488455:ℝ)*(10000000*x.re)+(-2739667:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A104001Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap02_chain := [core0 3,core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1]
private theorem Late768A104001Cap02_cond : FanConditions Late768A104001Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap02_area_val : shoelace Late768A104001Cap02_chain = (9023458090473/40000000000000) := by
  norm_num [shoelace,Late768A104001Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap02_in_half : ∀ p ∈ Late768A104001Cap02_chain, cross (core0 1-core0 3) p ≤ (8972973066101/50000000000000) := by
  intro p hp; simp only [Late768A104001Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3488455:ℝ)*(10000000*x.re)+(-2739667:ℝ)*(10000000*x.im) ≤ (6473894266729408260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap02_chain at hp
    simp only [Late768A104001Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap02_chain Late768A104001Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap02_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap02_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap02_dir Late768A104001Cap02_base_a Late768A104001Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9023458090473/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap03_u_eq : (core0 2-core0 3) = plane ((-815063/5000000),(1111223/10000000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap03_dir : (core0 2-core0 3) ≠ 0 := by
  rw [Late768A104001Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap03_base_a : cross (core0 2-core0 3) (core0 3) = (2167128805391/25000000000000) := by
  rw [Late768A104001Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A104001Cap03_base_b : cross (core0 2-core0 3) (core0 2) = (2167128805391/25000000000000) := by
  rw [Late768A104001Cap03_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104001Cap03_scale (x : ℂ) : (-1111223:ℝ)*(10000000*x.re)+(-1630126:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [Late768A104001Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap03_chain := [core0 3,core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1,core0 2]
private theorem Late768A104001Cap03_cond : FanConditions Late768A104001Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 9 at h2
    interval_cases i <;> norm_num [Late768A104001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 9 at h2
    have ub : i < 8 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap03_area_val : shoelace Late768A104001Cap03_chain = (23879765332477/100000000000000) := by
  norm_num [shoelace,Late768A104001Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap03_in_half : ∀ p ∈ Late768A104001Cap03_chain, cross (core0 2-core0 3) p ≤ (2167128805391/25000000000000) := by
  intro p hp; simp only [Late768A104001Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1111223:ℝ)*(10000000*x.re)+(-1630126:ℝ)*(10000000*x.im) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap03_chain at hp
    simp only [Late768A104001Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap03_chain Late768A104001Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap03_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap03_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap03_dir Late768A104001Cap03_base_a Late768A104001Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23879765332477/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap04_u_eq : (core0 2-core0 4) = plane ((-1653301/5000000),(24551/1250000)) := by
  rw [core0_val2,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap04_dir : (core0 2-core0 4) ≠ 0 := by
  rw [Late768A104001Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap04_base_a : cross (core0 2-core0 4) (core0 4) = (4971033399251/50000000000000) := by
  rw [Late768A104001Cap04_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A104001Cap04_base_b : cross (core0 2-core0 4) (core0 2) = (4971033399251/50000000000000) := by
  rw [Late768A104001Cap04_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104001Cap04_scale (x : ℂ) : (-196408:ℝ)*(10000000*x.re)+(-3306602:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 4) x := by
  rw [Late768A104001Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap04_chain := [core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1,core0 2]
private theorem Late768A104001Cap04_cond : FanConditions Late768A104001Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap04_area_val : shoelace Late768A104001Cap04_chain = (11101332064529/50000000000000) := by
  norm_num [shoelace,Late768A104001Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap04_in_half : ∀ p ∈ Late768A104001Cap04_chain, cross (core0 2-core0 4) p ≤ (4971033399251/50000000000000) := by
  intro p hp; simp only [Late768A104001Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-196408:ℝ)*(10000000*x.re)+(-3306602:ℝ)*(10000000*x.im) ≤ (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap04_chain at hp
    simp only [Late768A104001Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap04_chain Late768A104001Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap04_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap04_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap04_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap04_dir Late768A104001Cap04_base_a Late768A104001Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((11101332064529/50000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap05_u_eq : (core0 2-core0 5) = plane ((-7109659/10000000),(-945447/5000000)) := by
  rw [core0_val2,core0_val5]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap05_dir : (core0 2-core0 5) ≠ 0 := by
  rw [Late768A104001Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap05_base_a : cross (core0 2-core0 5) (core0 5) = (12786309825649/100000000000000) := by
  rw [Late768A104001Cap05_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A104001Cap05_base_b : cross (core0 2-core0 5) (core0 2) = (12786309825649/100000000000000) := by
  rw [Late768A104001Cap05_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104001Cap05_scale (x : ℂ) : (1890894:ℝ)*(10000000*x.re)+(-7109659:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 5) x := by
  rw [Late768A104001Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap05_chain := [core0 5,core0 6,core0 7,core0 8,core0 0,core0 1,core0 2]
private theorem Late768A104001Cap05_cond : FanConditions Late768A104001Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A104001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap05_area_val : shoelace Late768A104001Cap05_chain = (2297281279441/12500000000000) := by
  norm_num [shoelace,Late768A104001Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap05_in_half : ∀ p ∈ Late768A104001Cap05_chain, cross (core0 2-core0 5) p ≤ (12786309825649/100000000000000) := by
  intro p hp; simp only [Late768A104001Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (1890894:ℝ)*(10000000*x.re)+(-7109659:ℝ)*(10000000*x.im) ≤ (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap05_chain at hp
    simp only [Late768A104001Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap05_chain Late768A104001Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap05_area_val] at flo
  have memA : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap05_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap05_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap05_dir Late768A104001Cap05_base_a Late768A104001Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((2297281279441/12500000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap06_u_eq : (core0 3-core0 5) = plane ((-5479533/10000000),(-3002117/10000000)) := by
  rw [core0_val3,core0_val5]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap06_dir : (core0 3-core0 5) ≠ 0 := by
  rw [Late768A104001Cap06_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap06_base_a : cross (core0 3-core0 5) (core0 5) = (7550303339843/50000000000000) := by
  rw [Late768A104001Cap06_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A104001Cap06_base_b : cross (core0 3-core0 5) (core0 3) = (7550303339843/50000000000000) := by
  rw [Late768A104001Cap06_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A104001Cap06_scale (x : ℂ) : (3002117:ℝ)*(10000000*x.re)+(-5479533:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 3-core0 5) x := by
  rw [Late768A104001Cap06_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap06_chain := [core0 5,core0 6,core0 7,core0 8,core0 0,core0 1,core0 2,core0 3]
private theorem Late768A104001Cap06_cond : FanConditions Late768A104001Cap06_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104001Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap06_area_val : shoelace Late768A104001Cap06_chain = (47739312546657/200000000000000) := by
  norm_num [shoelace,Late768A104001Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap06_in_half : ∀ p ∈ Late768A104001Cap06_chain, cross (core0 3-core0 5) p ≤ (7550303339843/50000000000000) := by
  intro p hp; simp only [Late768A104001Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap06_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_6 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3002117:ℝ)*(10000000*x.re)+(-5479533:ℝ)*(10000000*x.im) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap06_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap06_chain at hp
    simp only [Late768A104001Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap06_chain Late768A104001Cap06_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap06_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap06_area_val] at flo
  have memA : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap06_chain])
  have memB : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap06_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap06_dir Late768A104001Cap06_base_a Late768A104001Cap06_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap06_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47739312546657/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap06_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_6
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap07_u_eq : (core0 3-core0 6) = plane ((-283343/400000),(-1948683/5000000)) := by
  rw [core0_val3,core0_val6]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap07_dir : (core0 3-core0 6) ≠ 0 := by
  rw [Late768A104001Cap07_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap07_base_a : cross (core0 3-core0 6) (core0 6) = (9743413051317/50000000000000) := by
  rw [Late768A104001Cap07_u_eq,core0_val6]; norm_num [plane,cross]
private theorem Late768A104001Cap07_base_b : cross (core0 3-core0 6) (core0 3) = (9743413051317/50000000000000) := by
  rw [Late768A104001Cap07_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A104001Cap07_scale (x : ℂ) : (3897366:ℝ)*(10000000*x.re)+(-7083575:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 3-core0 6) x := by
  rw [Late768A104001Cap07_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap07_chain := [core0 6,core0 7,core0 8,core0 0,core0 1,core0 2,core0 3]
private theorem Late768A104001Cap07_cond : FanConditions Late768A104001Cap07_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A104001Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap07_area_val : shoelace Late768A104001Cap07_chain = (23824643932427/100000000000000) := by
  norm_num [shoelace,Late768A104001Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap07_in_half : ∀ p ∈ Late768A104001Cap07_chain, cross (core0 3-core0 6) p ≤ (9743413051317/50000000000000) := by
  intro p hp; simp only [Late768A104001Cap07_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap07_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_7 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3897366:ℝ)*(10000000*x.re)+(-7083575:ℝ)*(10000000*x.im) ≤ (6164170066086595760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap07_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap07_chain at hp
    simp only [Late768A104001Cap07_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap07_chain Late768A104001Cap07_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap07_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap07_area_val] at flo
  have memA : core0 6 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap07_chain])
  have memB : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap07_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap07_dir Late768A104001Cap07_base_a Late768A104001Cap07_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap07_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((23824643932427/100000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap07_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_7
end FifthLate768A104001Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104001 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104001Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104001Cap08_u_eq : (core0 6-core0 8) = plane ((2330427/2500000),(-552029/10000000)) := by
  rw [core0_val6,core0_val8]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104001Cap08_dir : (core0 6-core0 8) ≠ 0 := by
  rw [Late768A104001Cap08_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104001Cap08_base_a : cross (core0 6-core0 8) (core0 8) = (2760144447971/100000000000000) := by
  rw [Late768A104001Cap08_u_eq,core0_val8]; norm_num [plane,cross]
private theorem Late768A104001Cap08_base_b : cross (core0 6-core0 8) (core0 6) = (2760144447971/100000000000000) := by
  rw [Late768A104001Cap08_u_eq,core0_val6]; norm_num [plane,cross]
private theorem Late768A104001Cap08_scale (x : ℂ) : (552029:ℝ)*(10000000*x.re)+(9321708:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 6-core0 8) x := by
  rw [Late768A104001Cap08_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104001Cap08_chain := [core0 8,core0 0,core0 1,core0 2,core0 3,core0 4,core0 5,core0 6]
private theorem Late768A104001Cap08_cond : FanConditions Late768A104001Cap08_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104001Cap08_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104001Cap08_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104001Cap08_area_val : shoelace Late768A104001Cap08_chain = (5968762461937/25000000000000) := by
  norm_num [shoelace,Late768A104001Cap08_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104001Cap08_in_half : ∀ p ∈ Late768A104001Cap08_chain, cross (core0 6-core0 8) p ≤ (2760144447971/100000000000000) := by
  intro p hp; simp only [Late768A104001Cap08_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104001Cap08_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_8 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (552029:ℝ)*(10000000*x.re)+(9321708:ℝ)*(10000000*x.im) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104001Cap08_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104001Cap08_chain at hp
    simp only [Late768A104001Cap08_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104001Cap08_chain Late768A104001Cap08_cond (convex_convexHull ℝ {x | x ∈ Late768A104001Cap08_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104001Cap08_area_val] at flo
  have memA : core0 8 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap08_chain])
  have memB : core0 6 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104001Cap08_chain])
  have g := CapGeometry.straight_cap Late768A104001Cap08_dir Late768A104001Cap08_base_a Late768A104001Cap08_base_b (CapGeometry.support_of_vertices _ _ Late768A104001Cap08_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((5968762461937/25000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104001Cap08_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_8
end FifthLate768A104001Caps
end

section
namespace Late768A104001OuterData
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
-- source cell 270, route 8951-0-8, SHA256 a5f0bf1aa823da21623f52b0267eae2eae414e2da86e9e398784db076b581b28, outer precision 32
def data_0_0 : Row := ⟨-1111223, -1630126, 3897366, -7083575, 552029, 9321708, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 6164170066086595760058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-196408, -3306602, 1890894, -7109659, 552029, 9321708, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589, 7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-196408, -3306602, 1890894, -7109659, 552029, 9321708, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589, 7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2786143, -1286298, 3002117, -5479533, 552029, 9321708, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-196408, -3306602, 1890894, -7109659, 552029, 9321708, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589, 7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2786143, -1286298, 3002117, -5479533, 552029, 9321708, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2786143, -1286298, 3002117, -5479533, 552029, 9321708, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1619156, -2323265, 447488, -2467707, -2531385, 1506509, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 128⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 128⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 64⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 32⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 16⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 8⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2786143, -1286298, 3002117, -5479533, 552029, 9321708, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-3488455, -2739667, 3002117, -5479533, 552029, 9321708, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 6473894266729408260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-196408, -3306602, 1890894, -7109659, 552029, 9321708, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589, 7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 8⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2786143, -1286298, 3002117, -5479533, 552029, 9321708, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-2377232, -1109541, 3002117, -5479533, 552029, 9321708, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 3764983259990658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1111223, -1630126, 3897366, -7083575, 552029, 9321708, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 6164170066086595760058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-196408, -3306602, 1890894, -7109659, 552029, 9321708, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589, 7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-2786143, -1286298, 3002117, -5479533, 552029, 9321708, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-2377232, -1109541, 3002117, -5479533, 552029, 9321708, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 3764983259990658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_28 : valid data_0_28 = true := by decide +kernel
def data_0_29 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 6, 8⟩
theorem row_0_29 : valid data_0_29 = true := by decide +kernel
def data_0_30 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 7, 8⟩
theorem row_0_30 : valid data_0_30 = true := by decide +kernel
def data_0_31 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_31 : valid data_0_31 = true := by decide +kernel
def data_0_32 : Row := ⟨-2786143, -1286298, 3002117, -5479533, 552029, 9321708, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_32 : valid data_0_32 = true := by decide +kernel
def data_0_33 : Row := ⟨-1111223, -1630126, 3002117, -5479533, 552029, 9321708, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589, 905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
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
end Late768A104001OuterData
end

section
namespace FifthLate768A104001AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (25756477121251580406322598780787840765750380609368467115784719802601883437836408583087945749716501716717714:ℝ)+(-150916617951925013462074030000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-389370325398666767745956748719212159234249619390631532884215280197398116562163591416912054250283498283282286:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (25756477121251580406322598780787840765750380609368467115784719802601883437836408583087945749716501716717714:ℝ) (-150916617951925013462074030000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-389370325398666767745956748719212159234249619390631532884215280197398116562163591416912054250283498283282286:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (4292588255452457867746544583415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(48540712754264739863473248125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-284822581780433014321892299791584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (4292588255452457867746544583415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ) (48540712754264739863473248125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-284822581780433014321892299791584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-25761294564673283815328386620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(169240147345402109640446037500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168995475056328126570601436620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-25761294564673283815328386620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (169240147345402109640446037500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-168995475056328126570601436620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-25761294564673283815328386620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(169240147345402109640446037500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168995475056328126570601436620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-25761294564673283815328386620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (169240147345402109640446037500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-168995475056328126570601436620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-158509823516074146759769341195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(653883873011605469704999145625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-390022312603207240979915278695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-158509823516074146759769341195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (653883873011605469704999145625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-390022312603207240979915278695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (23189257634032530396010795208415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(73206709790897901811808228750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-303719251159013086850156550416584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (23189257634032530396010795208415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ) (73206709790897901811808228750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-303719251159013086850156550416584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-14299291183927368623928980370231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(146743135884754869666068725000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180457478437074041762000842870231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-14299291183927368623928980370231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (146743135884754869666068725000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-180457478437074041762000842870231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-150932762006986373723400244320163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(529152075911646676695254272500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-397599374112295014016284375570163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-150932762006986373723400244320163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (529152075911646676695254272500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-397599374112295014016284375570163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-342218684300757412644916097445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(653415605396620234705402578750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-206313451818523975094768522445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-342218684300757412644916097445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (653415605396620234705402578750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-206313451818523975094768522445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (18336933859225980798881665520915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(149729686489797094603357850625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-298866927384206537253027420729084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (18336933859225980798881665520915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ) (149729686489797094603357850625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-298866927384206537253027420729084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-71633082171545560928353153229084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(282954076757804797788702356875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-208896911353434995525792601979084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-71633082171545560928353153229084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (282954076757804797788702356875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-208896911353434995525792601979084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (1:ℝ)) : 0 < (1212041616412120667278300833415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(-137263829181889434597439448750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-281742035141392677121424056041584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (1212041616412120667278300833415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ) (-137263829181889434597439448750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-281742035141392677121424056041584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (0:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (2:ℝ)) : 0 < (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (1:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (2:ℝ)) : 0 < (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (1:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (1:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (2:ℝ)) : 0 < (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (1:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (2:ℝ)) : 0 < (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (1:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-89608143037420229925423516195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(596522461334971138757092713750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-458923993081861157814261103695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-89608143037420229925423516195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (596522461334971138757092713750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-458923993081861157814261103695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-147147203886388936169256718108805005835399988852984731703310371112795340402035723038652641231544731738078316:ℝ)+(831885716970775099669137295625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-599385274065000519491290857483805005835399988852984731703310371112795340402035723038652641231544731738078316:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-147147203886388936169256718108805005835399988852984731703310371112795340402035723038652641231544731738078316:ℝ) (831885716970775099669137295625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-599385274065000519491290857483805005835399988852984731703310371112795340402035723038652641231544731738078316:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (6086004132043841108287379895915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(9785251138090855791509911250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-286615997657024397562433135104084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (6086004132043841108287379895915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ) (9785251138090855791509911250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-286615997657024397562433135104084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-14714188118659006182733924120231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(147677396583612001115227137500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180042581502342404203195899120231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-14714188118659006182733924120231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (147677396583612001115227137500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-180042581502342404203195899120231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-114225287438447863476706853070163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(615340119140719164532773590625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-434306848680833524262977766820163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-114225287438447863476706853070163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (615340119140719164532773590625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-434306848680833524262977766820163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-97816261060472240824121921961498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)+(525798196177240096204408899375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-370672336679457010426641611961498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-97816261060472240824121921961498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ) (525798196177240096204408899375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-370672336679457010426641611961498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (34568504503994867174355182843287840765750380609368467115784719802601883437836408583087945749716501716717714:ℝ)+(35431089422683621700163125000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-398182352781410054513989332781712159234249619390631532884215280197398116562163591416912054250283498283282286:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (34568504503994867174355182843287840765750380609368467115784719802601883437836408583087945749716501716717714:ℝ) (35431089422683621700163125000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-398182352781410054513989332781712159234249619390631532884215280197398116562163591416912054250283498283282286:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-4897112292830090631193130370231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(122258393857676459764243250000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-189859657328171319754736692870231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-4897112292830090631193130370231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (122258393857676459764243250000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-189859657328171319754736692870231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-230230300061239520618682313695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(622695296744825172644098303125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-318301836058041867121002306195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-230230300061239520618682313695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (622695296744825172644098303125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-318301836058041867121002306195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-269283620605715045117349169461498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)+(575709957404414873333230164375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-199204977134214206133414364461498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-269283620605715045117349169461498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ) (575709957404414873333230164375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-199204977134214206133414364461498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (27190251336947033818396602395915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(104179081271267170097466148125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-307720244861927590272542357604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (27190251336947033818396602395915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ) (104179081271267170097466148125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-307720244861927590272542357604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-52659940450778396484425836354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(261119400533648235216569486875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-227870053074202159969719918854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-52659940450778396484425836354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (261119400533648235216569486875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-227870053074202159969719918854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_29 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-52659940450778396484425836354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(261119400533648235216569486875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-227870053074202159969719918854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-52659940450778396484425836354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (261119400533648235216569486875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-227870053074202159969719918854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_30 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-193285145935890747076529952604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(297583040353310750329948440625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-87244847589089809377615802604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-193285145935890747076529952604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (297583040353310750329948440625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-87244847589089809377615802604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_31 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (8526523414165096937901342708415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(106040298346800937698914150000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-289056516939145653392047097916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (8526523414165096937901342708415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ) (106040298346800937698914150000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-289056516939145653392047097916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_32 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-49939727339698339601956427445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(539461325222308356247781006250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-498592408779583048137728192445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-49939727339698339601956427445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (539461325222308356247781006250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-498592408779583048137728192445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_33 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-49928654154717356266267428854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(299828511121162096642591888750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-230601339370263200187878326354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-49928654154717356266267428854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (299828511121162096642591888750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-230601339370263200187878326354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A104001AngularRows
end

section
namespace Late768A104001Charts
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
 | 0 => (25756477121251580406322598780787840765750380609368467115784719802601883437836408583087945749716501716717714:ℝ)+(-150916617951925013462074030000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-389370325398666767745956748719212159234249619390631532884215280197398116562163591416912054250283498283282286:ℝ)*t^2
 | 1 => (4292588255452457867746544583415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(48540712754264739863473248125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-284822581780433014321892299791584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 2 => (-25761294564673283815328386620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(169240147345402109640446037500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168995475056328126570601436620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2
 | 3 => (-25761294564673283815328386620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(169240147345402109640446037500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168995475056328126570601436620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2
 | 4 => (-158509823516074146759769341195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(653883873011605469704999145625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-390022312603207240979915278695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2
 | 5 => (23189257634032530396010795208415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(73206709790897901811808228750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-303719251159013086850156550416584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 6 => (-14299291183927368623928980370231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(146743135884754869666068725000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180457478437074041762000842870231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2
 | 7 => (-150932762006986373723400244320163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(529152075911646676695254272500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-397599374112295014016284375570163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2
 | 8 => (-342218684300757412644916097445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(653415605396620234705402578750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-206313451818523975094768522445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2
 | 9 => (18336933859225980798881665520915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(149729686489797094603357850625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-298866927384206537253027420729084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 10 => (-71633082171545560928353153229084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(282954076757804797788702356875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-208896911353434995525792601979084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 11 => (1212041616412120667278300833415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(-137263829181889434597439448750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-281742035141392677121424056041584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 12 => (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 13 => (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 14 => (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 15 => (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 16 => (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 17 => (-89608143037420229925423516195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(596522461334971138757092713750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-458923993081861157814261103695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2
 | 18 => (-147147203886388936169256718108805005835399988852984731703310371112795340402035723038652641231544731738078316:ℝ)+(831885716970775099669137295625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-599385274065000519491290857483805005835399988852984731703310371112795340402035723038652641231544731738078316:ℝ)*t^2
 | 19 => (6086004132043841108287379895915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(9785251138090855791509911250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-286615997657024397562433135104084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 20 => (-14714188118659006182733924120231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(147677396583612001115227137500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180042581502342404203195899120231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2
 | 21 => (-114225287438447863476706853070163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(615340119140719164532773590625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-434306848680833524262977766820163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2
 | 22 => (-97816261060472240824121921961498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)+(525798196177240096204408899375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-370672336679457010426641611961498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)*t^2
 | 23 => (34568504503994867174355182843287840765750380609368467115784719802601883437836408583087945749716501716717714:ℝ)+(35431089422683621700163125000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-398182352781410054513989332781712159234249619390631532884215280197398116562163591416912054250283498283282286:ℝ)*t^2
 | 24 => (-4897112292830090631193130370231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(122258393857676459764243250000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-189859657328171319754736692870231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2
 | 25 => (-230230300061239520618682313695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(622695296744825172644098303125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-318301836058041867121002306195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2
 | 26 => (-269283620605715045117349169461498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)+(575709957404414873333230164375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-199204977134214206133414364461498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)*t^2
 | 27 => (27190251336947033818396602395915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(104179081271267170097466148125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-307720244861927590272542357604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 28 => (-52659940450778396484425836354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(261119400533648235216569486875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-227870053074202159969719918854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 29 => (-52659940450778396484425836354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(261119400533648235216569486875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-227870053074202159969719918854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 30 => (-193285145935890747076529952604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(297583040353310750329948440625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-87244847589089809377615802604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 31 => (8526523414165096937901342708415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(106040298346800937698914150000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-289056516939145653392047097916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | 32 => (-49939727339698339601956427445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(539461325222308356247781006250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-498592408779583048137728192445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2
 | 33 => (-49928654154717356266267428854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(299828511121162096642591888750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-230601339370263200187878326354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (25756477121251580406322598780787840765750380609368467115784719802601883437836408583087945749716501716717714:ℝ)+(-150916617951925013462074030000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-389370325398666767745956748719212159234249619390631532884215280197398116562163591416912054250283498283282286:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (4292588255452457867746544583415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(48540712754264739863473248125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-284822581780433014321892299791584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104001AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-25761294564673283815328386620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(169240147345402109640446037500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168995475056328126570601436620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-25761294564673283815328386620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(169240147345402109640446037500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168995475056328126570601436620231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A104001AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-158509823516074146759769341195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(653883873011605469704999145625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-390022312603207240979915278695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A104001AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (23189257634032530396010795208415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(73206709790897901811808228750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-303719251159013086850156550416584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-14299291183927368623928980370231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(146743135884754869666068725000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180457478437074041762000842870231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104001AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-150932762006986373723400244320163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(529152075911646676695254272500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-397599374112295014016284375570163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-342218684300757412644916097445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(653415605396620234705402578750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-206313451818523975094768522445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (18336933859225980798881665520915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(149729686489797094603357850625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-298866927384206537253027420729084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-71633082171545560928353153229084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(282954076757804797788702356875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-208896911353434995525792601979084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/128
  ·
    have bad := hs 11 (by decide) (by decide)
    change (1212041616412120667278300833415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(-137263829181889434597439448750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-281742035141392677121424056041584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/64
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104001AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/32
      ·
        have bad := hs 13 (by decide) (by decide)
        change (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_13 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/16
        ·
          have bad := hs 14 (by decide) (by decide)
          change (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A104001AngularRows.row_0_14 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/8
          ·
            have bad := hs 15 (by decide) (by decide)
            change (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A104001AngularRows.row_0_15 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (1:ℝ)/4
            ·
              have bad := hs 16 (by decide) (by decide)
              change (-294982173948969728890892291584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(146324439646353020768313328750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-280235011351031586725254862916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A104001AngularRows.row_0_16 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (1:ℝ)/2
              ·
                have bad := hs 17 (by decide) (by decide)
                change (-89608143037420229925423516195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(596522461334971138757092713750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-458923993081861157814261103695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A104001AngularRows.row_0_17 t (by linarith) (by linarith)
                linarith
              ·
                have bad := hs 18 (by decide) (by decide)
                change (-147147203886388936169256718108805005835399988852984731703310371112795340402035723038652641231544731738078316:ℝ)+(831885716970775099669137295625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-599385274065000519491290857483805005835399988852984731703310371112795340402035723038652641231544731738078316:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A104001AngularRows.row_0_18 t (by linarith) (by linarith)
                linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 19 (by decide) (by decide)
    change (6086004132043841108287379895915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(9785251138090855791509911250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-286615997657024397562433135104084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_19 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 20 (by decide) (by decide)
      change (-14714188118659006182733924120231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(147677396583612001115227137500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180042581502342404203195899120231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104001AngularRows.row_0_20 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-114225287438447863476706853070163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(615340119140719164532773590625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-434306848680833524262977766820163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 22 (by decide) (by decide)
        change (-97816261060472240824121921961498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)+(525798196177240096204408899375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-370672336679457010426641611961498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_22 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 23 (by decide) (by decide)
    change (34568504503994867174355182843287840765750380609368467115784719802601883437836408583087945749716501716717714:ℝ)+(35431089422683621700163125000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-398182352781410054513989332781712159234249619390631532884215280197398116562163591416912054250283498283282286:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_23 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 24 (by decide) (by decide)
      change (-4897112292830090631193130370231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)+(122258393857676459764243250000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-189859657328171319754736692870231796355197212759804566845601083135162352599653316079385911964716207176060581:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104001AngularRows.row_0_24 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-230230300061239520618682313695163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(622695296744825172644098303125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-318301836058041867121002306195163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 26 (by decide) (by decide)
        change (-269283620605715045117349169461498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)+(575709957404414873333230164375000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-199204977134214206133414364461498206877196221075748799523545078928272571055055898652747717750756435083496857:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_26 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 27 (by decide) (by decide)
    change (27190251336947033818396602395915162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(104179081271267170097466148125000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-307720244861927590272542357604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_27 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-52659940450778396484425836354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(261119400533648235216569486875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-227870053074202159969719918854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104001AngularRows.row_0_28 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 29 (by decide) (by decide)
        change (-52659940450778396484425836354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(261119400533648235216569486875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-227870053074202159969719918854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_29 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 30 (by decide) (by decide)
        change (-193285145935890747076529952604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(297583040353310750329948440625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-87244847589089809377615802604084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104001AngularRows.row_0_30 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 31 (by decide) (by decide)
    change (8526523414165096937901342708415162020411864103847635831506129652133928555402397700643857782567918115453964:ℝ)+(106040298346800937698914150000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-289056516939145653392047097916584837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104001AngularRows.row_0_31 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 32 (by decide) (by decide)
      change (-49939727339698339601956427445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)+(539461325222308356247781006250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-498592408779583048137728192445163826742380974954191105572518712874101931749988000108177724037309122681352220:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104001AngularRows.row_0_32 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 33 (by decide) (by decide)
      change (-49928654154717356266267428854084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)+(299828511121162096642591888750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-230601339370263200187878326354084837979588135896152364168493870347866071444597602299356142217432081884546036:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104001AngularRows.row_0_33 t (by linarith) (by linarith)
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
end Late768A104001Charts
end

section
namespace Late768A104001Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1506509:ℝ)+(-1630126:ℝ)*(-2531385:ℝ))+2*t*(-(-1111223:ℝ)*(-2531385:ℝ)+(-1630126:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3897366:ℝ)*(2323265:ℝ)+(-7083575:ℝ)*(-1619156:ℝ))+2*t*(-(3897366:ℝ)*(-1619156:ℝ)+(-7083575:ℝ)*(2323265:ℝ))+(1+t^2)*((3897366:ℝ)*tx+(-7083575:ℝ)*ty)) ≤ (6164170066086595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(-880095:ℝ)+(9321708:ℝ)*(1836895:ℝ))+2*t*(-(552029:ℝ)*(1836895:ℝ)+(9321708:ℝ)*(-880095:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 1 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1506509:ℝ)+(-1630126:ℝ)*(-2531385:ℝ))+2*t*(-(-1111223:ℝ)*(-2531385:ℝ)+(-1630126:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(89255:ℝ)+(-5479533:ℝ)*(-2374877:ℝ))+2*t*(-(3002117:ℝ)*(-2374877:ℝ)+(-5479533:ℝ)*(89255:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(342930:ℝ)+(9321708:ℝ)*(1514090:ℝ))+2*t*(-(552029:ℝ)*(1514090:ℝ)+(9321708:ℝ)*(342930:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 2 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-1506509:ℝ)+(-3306602:ℝ)*(-2531385:ℝ))+2*t*(-(-196408:ℝ)*(-2531385:ℝ)+(-3306602:ℝ)*(-1506509:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3306602:ℝ)*ty)) ≤ (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1890894:ℝ)*(-1506509:ℝ)+(-7109659:ℝ)*(-2531385:ℝ))+2*t*(-(1890894:ℝ)*(-2531385:ℝ)+(-7109659:ℝ)*(-1506509:ℝ))+(1+t^2)*((1890894:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+2*t*(-(552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 3 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-1506509:ℝ)+(-3306602:ℝ)*(-2531385:ℝ))+2*t*(-(-196408:ℝ)*(-2531385:ℝ)+(-3306602:ℝ)*(-1506509:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3306602:ℝ)*ty)) ≤ (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1890894:ℝ)*(-1506509:ℝ)+(-7109659:ℝ)*(-2531385:ℝ))+2*t*(-(1890894:ℝ)*(-2531385:ℝ)+(-7109659:ℝ)*(-1506509:ℝ))+(1+t^2)*((1890894:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+2*t*(-(552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 4 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2786143:ℝ)*(-1198025:ℝ)+(-1286298:ℝ)*(1882341:ℝ))+2*t*(-(-2786143:ℝ)*(1882341:ℝ)+(-1286298:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2786143:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-1506509:ℝ)+(-5479533:ℝ)*(-2531385:ℝ))+2*t*(-(3002117:ℝ)*(-2531385:ℝ)+(-5479533:ℝ)*(-1506509:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+2*t*(-(552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 5 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1882341:ℝ)+(-1630126:ℝ)*(-1198025:ℝ))+2*t*(-(-1111223:ℝ)*(-1198025:ℝ)+(-1630126:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(2531385:ℝ)+(-5479533:ℝ)*(-1506509:ℝ))+2*t*(-(3002117:ℝ)*(-1506509:ℝ)+(-5479533:ℝ)*(2531385:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+2*t*(-(552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 6 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-1882341:ℝ)+(-3306602:ℝ)*(-1198025:ℝ))+2*t*(-(-196408:ℝ)*(-1198025:ℝ)+(-3306602:ℝ)*(-1882341:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3306602:ℝ)*ty)) ≤ (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1890894:ℝ)*(-1882341:ℝ)+(-7109659:ℝ)*(-1198025:ℝ))+2*t*(-(1890894:ℝ)*(-1198025:ℝ)+(-7109659:ℝ)*(-1882341:ℝ))+(1+t^2)*((1890894:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+2*t*(-(552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 7 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2786143:ℝ)*(-447488:ℝ)+(-1286298:ℝ)*(2467707:ℝ))+2*t*(-(-2786143:ℝ)*(2467707:ℝ)+(-1286298:ℝ)*(-447488:ℝ))+(1+t^2)*((-2786143:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-1882341:ℝ)+(-5479533:ℝ)*(-1198025:ℝ))+2*t*(-(3002117:ℝ)*(-1198025:ℝ)+(-5479533:ℝ)*(-1882341:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+2*t*(-(552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 8 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2786143:ℝ)*(-447488:ℝ)+(-1286298:ℝ)*(2467707:ℝ))+2*t*(-(-2786143:ℝ)*(2467707:ℝ)+(-1286298:ℝ)*(-447488:ℝ))+(1+t^2)*((-2786143:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-1882341:ℝ)+(-5479533:ℝ)*(-1198025:ℝ))+2*t*(-(3002117:ℝ)*(-1198025:ℝ)+(-5479533:ℝ)*(-1882341:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2527714:ℝ)+(9321708:ℝ)*(-1163425:ℝ))+2*t*(-(552029:ℝ)*(-1163425:ℝ)+(9321708:ℝ)*(2527714:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 9 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-2467707:ℝ)+(-1630126:ℝ)*(-447488:ℝ))+2*t*(-(-1111223:ℝ)*(-447488:ℝ)+(-1630126:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(1198025:ℝ)+(-5479533:ℝ)*(-1882341:ℝ))+2*t*(-(3002117:ℝ)*(-1882341:ℝ)+(-5479533:ℝ)*(1198025:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+2*t*(-(552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 10 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-2323265:ℝ)+(-1630126:ℝ)*(1619156:ℝ))+2*t*(-(-1111223:ℝ)*(1619156:ℝ)+(-1630126:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(-447488:ℝ))+2*t*(-(3002117:ℝ)*(-447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+2*t*(-(552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 11 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1619156:ℝ)+(-1630126:ℝ)*(-2323265:ℝ))+2*t*(-(-1111223:ℝ)*(-2323265:ℝ)+(-1630126:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+2*t*(-(3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(447488:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(-2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+2*t*(-(552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(-2531385:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 12 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1619156:ℝ)+(-1630126:ℝ)*(-2323265:ℝ))+2*t*(-(-1111223:ℝ)*(-2323265:ℝ)+(-1630126:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+2*t*(-(3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(447488:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 13 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1619156:ℝ)+(-1630126:ℝ)*(-2323265:ℝ))+2*t*(-(-1111223:ℝ)*(-2323265:ℝ)+(-1630126:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+2*t*(-(3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(447488:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 14 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1619156:ℝ)+(-1630126:ℝ)*(-2323265:ℝ))+2*t*(-(-1111223:ℝ)*(-2323265:ℝ)+(-1630126:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+2*t*(-(3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(447488:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 15 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1619156:ℝ)+(-1630126:ℝ)*(-2323265:ℝ))+2*t*(-(-1111223:ℝ)*(-2323265:ℝ)+(-1630126:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+2*t*(-(3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(447488:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 16 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1619156:ℝ)+(-1630126:ℝ)*(-2323265:ℝ))+2*t*(-(-1111223:ℝ)*(-2323265:ℝ)+(-1630126:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+2*t*(-(3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(447488:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 17 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2786143:ℝ)*(-2531385:ℝ)+(-1286298:ℝ)*(1506509:ℝ))+2*t*(-(-2786143:ℝ)*(1506509:ℝ)+(-1286298:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2786143:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-1619156:ℝ)+(-5479533:ℝ)*(-2323265:ℝ))+2*t*(-(3002117:ℝ)*(-2323265:ℝ)+(-5479533:ℝ)*(-1619156:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 18 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-3488455:ℝ)*(-2531385:ℝ)+(-2739667:ℝ)*(1506509:ℝ))+2*t*(-(-3488455:ℝ)*(1506509:ℝ)+(-2739667:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3488455:ℝ)*tx+(-2739667:ℝ)*ty)) ≤ (6473894266729408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-1619156:ℝ)+(-5479533:ℝ)*(-2323265:ℝ))+2*t*(-(3002117:ℝ)*(-2323265:ℝ)+(-5479533:ℝ)*(-1619156:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 19 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1198025:ℝ)+(-1630126:ℝ)*(-1882341:ℝ))+2*t*(-(-1111223:ℝ)*(-1882341:ℝ)+(-1630126:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(342930:ℝ)+(-5479533:ℝ)*(-1514090:ℝ))+2*t*(-(3002117:ℝ)*(-1514090:ℝ)+(-5479533:ℝ)*(342930:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(89255:ℝ)+(9321708:ℝ)*(2374877:ℝ))+2*t*(-(552029:ℝ)*(2374877:ℝ)+(9321708:ℝ)*(89255:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 20 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-1198025:ℝ)+(-3306602:ℝ)*(-1882341:ℝ))+2*t*(-(-196408:ℝ)*(-1882341:ℝ)+(-3306602:ℝ)*(-1198025:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3306602:ℝ)*ty)) ≤ (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1890894:ℝ)*(-1198025:ℝ)+(-7109659:ℝ)*(-1882341:ℝ))+2*t*(-(1890894:ℝ)*(-1882341:ℝ)+(-7109659:ℝ)*(-1198025:ℝ))+(1+t^2)*((1890894:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+2*t*(-(552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 21 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2786143:ℝ)*(-1506509:ℝ)+(-1286298:ℝ)*(2531385:ℝ))+2*t*(-(-2786143:ℝ)*(2531385:ℝ)+(-1286298:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2786143:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-1198025:ℝ)+(-5479533:ℝ)*(-1882341:ℝ))+2*t*(-(3002117:ℝ)*(-1882341:ℝ)+(-5479533:ℝ)*(-1198025:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+2*t*(-(552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 22 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2377232:ℝ)*(-1506509:ℝ)+(-1109541:ℝ)*(2531385:ℝ))+2*t*(-(-2377232:ℝ)*(2531385:ℝ)+(-1109541:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2377232:ℝ)*tx+(-1109541:ℝ)*ty)) ≤ (3764983259990658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-1198025:ℝ)+(-5479533:ℝ)*(-1882341:ℝ))+2*t*(-(3002117:ℝ)*(-1882341:ℝ)+(-5479533:ℝ)*(-1198025:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+2*t*(-(552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 23 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-2531385:ℝ)+(-1630126:ℝ)*(-1506509:ℝ))+2*t*(-(-1111223:ℝ)*(-1506509:ℝ)+(-1630126:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3897366:ℝ)*(1882341:ℝ)+(-7083575:ℝ)*(-1198025:ℝ))+2*t*(-(3897366:ℝ)*(-1198025:ℝ)+(-7083575:ℝ)*(1882341:ℝ))+(1+t^2)*((3897366:ℝ)*tx+(-7083575:ℝ)*ty)) ≤ (6164170066086595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+2*t*(-(552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 24 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-2531385:ℝ)+(-3306602:ℝ)*(-1506509:ℝ))+2*t*(-(-196408:ℝ)*(-1506509:ℝ)+(-3306602:ℝ)*(-2531385:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3306602:ℝ)*ty)) ≤ (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1890894:ℝ)*(-2531385:ℝ)+(-7109659:ℝ)*(-1506509:ℝ))+2*t*(-(1890894:ℝ)*(-1506509:ℝ)+(-7109659:ℝ)*(-2531385:ℝ))+(1+t^2)*((1890894:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+2*t*(-(552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 25 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2786143:ℝ)*(-1619156:ℝ)+(-1286298:ℝ)*(2323265:ℝ))+2*t*(-(-2786143:ℝ)*(2323265:ℝ)+(-1286298:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2786143:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-2531385:ℝ)+(-5479533:ℝ)*(-1506509:ℝ))+2*t*(-(3002117:ℝ)*(-1506509:ℝ)+(-5479533:ℝ)*(-2531385:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1514090:ℝ)+(9321708:ℝ)*(342930:ℝ))+2*t*(-(552029:ℝ)*(342930:ℝ)+(9321708:ℝ)*(1514090:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 26 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2377232:ℝ)*(-1619156:ℝ)+(-1109541:ℝ)*(2323265:ℝ))+2*t*(-(-2377232:ℝ)*(2323265:ℝ)+(-1109541:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2377232:ℝ)*tx+(-1109541:ℝ)*ty)) ≤ (3764983259990658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-2531385:ℝ)+(-5479533:ℝ)*(-1506509:ℝ))+2*t*(-(3002117:ℝ)*(-1506509:ℝ)+(-5479533:ℝ)*(-2531385:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(-1198025:ℝ))+2*t*(-(552029:ℝ)*(-1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 27 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-2323265:ℝ)+(-1630126:ℝ)*(-1619156:ℝ))+2*t*(-(-1111223:ℝ)*(-1619156:ℝ)+(-1630126:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(1506509:ℝ)+(-5479533:ℝ)*(-2531385:ℝ))+2*t*(-(3002117:ℝ)*(-2531385:ℝ)+(-5479533:ℝ)*(1506509:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+2*t*(-(552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 28 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-2467707:ℝ)+(-1630126:ℝ)*(447488:ℝ))+2*t*(-(-1111223:ℝ)*(447488:ℝ)+(-1630126:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-2323265:ℝ)+(-5479533:ℝ)*(-1619156:ℝ))+2*t*(-(3002117:ℝ)*(-1619156:ℝ)+(-5479533:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+2*t*(-(552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 29 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-2467707:ℝ)+(-1630126:ℝ)*(447488:ℝ))+2*t*(-(-1111223:ℝ)*(447488:ℝ)+(-1630126:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-2323265:ℝ)+(-5479533:ℝ)*(-1619156:ℝ))+2*t*(-(3002117:ℝ)*(-1619156:ℝ)+(-5479533:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+2*t*(-(552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 30 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-2467707:ℝ)+(-1630126:ℝ)*(447488:ℝ))+2*t*(-(-1111223:ℝ)*(447488:ℝ)+(-1630126:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-2323265:ℝ)+(-5479533:ℝ)*(-1619156:ℝ))+2*t*(-(3002117:ℝ)*(-1619156:ℝ)+(-5479533:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(-2531385:ℝ))+2*t*(-(552029:ℝ)*(-2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 31 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-447488:ℝ)+(-1630126:ℝ)*(-2467707:ℝ))+2*t*(-(-1111223:ℝ)*(-2467707:ℝ)+(-1630126:ℝ)*(-447488:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(1619156:ℝ)+(-5479533:ℝ)*(-2323265:ℝ))+2*t*(-(3002117:ℝ)*(-2323265:ℝ)+(-5479533:ℝ)*(1619156:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+2*t*(-(552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 32 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2786143:ℝ)*(-1882341:ℝ)+(-1286298:ℝ)*(1198025:ℝ))+2*t*(-(-2786143:ℝ)*(1198025:ℝ)+(-1286298:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2786143:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+2*t*(-(3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(-447488:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+2*t*(-(552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 33 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1111223:ℝ)*(-1882341:ℝ)+(-1630126:ℝ)*(1198025:ℝ))+2*t*(-(-1111223:ℝ)*(1198025:ℝ)+(-1630126:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1111223:ℝ)*tx+(-1630126:ℝ)*ty)) ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002117:ℝ)*(-447488:ℝ)+(-5479533:ℝ)*(-2467707:ℝ))+2*t*(-(3002117:ℝ)*(-2467707:ℝ)+(-5479533:ℝ)*(-447488:ℝ))+(1+t^2)*((3002117:ℝ)*tx+(-5479533:ℝ)*ty)) ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+2*t*(-(552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A104001Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (40240446644803:ℝ) (9458619503230:ℝ) (14224629110341:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3897366:ℝ) (-7083575:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6164170066086595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A104001Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A104001Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21551099675063:ℝ) (5517829406:ℝ) (7648827787060:ℝ) (-196408:ℝ) (-3306602:ℝ) (1890894:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A104001Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21551099675063:ℝ) (5517829406:ℝ) (7648827787060:ℝ) (-196408:ℝ) (-3306602:ℝ) (1890894:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A104001Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (25261537693602:ℝ) (19128379604085:ℝ) (-2786143:ℝ) (-1286298:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A104001Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A104001Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21551099675063:ℝ) (5517829406:ℝ) (7648827787060:ℝ) (-196408:ℝ) (-3306602:ℝ) (1890894:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A104001Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (25261537693602:ℝ) (19128379604085:ℝ) (-2786143:ℝ) (-1286298:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A104001Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (25261537693602:ℝ) (19128379604085:ℝ) (-2786143:ℝ) (-1286298:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A104001Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A104001Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A104001Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (-2531385:ℝ) (1506509:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A104001Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A104001Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A104001Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A104001Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A104001Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A104001Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (25261537693602:ℝ) (19128379604085:ℝ) (-2786143:ℝ) (-1286298:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A104001Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (31005983246797:ℝ) (27339905166554:ℝ) (-3488455:ℝ) (-2739667:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (6473894266729408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A104001Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A104001Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21551099675063:ℝ) (5517829406:ℝ) (7648827787060:ℝ) (-196408:ℝ) (-3306602:ℝ) (1890894:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A104001Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (25261537693602:ℝ) (19128379604085:ℝ) (-2786143:ℝ) (-1286298:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A104001Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (21547363743567:ℝ) (16357093090953:ℝ) (-2377232:ℝ) (-1109541:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (3764983259990658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A104001Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (40240446644803:ℝ) (9458619503230:ℝ) (14224629110341:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3897366:ℝ) (-7083575:ℝ) (552029:ℝ) (9321708:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6164170066086595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A104001Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21551099675063:ℝ) (5517829406:ℝ) (7648827787060:ℝ) (-196408:ℝ) (-3306602:ℝ) (1890894:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A104001Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (25261537693602:ℝ) (19128379604085:ℝ) (-2786143:ℝ) (-1286298:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A104001Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (21547363743567:ℝ) (16357093090953:ℝ) (-2377232:ℝ) (-1109541:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (3764983259990658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A104001Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A104001Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_29 (t tx ty : ℝ) (h : support_0 29 t tx ty) : Late768A104001Charts.poly_0 29 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_30 (t tx ty : ℝ) (h : support_0 30 t tx ty) : Late768A104001Charts.poly_0 30 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_31 (t tx ty : ℝ) (h : support_0 31 t tx ty) : Late768A104001Charts.poly_0 31 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_32 (t tx ty : ℝ) (h : support_0 32 t tx ty) : Late768A104001Charts.poly_0 32 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (25261537693602:ℝ) (19128379604085:ℝ) (-2786143:ℝ) (-1286298:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_33 (t tx ty : ℝ) (h : support_0 33 t tx ty) : Late768A104001Charts.poly_0 33 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009719178293:ℝ) (9458619503230:ℝ) (10982812075601:ℝ) (-1111223:ℝ) (-1630126:ℝ) (3002117:ℝ) (-5479533:ℝ) (552029:ℝ) (9321708:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104001Charts.poly_0]
  norm_num at q ⊢
  nlinarith
#print axioms row_0_0
end Late768A104001Raw
end

section
namespace Late768A104001CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2786143:ℝ)*x+(-1286298:ℝ)*y ≤ (4403906697490658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_1 (x y : ℝ) : Prop := (-2377232:ℝ)*x+(-1109541:ℝ)*y ≤ (3764983259990658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_2 (x y : ℝ) : Prop := (-3488455:ℝ)*x+(-2739667:ℝ)*y ≤ (6473894266729408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_3 (x y : ℝ) : Prop := (-1111223:ℝ)*x+(-1630126:ℝ)*y ≤ (2748997040720970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_4 (x y : ℝ) : Prop := (-196408:ℝ)*x+(-3306602:ℝ)*y ≤ (4195170160650970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_5 (x y : ℝ) : Prop := (1890894:ℝ)*x+(-7109659:ℝ)*y ≤ (7474254790090658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_6 (x y : ℝ) : Prop := (3002117:ℝ)*x+(-5479533:ℝ)*y ≤ (4765343783351908260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_7 (x y : ℝ) : Prop := (3897366:ℝ)*x+(-7083575:ℝ)*y ≤ (6164170066086595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_8 (x y : ℝ) : Prop := (552029:ℝ)*x+(9321708:ℝ)*y ≤ (905578351928783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap (j : Nat) (x y : ℝ) : Prop :=
 match j with
 | 0 => cap_0 x y
 | 1 => cap_1 x y
 | 2 => cap_2 x y
 | 3 => cap_3 x y
 | 4 => cap_4 x y
 | 5 => cap_5 x y
 | 6 => cap_6 x y
 | 7 => cap_7 x y
 | 8 => cap_8 x y
 | _ => True
def xx (h k i : Nat) (t tx : ℝ) : ℝ := let p := coord h k i; ((1-t^2)*(p.1:ℝ)-2*t*(p.2:ℝ))/(1+t^2)+tx
def yy (h k i : Nat) (t ty : ℝ) : ℝ := let p := coord h k i; (2*t*(p.1:ℝ)+(1-t^2)*(p.2:ℝ))/(1+t^2)+ty
def caps (ids : List Nat) (h k : Nat) (t tx ty : ℝ) : Prop := ∀ c ∈ ids, ∀ i : Fin 10, cap c (xx h k i t tx) (yy h k i t ty)
def ids_0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104001Raw.support_0 0 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 7 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104001Raw.support_0 1 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104001Raw.support_0 2 t tx ty := by
  have h0 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104001Raw.support_0 3 t tx ty := by
  have h0 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104001Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A104001Raw.support_0 5 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A104001Raw.support_0 6 t tx ty := by
  have h0 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A104001Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A104001Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A104001Raw.support_0 9 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A104001Raw.support_0 10 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104001Raw.support_0 11 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104001Raw.support_0 12 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104001Raw.support_0 13 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104001Raw.support_0 14 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104001Raw.support_0 15 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104001Raw.support_0 16 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104001Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104001Raw.support_0 18 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A104001Raw.support_0 19 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A104001Raw.support_0 20 t tx ty := by
  have h0 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A104001Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A104001Raw.support_0 22 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A104001Raw.support_0 23 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A104001Raw.support_0 24 t tx ty := by
  have h0 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A104001Raw.support_0 25 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A104001Raw.support_0 26 t tx ty := by
  have h0 := hc 1 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A104001Raw.support_0 27 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A104001Raw.support_0 28 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_29 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A104001Raw.support_0 29 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_30 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A104001Raw.support_0 30 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_31 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A104001Raw.support_0 31 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_32 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A104001Raw.support_0 32 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
theorem row_0_33 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A104001Raw.support_0 33 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 8 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_8,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104001Raw.support_0]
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
end Late768A104001CapRows
end

section
namespace Late768A104001Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A104001CapRows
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
end Late768A104001Position
end

section
namespace Late768A104001Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A104001CapRows Late768A104001Position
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
end Late768A104001Container

end

section
namespace Late768A104001Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A104001Charts.hand_0 j = hand → Late768A104001Charts.quarter_0 j = quarter → Late768A104001Raw.support_0 j t tx ty) : False := by
  apply Late768A104001Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 34 := by
    by_contra hn
    have hout : Late768A104001Charts.hand_0 j = 99 := by
      unfold Late768A104001Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A104001Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A104001Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A104001Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A104001Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A104001Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A104001Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A104001Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A104001Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A104001Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A104001Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A104001Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A104001Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A104001Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A104001Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A104001Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A104001Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A104001Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A104001Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A104001Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A104001Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A104001Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A104001Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A104001Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A104001Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A104001Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A104001Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A104001Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A104001Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A104001Raw.row_0_28 t tx ty (hs 28 hj hk)
  case «29» => exact Late768A104001Raw.row_0_29 t tx ty (hs 29 hj hk)
  case «30» => exact Late768A104001Raw.row_0_30 t tx ty (hs 30 hj hk)
  case «31» => exact Late768A104001Raw.row_0_31 t tx ty (hs 31 hj hk)
  case «32» => exact Late768A104001Raw.row_0_32 t tx ty (hs 32 hj hk)
  case «33» => exact Late768A104001Raw.row_0_33 t tx ty (hs 33 hj hk)
end Late768A104001Terminal
end

section
namespace Late768A104001Exclusion
open FifthStrict FifthStrict.CircleChart Late768A104001CapRows Late768A104001Container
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
  apply Late768A104001Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A104001Charts.hand_0 j) (Late768A104001Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 34 := by
    by_contra hn
    have hout : Late768A104001Charts.hand_0 j = 99 := by
      unfold Late768A104001Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «29» => exact row_0_29 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «30» => exact row_0_30 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «31» => exact row_0_31 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «32» => exact row_0_32 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
  case «33» => exact row_0_33 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104001Charts.hand_0,Late768A104001Charts.quarter_0] using hrow)
end Late768A104001Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A104001CapRows Late768A104001Container
open scoped ENNReal
namespace FifthLate768A104001
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A104001Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  unfold FifthLate768A104001Caps.budget
  linarith
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FifthLate768A104001Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104001Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104001Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104001Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104001Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104001Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104001Caps.cap_6 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104001Caps.cap_7 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104001Caps.cap_8 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A104001
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A104001
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A104001Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A104001
end
