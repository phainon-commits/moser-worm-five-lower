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
namespace FifthLate768A104002
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30631, 2, 0], SHA256 798d14e44737bf0b4997a82c36a6146ae2c6da50e2baba79ae3f80a5361cd898
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-7521604048841213/36028797018963968), (-7495083249788421/36028797018963968), (-28223790865289107/72057594037927936), (-28099562535973075/72057594037927936)⟩, ⟨(2390572352188829/36028797018963968), (4827647749774801/72057594037927936), (232221054589801/9007199254740992), (1991922277074063/72057594037927936)⟩, ⟨(-31185695818479727/72057594037927936), (-31137980079752723/72057594037927936), (3980419317284629/72057594037927936), (514234133321191/9007199254740992)⟩, ⟨(-14318965443503465/36028797018963968), (-28486513230318673/72057594037927936), (3873009845275647/72057594037927936), (3963882700589563/72057594037927936)⟩, ⟨(-26910546280228045/72057594037927936), (-26760042719435465/72057594037927936), (-20083532650004167/72057594037927936), (-9996823337866199/36028797018963968)⟩, ⟨(-2933461048589509/72057594037927936), (-695537262372705/18014398509481984), (-21497999112905117/72057594037927936), (-21408914659653789/72057594037927936)⟩, ⟨(1599449106801379/72057594037927936), (874923632744665/36028797018963968), (2088387406554465/72057594037927936), (2180061767813133/72057594037927936)⟩, ⟨(-34900181299241953/72057594037927936), (-34755129746273433/72057594037927936), (-2984862051248927/72057594037927936), (-2946515075603681/72057594037927936)⟩, ⟨(24470453132859279/72057594037927936), (769297077744887/2251799813685248), (-6487245522462545/72057594037927936), (-1612737995272199/18014398509481984)⟩, ⟨(14032607114064147/36028797018963968), (14105132890548407/36028797018963968), (17994845155561/4503599627370496), (163132249067111/36028797018963968)⟩, ⟨(-31307422005981523/72057594037927936), (-15580184325502209/36028797018963968), (3792354427974091/72057594037927936), (14955656130265/281474976710656)⟩]
def points : Fin 9 → PQ := ![((-1/2), (0)), ((-4823243/10000000), (-408911/10000000)), ((-3713701/10000000), (-110987/400000)), ((-416713/2000000), (-3897351/10000000)), ((3395957/10000000), (-895249/10000000)), ((4999999/10000000), (0)), ((221967/10000000), (144911/5000000)), ((-3974311/10000000), (33593/625000)), ((-1080397/2500000), (8627/156250))]
def triangles : Fin 9 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,9,1⟩, ⟨0,9,2⟩, ⟨0,9,1⟩, ⟨0,9,1⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,10⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,10,1⟩, ⟨0,10,1⟩, ⟨0,10,1⟩, ⟨0,2,10⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,8,4⟩, ⟨0,1,4⟩, ⟨0,8,4⟩, ⟨0,1,4⟩], ![⟨0,1,5⟩, ⟨0,1,4⟩, ⟨0,5,4⟩, ⟨0,1,4⟩], ![⟨0,5,4⟩, ⟨0,1,4⟩, ⟨0,1,4⟩, ⟨0,1,4⟩]]
def cert (j : Fin 9) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A104002
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A104002
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-13811964224234046,-13770788456212374),(-7458325369301768,-7334798065236749),(-14217225949385269,-14073110761309414),(-8901160930904380,-8818526913611285),(-3417015353110497,-3272900165034642),(-1339477174419162,-1319120378695543)]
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
end FifthLate768A104002
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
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
theorem core0_val2 : core0 2 = (⟨(-3713701/10000000),(-110987/400000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-3713701/10000000),(-110987/400000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(-416713/2000000),(-3897351/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((-416713/2000000),(-3897351/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(3395957/10000000),(-895249/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((3395957/10000000),(-895249/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val6 : core0 6 = (⟨(221967/10000000),(144911/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 6 = ((221967/10000000),(144911/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val7 : core0 7 = (⟨(-3974311/10000000),(33593/625000)⟩ : ℂ) := by
  unfold core0
  rw [show points 7 = ((-3974311/10000000),(33593/625000)) by decide +kernel]
  norm_num [plane]
theorem core0_val8 : core0 8 = (⟨(-1080397/2500000),(8627/156250)⟩ : ℂ) := by
  unfold core0
  rw [show points 8 = ((-1080397/2500000),(8627/156250)) by decide +kernel]
  norm_num [plane]
end FifthLate768A104002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104002Cap00_u_eq : (core0 0-core0 2) = plane ((-1286299/10000000),(110987/400000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104002Cap00_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A104002Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104002Cap00_base_a : cross (core0 0-core0 2) (core0 2) = (110987/800000) := by
  rw [Late768A104002Cap00_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104002Cap00_base_b : cross (core0 0-core0 2) (core0 0) = (110987/800000) := by
  rw [Late768A104002Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A104002Cap00_scale (x : ℂ) : (-2774675:ℝ)*(10000000*x.re)+(-1286299:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A104002Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104002Cap00_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 7,core0 8,core0 0]
private theorem Late768A104002Cap00_cond : FanConditions Late768A104002Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104002Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104002Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104002Cap00_area_val : shoelace Late768A104002Cap00_chain = (47751915965871/200000000000000) := by
  norm_num [shoelace,Late768A104002Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104002Cap00_in_half : ∀ p ∈ Late768A104002Cap00_chain, cross (core0 0-core0 2) p ≤ (110987/800000) := by
  intro p hp; simp only [Late768A104002Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104002Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2774675:ℝ)*(10000000*x.re)+(-1286299:ℝ)*(10000000*x.im) ≤ (4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104002Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104002Cap00_chain at hp
    simp only [Late768A104002Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104002Cap00_chain Late768A104002Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A104002Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104002Cap00_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap00_chain])
  have g := CapGeometry.straight_cap Late768A104002Cap00_dir Late768A104002Cap00_base_a Late768A104002Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A104002Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47751915965871/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104002Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A104002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104002Cap01_u_eq : (core0 1-core0 2) = plane ((-554771/5000000),(591441/2500000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104002Cap01_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A104002Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104002Cap01_base_a : cross (core0 1-core0 2) (core0 2) = (5932179290707/50000000000000) := by
  rw [Late768A104002Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104002Cap01_base_b : cross (core0 1-core0 2) (core0 1) = (5932179290707/50000000000000) := by
  rw [Late768A104002Cap01_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A104002Cap01_scale (x : ℂ) : (-2365764:ℝ)*(10000000*x.re)+(-1109542:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A104002Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104002Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1]
private theorem Late768A104002Cap01_cond : FanConditions Late768A104002Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 9 at h2
    interval_cases i <;> norm_num [Late768A104002Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 9 at h2
    have ub : i < 8 := by omega
    interval_cases i <;> norm_num [Late768A104002Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104002Cap01_area_val : shoelace Late768A104002Cap01_chain = (9557490909457/40000000000000) := by
  norm_num [shoelace,Late768A104002Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104002Cap01_in_half : ∀ p ∈ Late768A104002Cap01_chain, cross (core0 1-core0 2) p ≤ (5932179290707/50000000000000) := by
  intro p hp; simp only [Late768A104002Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104002Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2365764:ℝ)*(10000000*x.re)+(-1109542:ℝ)*(10000000*x.im) ≤ (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104002Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104002Cap01_chain at hp
    simp only [Late768A104002Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104002Cap01_chain Late768A104002Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A104002Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104002Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap01_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap01_chain])
  have g := CapGeometry.straight_cap Late768A104002Cap01_dir Late768A104002Cap01_base_a Late768A104002Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A104002Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9557490909457/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104002Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A104002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104002Cap02_u_eq : (core0 1-core0 3) = plane ((-1369839/5000000),(87211/250000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104002Cap02_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A104002Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104002Cap02_base_a : cross (core0 1-core0 3) (core0 3) = (8972939140789/50000000000000) := by
  rw [Late768A104002Cap02_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A104002Cap02_base_b : cross (core0 1-core0 3) (core0 1) = (8972939140789/50000000000000) := by
  rw [Late768A104002Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A104002Cap02_scale (x : ℂ) : (-3488440:ℝ)*(10000000*x.re)+(-2739678:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A104002Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104002Cap02_chain := [core0 3,core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1]
private theorem Late768A104002Cap02_cond : FanConditions Late768A104002Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104002Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104002Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104002Cap02_area_val : shoelace Late768A104002Cap02_chain = (45176593657773/200000000000000) := by
  norm_num [shoelace,Late768A104002Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104002Cap02_in_half : ∀ p ∈ Late768A104002Cap02_chain, cross (core0 1-core0 3) p ≤ (8972939140789/50000000000000) := by
  intro p hp; simp only [Late768A104002Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104002Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3488440:ℝ)*(10000000*x.re)+(-2739678:ℝ)*(10000000*x.im) ≤ (6455340811719408260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104002Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104002Cap02_chain at hp
    simp only [Late768A104002Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104002Cap02_chain Late768A104002Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A104002Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104002Cap02_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap02_chain])
  have g := CapGeometry.straight_cap Late768A104002Cap02_dir Late768A104002Cap02_base_a Late768A104002Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A104002Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((45176593657773/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104002Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A104002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104002Cap03_u_eq : (core0 2-core0 3) = plane ((-203767/1250000),(280669/2500000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104002Cap03_dir : (core0 2-core0 3) ≠ 0 := by
  rw [Late768A104002Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104002Cap03_base_a : cross (core0 2-core0 3) (core0 3) = (2173095147419/25000000000000) := by
  rw [Late768A104002Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A104002Cap03_base_b : cross (core0 2-core0 3) (core0 2) = (2173095147419/25000000000000) := by
  rw [Late768A104002Cap03_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104002Cap03_scale (x : ℂ) : (-1122676:ℝ)*(10000000*x.re)+(-1630136:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [Late768A104002Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104002Cap03_chain := [core0 3,core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1,core0 2]
private theorem Late768A104002Cap03_cond : FanConditions Late768A104002Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 9 at h2
    interval_cases i <;> norm_num [Late768A104002Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 9 at h2
    have ub : i < 8 := by omega
    interval_cases i <;> norm_num [Late768A104002Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104002Cap03_area_val : shoelace Late768A104002Cap03_chain = (9557490909457/40000000000000) := by
  norm_num [shoelace,Late768A104002Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104002Cap03_in_half : ∀ p ∈ Late768A104002Cap03_chain, cross (core0 2-core0 3) p ≤ (2173095147419/25000000000000) := by
  intro p hp; simp only [Late768A104002Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104002Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1122676:ℝ)*(10000000*x.re)+(-1630136:ℝ)*(10000000*x.im) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104002Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104002Cap03_chain at hp
    simp only [Late768A104002Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104002Cap03_chain Late768A104002Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A104002Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104002Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap03_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap03_chain])
  have g := CapGeometry.straight_cap Late768A104002Cap03_dir Late768A104002Cap03_base_a Late768A104002Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A104002Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9557490909457/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104002Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A104002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104002Cap04_u_eq : (core0 2-core0 4) = plane ((-3554829/5000000),(-939713/5000000)) := by
  rw [core0_val2,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104002Cap04_dir : (core0 2-core0 4) ≠ 0 := by
  rw [Late768A104002Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104002Cap04_base_a : cross (core0 2-core0 4) (core0 4) = (3186841023881/25000000000000) := by
  rw [Late768A104002Cap04_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A104002Cap04_base_b : cross (core0 2-core0 4) (core0 2) = (3186841023881/25000000000000) := by
  rw [Late768A104002Cap04_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A104002Cap04_scale (x : ℂ) : (1879426:ℝ)*(10000000*x.re)+(-7109658:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 4) x := by
  rw [Late768A104002Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104002Cap04_chain := [core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1,core0 2]
private theorem Late768A104002Cap04_cond : FanConditions Late768A104002Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104002Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104002Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104002Cap04_area_val : shoelace Late768A104002Cap04_chain = (36741892160541/200000000000000) := by
  norm_num [shoelace,Late768A104002Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104002Cap04_in_half : ∀ p ∈ Late768A104002Cap04_chain, cross (core0 2-core0 4) p ≤ (3186841023881/25000000000000) := by
  intro p hp; simp only [Late768A104002Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104002Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (1879426:ℝ)*(10000000*x.re)+(-7109658:ℝ)*(10000000*x.im) ≤ (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104002Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104002Cap04_chain at hp
    simp only [Late768A104002Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104002Cap04_chain Late768A104002Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A104002Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104002Cap04_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap04_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap04_chain])
  have g := CapGeometry.straight_cap Late768A104002Cap04_dir Late768A104002Cap04_base_a Late768A104002Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A104002Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((36741892160541/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104002Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A104002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104002Cap05_u_eq : (core0 3-core0 4) = plane ((-2739761/5000000),(-1501051/5000000)) := by
  rw [core0_val3,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104002Cap05_dir : (core0 3-core0 4) ≠ 0 := by
  rw [Late768A104002Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104002Cap05_base_a : cross (core0 3-core0 4) (core0 4) = (943784118287/6250000000000) := by
  rw [Late768A104002Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A104002Cap05_base_b : cross (core0 3-core0 4) (core0 3) = (943784118287/6250000000000) := by
  rw [Late768A104002Cap05_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A104002Cap05_scale (x : ℂ) : (3002102:ℝ)*(10000000*x.re)+(-5479522:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 3-core0 4) x := by
  rw [Late768A104002Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104002Cap05_chain := [core0 4,core0 5,core0 6,core0 7,core0 8,core0 0,core0 1,core0 2,core0 3]
private theorem Late768A104002Cap05_cond : FanConditions Late768A104002Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 9 at h2
    interval_cases i <;> norm_num [Late768A104002Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 9 at h2
    have ub : i < 8 := by omega
    interval_cases i <;> norm_num [Late768A104002Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104002Cap05_area_val : shoelace Late768A104002Cap05_chain = (9557490909457/40000000000000) := by
  norm_num [shoelace,Late768A104002Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104002Cap05_in_half : ∀ p ∈ Late768A104002Cap05_chain, cross (core0 3-core0 4) p ≤ (943784118287/6250000000000) := by
  intro p hp; simp only [Late768A104002Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104002Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3002102:ℝ)*(10000000*x.re)+(-5479522:ℝ)*(10000000*x.im) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104002Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104002Cap05_chain at hp
    simp only [Late768A104002Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104002Cap05_chain Late768A104002Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A104002Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104002Cap05_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap05_chain])
  have memB : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap05_chain])
  have g := CapGeometry.straight_cap Late768A104002Cap05_dir Late768A104002Cap05_base_a Late768A104002Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A104002Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9557490909457/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104002Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A104002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104002Cap06_u_eq : (core0 5-core0 7) = plane ((897431/1000000),(-33593/625000)) := by
  rw [core0_val5,core0_val7]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104002Cap06_dir : (core0 5-core0 7) ≠ 0 := by
  rw [Late768A104002Cap06_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104002Cap06_base_a : cross (core0 5-core0 7) (core0 7) = (167964966407/6250000000000) := by
  rw [Late768A104002Cap06_u_eq,core0_val7]; norm_num [plane,cross]
private theorem Late768A104002Cap06_base_b : cross (core0 5-core0 7) (core0 5) = (167964966407/6250000000000) := by
  rw [Late768A104002Cap06_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A104002Cap06_scale (x : ℂ) : (537488:ℝ)*(10000000*x.re)+(8974310:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 5-core0 7) x := by
  rw [Late768A104002Cap06_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104002Cap06_chain := [core0 7,core0 8,core0 0,core0 1,core0 2,core0 3,core0 4,core0 5]
private theorem Late768A104002Cap06_cond : FanConditions Late768A104002Cap06_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A104002Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A104002Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104002Cap06_area_val : shoelace Late768A104002Cap06_chain = (47754636938081/200000000000000) := by
  norm_num [shoelace,Late768A104002Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104002Cap06_in_half : ∀ p ∈ Late768A104002Cap06_chain, cross (core0 5-core0 7) p ≤ (167964966407/6250000000000) := by
  intro p hp; simp only [Late768A104002Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104002Cap06_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_6 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (537488:ℝ)*(10000000*x.re)+(8974310:ℝ)*(10000000*x.im) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104002Cap06_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104002Cap06_chain at hp
    simp only [Late768A104002Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104002Cap06_chain Late768A104002Cap06_cond (convex_convexHull ℝ {x | x ∈ Late768A104002Cap06_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104002Cap06_area_val] at flo
  have memA : core0 7 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap06_chain])
  have memB : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap06_chain])
  have g := CapGeometry.straight_cap Late768A104002Cap06_dir Late768A104002Cap06_base_a Late768A104002Cap06_base_b (CapGeometry.support_of_vertices _ _ Late768A104002Cap06_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47754636938081/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104002Cap06_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_6
end FifthLate768A104002Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A104002 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A104002Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A104002Cap07_u_eq : (core0 5-core0 8) = plane ((9321587/10000000),(-8627/156250)) := by
  rw [core0_val5,core0_val8]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A104002Cap07_dir : (core0 5-core0 8) ≠ 0 := by
  rw [Late768A104002Cap07_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A104002Cap07_base_a : cross (core0 5-core0 8) (core0 8) = (43134991373/1562500000000) := by
  rw [Late768A104002Cap07_u_eq,core0_val8]; norm_num [plane,cross]
private theorem Late768A104002Cap07_base_b : cross (core0 5-core0 8) (core0 5) = (43134991373/1562500000000) := by
  rw [Late768A104002Cap07_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A104002Cap07_scale (x : ℂ) : (552128:ℝ)*(10000000*x.re)+(9321587:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 5-core0 8) x := by
  rw [Late768A104002Cap07_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A104002Cap07_chain := [core0 8,core0 0,core0 1,core0 2,core0 3,core0 4,core0 5]
private theorem Late768A104002Cap07_cond : FanConditions Late768A104002Cap07_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A104002Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A104002Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,cross]
private theorem Late768A104002Cap07_area_val : shoelace Late768A104002Cap07_chain = (9539872723261/40000000000000) := by
  norm_num [shoelace,Late768A104002Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,Finset.sum_range_succ,cross]
private theorem Late768A104002Cap07_in_half : ∀ p ∈ Late768A104002Cap07_chain, cross (core0 5-core0 8) p ≤ (43134991373/1562500000000) := by
  intro p hp; simp only [Late768A104002Cap07_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A104002Cap07_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7, core0_val8,plane,cross]

theorem cap_7 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (552128:ℝ)*(10000000*x.re)+(9321587:ℝ)*(10000000*x.im) ≤ (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A104002Cap07_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A104002Cap07_chain at hp
    simp only [Late768A104002Cap07_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A104002Cap07_chain Late768A104002Cap07_cond (convex_convexHull ℝ {x | x ∈ Late768A104002Cap07_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A104002Cap07_area_val] at flo
  have memA : core0 8 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap07_chain])
  have memB : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A104002Cap07_chain])
  have g := CapGeometry.straight_cap Late768A104002Cap07_dir Late768A104002Cap07_base_a Late768A104002Cap07_base_b (CapGeometry.support_of_vertices _ _ Late768A104002Cap07_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9539872723261/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A104002Cap07_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_7
end FifthLate768A104002Caps
end

section
namespace Late768A104002OuterData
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
-- source cell 270, route 8951-0-8, SHA256 798d14e44737bf0b4997a82c36a6146ae2c6da50e2baba79ae3f80a5361cd898, outer precision 32
def data_0_0 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-1122676, -1630136, 1879426, -7109658, 537488, 8974310, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-1122676, -1630136, 1879426, -7109658, 537488, 8974310, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2365764, -1109542, 3002102, -5479522, 537488, 8974310, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-1122676, -1630136, 1879426, -7109658, 537488, 8974310, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2774675, -1286299, 3002102, -5479522, 552128, 9321587, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2365764, -1109542, 3002102, -5479522, 537488, 8974310, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 552128, 9321587, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-2365764, -1109542, 3002102, -5479522, 537488, 8974310, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-3488440, -2739678, 3002102, -5479522, 537488, 8974310, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 6455340811719408260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1122676, -1630136, 1879426, -7109658, 537488, 8974310, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 8⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-2774675, -1286299, 3002102, -5479522, 537488, 8974310, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2365764, -1109542, 3002102, -5479522, 537488, 8974310, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1122676, -1630136, 1879426, -7109658, 537488, 8974310, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-2774675, -1286299, 3002102, -5479522, 537488, 8974310, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2365764, -1109542, 3002102, -5479522, 537488, 8974310, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 552128, 9321587, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 552128, 9321587, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 6, 8⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 7, 8⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-2365764, -1109542, 3002102, -5479522, 537488, 8974310, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1122676, -1630136, 3002102, -5479522, 537488, 8974310, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589, 4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589, 881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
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
end Late768A104002OuterData
end

section
namespace FifthLate768A104002AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (19604944014963698039443402036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(-113798593766947697936129570000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-290715795722991833146591427963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (19604944014963698039443402036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (-113798593766947697936129570000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-290715795722991833146591427963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (4498721945363850827554422036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(46594747937509877228467470000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-275609573653391985934702447963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (4498721945363850827554422036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (46594747937509877228467470000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-275609573653391985934702447963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-35617252794280123675894042438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(235165117288641174003030240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234916636922781977885409212438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-35617252794280123675894042438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (235165117288641174003030240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-234916636922781977885409212438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-35617252794280123675894042438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(235165117288641174003030240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234916636922781977885409212438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-35617252794280123675894042438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (235165117288641174003030240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-234916636922781977885409212438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-129682775287468705158591740315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(535564586241449396297986080000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-318576610129019970608534295315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-129682775287468705158591740315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (535564586241449396297986080000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-318576610129019970608534295315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (22970111360779968515020607036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(70139966045470562712613270000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-294080963068808103622168632963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (22970111360779968515020607036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (70139966045470562712613270000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-294080963068808103622168632963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-19691838549129814268215257438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(203865655935002750194173250000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-250842051167932287293087997438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-19691838549129814268215257438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (203865655935002750194173250000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-250842051167932287293087997438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-150008240313649422710082227279422241228183782836668954597676881274368683872078448527534847457197773979430199:ℝ)+(527121792545633060874281551250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-395626470418987206364567063529422241228183782836668954597676881274368683872078448527534847457197773979430199:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-150008240313649422710082227279422241228183782836668954597676881274368683872078448527534847457197773979430199:ℝ) (527121792545633060874281551250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-395626470418987206364567063529422241228183782836668954597676881274368683872078448527534847457197773979430199:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-280169775640800453360539872815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(535114314681595447429319520000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168089609775688222406586162815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-280169775640800453360539872815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (535114314681595447429319520000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-168089609775688222406586162815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (18331975654472315854666247036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(144445765317373696945619730000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-289442827362500450961814272963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (18331975654472315854666247036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (144445765317373696945619730000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-289442827362500450961814272963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-71619350275587692921678435237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(284795903796630372208941120000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-210025951857481624332273570237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-71619350275587692921678435237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ) (284795903796630372208941120000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-210025951857481624332273570237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (130412970275120211938327036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(141251125537639104587860670000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-271241264678303255319086352963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (130412970275120211938327036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (141251125537639104587860670000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-271241264678303255319086352963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-73166300231531227090786892815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(488886717587681595330995140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-375093085184957448676339142815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-73166300231531227090786892815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (488886717587681595330995140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-375093085184957448676339142815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-140952356861881620766784909827325734855655905533870477617468806855862575911225027597716815550822419411692792:ℝ)+(800843325359006446751930270000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-576543380135675539765367549827325734855655905533870477617468806855862575911225027597716815550822419411692792:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-140952356861881620766784909827325734855655905533870477617468806855862575911225027597716815550822419411692792:ℝ) (800843325359006446751930270000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-576543380135675539765367549827325734855655905533870477617468806855862575911225027597716815550822419411692792:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (6206531475034682933019167036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(9053055226426721209345000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-277317383183062818040167192963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (6206531475034682933019167036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (9053055226426721209345000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-277317383183062818040167192963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-20268244380405278928788202438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(205165352866646988322584260000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-250265645336656822632515052438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-20268244380405278928788202438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (205165352866646988322584260000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-250265645336656822632515052438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-109182628882133141627460776729097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)+(590302903677352103371803355000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-416114716484698109649481511729097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-109182628882133141627460776729097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ) (590302903677352103371803355000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-416114716484698109649481511729097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-93407994111842744094114460315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(504096465121842503255421650000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-354851391304645931673011575315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-93407994111842744094114460315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (504096465121842503255421650000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-354851391304645931673011575315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (26312284493785328722632757036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(25431681619009668199187430000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-297423136201813463829780782963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (26312284493785328722632757036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (25431681619009668199187430000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-297423136201813463829780782963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-6631171385741002691270347438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(169806442856590908179405730000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-263902718331321098870032907438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-6631171385741002691270347438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (169806442856590908179405730000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-263902718331321098870032907438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-220456186236057302426103530479097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)+(597342615363896968935818617500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-304841159130773948850838757979097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-220456186236057302426103530479097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ) (597342615363896968935818617500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-304841159130773948850838757979097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-257796446295966649333726457815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(552031488467230105318088415000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-190462939120522026433399577815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-257796446295966649333726457815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (552031488467230105318088415000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-190462939120522026433399577815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (26864308417265111689261697036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(100257351468396082186007610000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-297975160125293246796409722963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (26864308417265111689261697036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (100257351468396082186007610000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-297975160125293246796409722963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-52523886741587827057010185237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(262784415609685488167298410000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-229121415391481490196941820237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-52523886741587827057010185237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ) (262784415609685488167298410000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-229121415391481490196941820237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-52523886741587827057010185237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(262784415609685488167298410000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-229121415391481490196941820237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-52523886741587827057010185237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ) (262784415609685488167298410000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-229121415391481490196941820237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-186658265481705230833658007963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)+(288391997240480630868825740000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-84452586226322904273490017963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-186658265481705230833658007963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (288391997240480630868825740000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-84452586226322904273490017963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (8640572766226247880838857036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(102205679255382326560167990000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-279751424474254382987986882963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (8640572766226247880838857036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ) (102205679255382326560167990000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-279751424474254382987986882963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-40651885461857283776294262815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(442225669706576616643050480000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-407607499954631391990831772815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-40651885461857283776294262815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (442225669706576616643050480000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-407607499954631391990831772815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-47685169998013164925205527963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)+(290371136490420170980722630000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-223425681710014970181942497963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-47685169998013164925205527963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (290371136490420170980722630000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-223425681710014970181942497963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A104002AngularRows
end

section
namespace Late768A104002Charts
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
 | 0 => (19604944014963698039443402036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(-113798593766947697936129570000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-290715795722991833146591427963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 1 => (4498721945363850827554422036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(46594747937509877228467470000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-275609573653391985934702447963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 2 => (-35617252794280123675894042438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(235165117288641174003030240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234916636922781977885409212438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2
 | 3 => (-35617252794280123675894042438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(235165117288641174003030240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234916636922781977885409212438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2
 | 4 => (-129682775287468705158591740315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(535564586241449396297986080000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-318576610129019970608534295315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2
 | 5 => (22970111360779968515020607036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(70139966045470562712613270000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-294080963068808103622168632963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 6 => (-19691838549129814268215257438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(203865655935002750194173250000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-250842051167932287293087997438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2
 | 7 => (-150008240313649422710082227279422241228183782836668954597676881274368683872078448527534847457197773979430199:ℝ)+(527121792545633060874281551250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-395626470418987206364567063529422241228183782836668954597676881274368683872078448527534847457197773979430199:ℝ)*t^2
 | 8 => (-280169775640800453360539872815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(535114314681595447429319520000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168089609775688222406586162815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2
 | 9 => (18331975654472315854666247036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(144445765317373696945619730000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-289442827362500450961814272963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 10 => (-71619350275587692921678435237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(284795903796630372208941120000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-210025951857481624332273570237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2
 | 11 => (130412970275120211938327036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(141251125537639104587860670000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-271241264678303255319086352963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 12 => (-73166300231531227090786892815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(488886717587681595330995140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-375093085184957448676339142815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2
 | 13 => (-140952356861881620766784909827325734855655905533870477617468806855862575911225027597716815550822419411692792:ℝ)+(800843325359006446751930270000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-576543380135675539765367549827325734855655905533870477617468806855862575911225027597716815550822419411692792:ℝ)*t^2
 | 14 => (6206531475034682933019167036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(9053055226426721209345000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-277317383183062818040167192963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 15 => (-20268244380405278928788202438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(205165352866646988322584260000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-250265645336656822632515052438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2
 | 16 => (-109182628882133141627460776729097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)+(590302903677352103371803355000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-416114716484698109649481511729097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)*t^2
 | 17 => (-93407994111842744094114460315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(504096465121842503255421650000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-354851391304645931673011575315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2
 | 18 => (26312284493785328722632757036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(25431681619009668199187430000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-297423136201813463829780782963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 19 => (-6631171385741002691270347438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(169806442856590908179405730000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-263902718331321098870032907438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2
 | 20 => (-220456186236057302426103530479097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)+(597342615363896968935818617500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-304841159130773948850838757979097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)*t^2
 | 21 => (-257796446295966649333726457815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(552031488467230105318088415000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-190462939120522026433399577815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2
 | 22 => (26864308417265111689261697036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(100257351468396082186007610000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-297975160125293246796409722963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 23 => (-52523886741587827057010185237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(262784415609685488167298410000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-229121415391481490196941820237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2
 | 24 => (-52523886741587827057010185237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(262784415609685488167298410000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-229121415391481490196941820237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2
 | 25 => (-186658265481705230833658007963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)+(288391997240480630868825740000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-84452586226322904273490017963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 26 => (8640572766226247880838857036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(102205679255382326560167990000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-279751424474254382987986882963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | 27 => (-40651885461857283776294262815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(442225669706576616643050480000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-407607499954631391990831772815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2
 | 28 => (-47685169998013164925205527963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)+(290371136490420170980722630000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-223425681710014970181942497963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (19604944014963698039443402036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(-113798593766947697936129570000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-290715795722991833146591427963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (4498721945363850827554422036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(46594747937509877228467470000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-275609573653391985934702447963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-35617252794280123675894042438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(235165117288641174003030240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234916636922781977885409212438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-35617252794280123675894042438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(235165117288641174003030240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234916636922781977885409212438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A104002AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-129682775287468705158591740315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(535564586241449396297986080000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-318576610129019970608534295315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A104002AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (22970111360779968515020607036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(70139966045470562712613270000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-294080963068808103622168632963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-19691838549129814268215257438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(203865655935002750194173250000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-250842051167932287293087997438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-150008240313649422710082227279422241228183782836668954597676881274368683872078448527534847457197773979430199:ℝ)+(527121792545633060874281551250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-395626470418987206364567063529422241228183782836668954597676881274368683872078448527534847457197773979430199:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-280169775640800453360539872815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(535114314681595447429319520000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168089609775688222406586162815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (18331975654472315854666247036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(144445765317373696945619730000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-289442827362500450961814272963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-71619350275587692921678435237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(284795903796630372208941120000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-210025951857481624332273570237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 11 (by decide) (by decide)
    change (130412970275120211938327036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(141251125537639104587860670000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-271241264678303255319086352963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-73166300231531227090786892815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(488886717587681595330995140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-375093085184957448676339142815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 13 (by decide) (by decide)
      change (-140952356861881620766784909827325734855655905533870477617468806855862575911225027597716815550822419411692792:ℝ)+(800843325359006446751930270000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-576543380135675539765367549827325734855655905533870477617468806855862575911225027597716815550822419411692792:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_13 t (by linarith) (by linarith)
      linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 14 (by decide) (by decide)
    change (6206531475034682933019167036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(9053055226426721209345000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-277317383183062818040167192963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_14 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 15 (by decide) (by decide)
      change (-20268244380405278928788202438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(205165352866646988322584260000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-250265645336656822632515052438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_15 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 16 (by decide) (by decide)
        change (-109182628882133141627460776729097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)+(590302903677352103371803355000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-416114716484698109649481511729097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_16 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 17 (by decide) (by decide)
        change (-93407994111842744094114460315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(504096465121842503255421650000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-354851391304645931673011575315747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_17 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 18 (by decide) (by decide)
    change (26312284493785328722632757036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(25431681619009668199187430000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-297423136201813463829780782963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_18 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 19 (by decide) (by decide)
      change (-6631171385741002691270347438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)+(169806442856590908179405730000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-263902718331321098870032907438865066259413233868485482483501868704876301708546516288414606040736501418481900:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_19 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 20 (by decide) (by decide)
        change (-220456186236057302426103530479097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)+(597342615363896968935818617500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-304841159130773948850838757979097030019450658173442180818263312667388828184759151514783746491490830060791238:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_20 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-257796446295966649333726457815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(552031488467230105318088415000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-190462939120522026433399577815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 22 (by decide) (by decide)
    change (26864308417265111689261697036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(100257351468396082186007610000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-297975160125293246796409722963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_22 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 23 (by decide) (by decide)
      change (-52523886741587827057010185237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(262784415609685488167298410000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-229121415391481490196941820237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_23 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 24 (by decide) (by decide)
        change (-52523886741587827057010185237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)+(262784415609685488167298410000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-229121415391481490196941820237933465405600658843718204023100144100402511453463532258340749893565237738611582:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_24 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-186658265481705230833658007963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)+(288391997240480630868825740000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-84452586226322904273490017963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A104002AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 26 (by decide) (by decide)
    change (8640572766226247880838857036076674315483043330289252376622452077596775252906319419088381988589252496670012:ℝ)+(102205679255382326560167990000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-279751424474254382987986882963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A104002AngularRows.row_0_26 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 27 (by decide) (by decide)
      change (-40651885461857283776294262815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)+(442225669706576616643050480000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-407607499954631391990831772815747573546623682104073675806699837806837261033633257047176446646613415949452488:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_27 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-47685169998013164925205527963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)+(290371136490420170980722630000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-223425681710014970181942497963923325684516956669710747623377547922403224747093680580911618011410747503329988:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A104002AngularRows.row_0_28 t (by linarith) (by linarith)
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
end Late768A104002Charts
end

section
namespace Late768A104002Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1506509:ℝ)+(-1630136:ℝ)*(-2531385:ℝ))+2*t*(-(-1122676:ℝ)*(-2531385:ℝ)+(-1630136:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(2323265:ℝ)+(-5479522:ℝ)*(-1619156:ℝ))+2*t*(-(3002102:ℝ)*(-1619156:ℝ)+(-5479522:ℝ)*(2323265:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(-880095:ℝ)+(8974310:ℝ)*(1836895:ℝ))+2*t*(-(537488:ℝ)*(1836895:ℝ)+(8974310:ℝ)*(-880095:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 1 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1506509:ℝ)+(-1630136:ℝ)*(-2531385:ℝ))+2*t*(-(-1122676:ℝ)*(-2531385:ℝ)+(-1630136:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(89255:ℝ)+(-5479522:ℝ)*(-2374877:ℝ))+2*t*(-(3002102:ℝ)*(-2374877:ℝ)+(-5479522:ℝ)*(89255:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(342930:ℝ)+(8974310:ℝ)*(1514090:ℝ))+2*t*(-(537488:ℝ)*(1514090:ℝ)+(8974310:ℝ)*(342930:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 2 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1506509:ℝ)+(-1630136:ℝ)*(-2531385:ℝ))+2*t*(-(-1122676:ℝ)*(-2531385:ℝ)+(-1630136:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1879426:ℝ)*(-1506509:ℝ)+(-7109658:ℝ)*(-2531385:ℝ))+2*t*(-(1879426:ℝ)*(-2531385:ℝ)+(-7109658:ℝ)*(-1506509:ℝ))+(1+t^2)*((1879426:ℝ)*tx+(-7109658:ℝ)*ty)) ≤ (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2467707:ℝ)+(8974310:ℝ)*(447488:ℝ))+2*t*(-(537488:ℝ)*(447488:ℝ)+(8974310:ℝ)*(2467707:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 3 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1506509:ℝ)+(-1630136:ℝ)*(-2531385:ℝ))+2*t*(-(-1122676:ℝ)*(-2531385:ℝ)+(-1630136:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1879426:ℝ)*(-1506509:ℝ)+(-7109658:ℝ)*(-2531385:ℝ))+2*t*(-(1879426:ℝ)*(-2531385:ℝ)+(-7109658:ℝ)*(-1506509:ℝ))+(1+t^2)*((1879426:ℝ)*tx+(-7109658:ℝ)*ty)) ≤ (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2467707:ℝ)+(8974310:ℝ)*(447488:ℝ))+2*t*(-(537488:ℝ)*(447488:ℝ)+(8974310:ℝ)*(2467707:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 4 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2365764:ℝ)*(-1198025:ℝ)+(-1109542:ℝ)*(1882341:ℝ))+2*t*(-(-2365764:ℝ)*(1882341:ℝ)+(-1109542:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2365764:ℝ)*tx+(-1109542:ℝ)*ty)) ≤ (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-1506509:ℝ)+(-5479522:ℝ)*(-2531385:ℝ))+2*t*(-(3002102:ℝ)*(-2531385:ℝ)+(-5479522:ℝ)*(-1506509:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2467707:ℝ)+(8974310:ℝ)*(447488:ℝ))+2*t*(-(537488:ℝ)*(447488:ℝ)+(8974310:ℝ)*(2467707:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 5 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1882341:ℝ)+(-1630136:ℝ)*(-1198025:ℝ))+2*t*(-(-1122676:ℝ)*(-1198025:ℝ)+(-1630136:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(2531385:ℝ)+(-5479522:ℝ)*(-1506509:ℝ))+2*t*(-(3002102:ℝ)*(-1506509:ℝ)+(-5479522:ℝ)*(2531385:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1619156:ℝ)+(8974310:ℝ)*(2323265:ℝ))+2*t*(-(537488:ℝ)*(2323265:ℝ)+(8974310:ℝ)*(1619156:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 6 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1882341:ℝ)+(-1630136:ℝ)*(-1198025:ℝ))+2*t*(-(-1122676:ℝ)*(-1198025:ℝ)+(-1630136:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1879426:ℝ)*(-1882341:ℝ)+(-7109658:ℝ)*(-1198025:ℝ))+2*t*(-(1879426:ℝ)*(-1198025:ℝ)+(-7109658:ℝ)*(-1882341:ℝ))+(1+t^2)*((1879426:ℝ)*tx+(-7109658:ℝ)*ty)) ≤ (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1619156:ℝ)+(8974310:ℝ)*(2323265:ℝ))+2*t*(-(537488:ℝ)*(2323265:ℝ)+(8974310:ℝ)*(1619156:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 7 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2774675:ℝ)*(-447488:ℝ)+(-1286299:ℝ)*(2467707:ℝ))+2*t*(-(-2774675:ℝ)*(2467707:ℝ)+(-1286299:ℝ)*(-447488:ℝ))+(1+t^2)*((-2774675:ℝ)*tx+(-1286299:ℝ)*ty)) ≤ (4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-1882341:ℝ)+(-5479522:ℝ)*(-1198025:ℝ))+2*t*(-(3002102:ℝ)*(-1198025:ℝ)+(-5479522:ℝ)*(-1882341:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552128:ℝ)*(1619156:ℝ)+(9321587:ℝ)*(2323265:ℝ))+2*t*(-(552128:ℝ)*(2323265:ℝ)+(9321587:ℝ)*(1619156:ℝ))+(1+t^2)*((552128:ℝ)*tx+(9321587:ℝ)*ty)) ≤ (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 8 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2365764:ℝ)*(-447488:ℝ)+(-1109542:ℝ)*(2467707:ℝ))+2*t*(-(-2365764:ℝ)*(2467707:ℝ)+(-1109542:ℝ)*(-447488:ℝ))+(1+t^2)*((-2365764:ℝ)*tx+(-1109542:ℝ)*ty)) ≤ (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-1882341:ℝ)+(-5479522:ℝ)*(-1198025:ℝ))+2*t*(-(3002102:ℝ)*(-1198025:ℝ)+(-5479522:ℝ)*(-1882341:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2527714:ℝ)+(8974310:ℝ)*(-1163425:ℝ))+2*t*(-(537488:ℝ)*(-1163425:ℝ)+(8974310:ℝ)*(2527714:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 9 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-2467707:ℝ)+(-1630136:ℝ)*(-447488:ℝ))+2*t*(-(-1122676:ℝ)*(-447488:ℝ)+(-1630136:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(1198025:ℝ)+(-5479522:ℝ)*(-1882341:ℝ))+2*t*(-(3002102:ℝ)*(-1882341:ℝ)+(-5479522:ℝ)*(1198025:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1506509:ℝ)+(8974310:ℝ)*(2531385:ℝ))+2*t*(-(537488:ℝ)*(2531385:ℝ)+(8974310:ℝ)*(1506509:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 10 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-2323265:ℝ)+(-1630136:ℝ)*(1619156:ℝ))+2*t*(-(-1122676:ℝ)*(1619156:ℝ)+(-1630136:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-2467707:ℝ)+(-5479522:ℝ)*(-447488:ℝ))+2*t*(-(3002102:ℝ)*(-447488:ℝ)+(-5479522:ℝ)*(-2467707:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552128:ℝ)*(1506509:ℝ)+(9321587:ℝ)*(2531385:ℝ))+2*t*(-(552128:ℝ)*(2531385:ℝ)+(9321587:ℝ)*(1506509:ℝ))+(1+t^2)*((552128:ℝ)*tx+(9321587:ℝ)*ty)) ≤ (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 11 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1619156:ℝ)+(-1630136:ℝ)*(-2323265:ℝ))+2*t*(-(-1122676:ℝ)*(-2323265:ℝ)+(-1630136:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(447488:ℝ)+(-5479522:ℝ)*(-2467707:ℝ))+2*t*(-(3002102:ℝ)*(-2467707:ℝ)+(-5479522:ℝ)*(447488:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1882341:ℝ)+(8974310:ℝ)*(1198025:ℝ))+2*t*(-(537488:ℝ)*(1198025:ℝ)+(8974310:ℝ)*(1882341:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 12 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2365764:ℝ)*(-2531385:ℝ)+(-1109542:ℝ)*(1506509:ℝ))+2*t*(-(-2365764:ℝ)*(1506509:ℝ)+(-1109542:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2365764:ℝ)*tx+(-1109542:ℝ)*ty)) ≤ (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-1619156:ℝ)+(-5479522:ℝ)*(-2323265:ℝ))+2*t*(-(3002102:ℝ)*(-2323265:ℝ)+(-5479522:ℝ)*(-1619156:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1882341:ℝ)+(8974310:ℝ)*(1198025:ℝ))+2*t*(-(537488:ℝ)*(1198025:ℝ)+(8974310:ℝ)*(1882341:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 13 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-3488440:ℝ)*(-2531385:ℝ)+(-2739678:ℝ)*(1506509:ℝ))+2*t*(-(-3488440:ℝ)*(1506509:ℝ)+(-2739678:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3488440:ℝ)*tx+(-2739678:ℝ)*ty)) ≤ (6455340811719408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-1619156:ℝ)+(-5479522:ℝ)*(-2323265:ℝ))+2*t*(-(3002102:ℝ)*(-2323265:ℝ)+(-5479522:ℝ)*(-1619156:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1882341:ℝ)+(8974310:ℝ)*(1198025:ℝ))+2*t*(-(537488:ℝ)*(1198025:ℝ)+(8974310:ℝ)*(1882341:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 14 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1198025:ℝ)+(-1630136:ℝ)*(-1882341:ℝ))+2*t*(-(-1122676:ℝ)*(-1882341:ℝ)+(-1630136:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(342930:ℝ)+(-5479522:ℝ)*(-1514090:ℝ))+2*t*(-(3002102:ℝ)*(-1514090:ℝ)+(-5479522:ℝ)*(342930:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(89255:ℝ)+(8974310:ℝ)*(2374877:ℝ))+2*t*(-(537488:ℝ)*(2374877:ℝ)+(8974310:ℝ)*(89255:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 15 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1198025:ℝ)+(-1630136:ℝ)*(-1882341:ℝ))+2*t*(-(-1122676:ℝ)*(-1882341:ℝ)+(-1630136:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1879426:ℝ)*(-1198025:ℝ)+(-7109658:ℝ)*(-1882341:ℝ))+2*t*(-(1879426:ℝ)*(-1882341:ℝ)+(-7109658:ℝ)*(-1198025:ℝ))+(1+t^2)*((1879426:ℝ)*tx+(-7109658:ℝ)*ty)) ≤ (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2323265:ℝ)+(8974310:ℝ)*(1619156:ℝ))+2*t*(-(537488:ℝ)*(1619156:ℝ)+(8974310:ℝ)*(2323265:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 16 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2774675:ℝ)*(-1506509:ℝ)+(-1286299:ℝ)*(2531385:ℝ))+2*t*(-(-2774675:ℝ)*(2531385:ℝ)+(-1286299:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2774675:ℝ)*tx+(-1286299:ℝ)*ty)) ≤ (4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-1198025:ℝ)+(-5479522:ℝ)*(-1882341:ℝ))+2*t*(-(3002102:ℝ)*(-1882341:ℝ)+(-5479522:ℝ)*(-1198025:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2323265:ℝ)+(8974310:ℝ)*(1619156:ℝ))+2*t*(-(537488:ℝ)*(1619156:ℝ)+(8974310:ℝ)*(2323265:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 17 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2365764:ℝ)*(-1506509:ℝ)+(-1109542:ℝ)*(2531385:ℝ))+2*t*(-(-2365764:ℝ)*(2531385:ℝ)+(-1109542:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2365764:ℝ)*tx+(-1109542:ℝ)*ty)) ≤ (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-1198025:ℝ)+(-5479522:ℝ)*(-1882341:ℝ))+2*t*(-(3002102:ℝ)*(-1882341:ℝ)+(-5479522:ℝ)*(-1198025:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2323265:ℝ)+(8974310:ℝ)*(1619156:ℝ))+2*t*(-(537488:ℝ)*(1619156:ℝ)+(8974310:ℝ)*(2323265:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 18 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-2531385:ℝ)+(-1630136:ℝ)*(-1506509:ℝ))+2*t*(-(-1122676:ℝ)*(-1506509:ℝ)+(-1630136:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(1882341:ℝ)+(-5479522:ℝ)*(-1198025:ℝ))+2*t*(-(3002102:ℝ)*(-1198025:ℝ)+(-5479522:ℝ)*(1882341:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(447488:ℝ)+(8974310:ℝ)*(2467707:ℝ))+2*t*(-(537488:ℝ)*(2467707:ℝ)+(8974310:ℝ)*(447488:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 19 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-2531385:ℝ)+(-1630136:ℝ)*(-1506509:ℝ))+2*t*(-(-1122676:ℝ)*(-1506509:ℝ)+(-1630136:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1879426:ℝ)*(-2531385:ℝ)+(-7109658:ℝ)*(-1506509:ℝ))+2*t*(-(1879426:ℝ)*(-1506509:ℝ)+(-7109658:ℝ)*(-2531385:ℝ))+(1+t^2)*((1879426:ℝ)*tx+(-7109658:ℝ)*ty)) ≤ (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(447488:ℝ)+(8974310:ℝ)*(2467707:ℝ))+2*t*(-(537488:ℝ)*(2467707:ℝ)+(8974310:ℝ)*(447488:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 20 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2774675:ℝ)*(-1619156:ℝ)+(-1286299:ℝ)*(2323265:ℝ))+2*t*(-(-2774675:ℝ)*(2323265:ℝ)+(-1286299:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2774675:ℝ)*tx+(-1286299:ℝ)*ty)) ≤ (4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-2531385:ℝ)+(-5479522:ℝ)*(-1506509:ℝ))+2*t*(-(3002102:ℝ)*(-1506509:ℝ)+(-5479522:ℝ)*(-2531385:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1514090:ℝ)+(8974310:ℝ)*(342930:ℝ))+2*t*(-(537488:ℝ)*(342930:ℝ)+(8974310:ℝ)*(1514090:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 21 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2365764:ℝ)*(-1619156:ℝ)+(-1109542:ℝ)*(2323265:ℝ))+2*t*(-(-2365764:ℝ)*(2323265:ℝ)+(-1109542:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2365764:ℝ)*tx+(-1109542:ℝ)*ty)) ≤ (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-2531385:ℝ)+(-5479522:ℝ)*(-1506509:ℝ))+2*t*(-(3002102:ℝ)*(-1506509:ℝ)+(-5479522:ℝ)*(-2531385:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1882341:ℝ)+(8974310:ℝ)*(-1198025:ℝ))+2*t*(-(537488:ℝ)*(-1198025:ℝ)+(8974310:ℝ)*(1882341:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 22 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-2323265:ℝ)+(-1630136:ℝ)*(-1619156:ℝ))+2*t*(-(-1122676:ℝ)*(-1619156:ℝ)+(-1630136:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(1506509:ℝ)+(-5479522:ℝ)*(-2531385:ℝ))+2*t*(-(3002102:ℝ)*(-2531385:ℝ)+(-5479522:ℝ)*(1506509:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1198025:ℝ)+(8974310:ℝ)*(1882341:ℝ))+2*t*(-(537488:ℝ)*(1882341:ℝ)+(8974310:ℝ)*(1198025:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 23 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-2467707:ℝ)+(-1630136:ℝ)*(447488:ℝ))+2*t*(-(-1122676:ℝ)*(447488:ℝ)+(-1630136:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-2323265:ℝ)+(-5479522:ℝ)*(-1619156:ℝ))+2*t*(-(3002102:ℝ)*(-1619156:ℝ)+(-5479522:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552128:ℝ)*(1198025:ℝ)+(9321587:ℝ)*(1882341:ℝ))+2*t*(-(552128:ℝ)*(1882341:ℝ)+(9321587:ℝ)*(1198025:ℝ))+(1+t^2)*((552128:ℝ)*tx+(9321587:ℝ)*ty)) ≤ (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 24 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-2467707:ℝ)+(-1630136:ℝ)*(447488:ℝ))+2*t*(-(-1122676:ℝ)*(447488:ℝ)+(-1630136:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-2323265:ℝ)+(-5479522:ℝ)*(-1619156:ℝ))+2*t*(-(3002102:ℝ)*(-1619156:ℝ)+(-5479522:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552128:ℝ)*(1198025:ℝ)+(9321587:ℝ)*(1882341:ℝ))+2*t*(-(552128:ℝ)*(1882341:ℝ)+(9321587:ℝ)*(1198025:ℝ))+(1+t^2)*((552128:ℝ)*tx+(9321587:ℝ)*ty)) ≤ (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 25 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-2467707:ℝ)+(-1630136:ℝ)*(447488:ℝ))+2*t*(-(-1122676:ℝ)*(447488:ℝ)+(-1630136:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-2323265:ℝ)+(-5479522:ℝ)*(-1619156:ℝ))+2*t*(-(3002102:ℝ)*(-1619156:ℝ)+(-5479522:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(1506509:ℝ)+(8974310:ℝ)*(-2531385:ℝ))+2*t*(-(537488:ℝ)*(-2531385:ℝ)+(8974310:ℝ)*(1506509:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 26 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-447488:ℝ)+(-1630136:ℝ)*(-2467707:ℝ))+2*t*(-(-1122676:ℝ)*(-2467707:ℝ)+(-1630136:ℝ)*(-447488:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(1619156:ℝ)+(-5479522:ℝ)*(-2323265:ℝ))+2*t*(-(3002102:ℝ)*(-2323265:ℝ)+(-5479522:ℝ)*(1619156:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2531385:ℝ)+(8974310:ℝ)*(1506509:ℝ))+2*t*(-(537488:ℝ)*(1506509:ℝ)+(8974310:ℝ)*(2531385:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 27 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2365764:ℝ)*(-1882341:ℝ)+(-1109542:ℝ)*(1198025:ℝ))+2*t*(-(-2365764:ℝ)*(1198025:ℝ)+(-1109542:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2365764:ℝ)*tx+(-1109542:ℝ)*ty)) ≤ (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-447488:ℝ)+(-5479522:ℝ)*(-2467707:ℝ))+2*t*(-(3002102:ℝ)*(-2467707:ℝ)+(-5479522:ℝ)*(-447488:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2531385:ℝ)+(8974310:ℝ)*(1506509:ℝ))+2*t*(-(537488:ℝ)*(1506509:ℝ)+(8974310:ℝ)*(2531385:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 28 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1122676:ℝ)*(-1882341:ℝ)+(-1630136:ℝ)*(1198025:ℝ))+2*t*(-(-1122676:ℝ)*(1198025:ℝ)+(-1630136:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1122676:ℝ)*tx+(-1630136:ℝ)*ty)) ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002102:ℝ)*(-447488:ℝ)+(-5479522:ℝ)*(-2467707:ℝ))+2*t*(-(3002102:ℝ)*(-2467707:ℝ)+(-5479522:ℝ)*(-447488:ℝ))+(1+t^2)*((3002102:ℝ)*tx+(-5479522:ℝ)*ty)) ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((537488:ℝ)*(2531385:ℝ)+(8974310:ℝ)*(1506509:ℝ))+2*t*(-(537488:ℝ)*(1506509:ℝ)+(8974310:ℝ)*(2531385:ℝ))+(1+t^2)*((537488:ℝ)*tx+(8974310:ℝ)*ty)) ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A104002Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A104002Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A104002Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (20687907405164:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (1879426:ℝ) (-7109658:ℝ) (537488:ℝ) (8974310:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A104002Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (20687907405164:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (1879426:ℝ) (-7109658:ℝ) (537488:ℝ) (8974310:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A104002Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (20634734012344:ℝ) (16294214142092:ℝ) (-2365764:ℝ) (-1109542:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A104002Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A104002Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (20687907405164:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (1879426:ℝ) (-7109658:ℝ) (537488:ℝ) (8974310:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A104002Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009752498690:ℝ) (25154172714953:ℝ) (19065493505848:ℝ) (-2774675:ℝ) (-1286299:ℝ) (3002102:ℝ) (-5479522:ℝ) (552128:ℝ) (9321587:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A104002Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (20634734012344:ℝ) (16294214142092:ℝ) (-2365764:ℝ) (-1109542:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A104002Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A104002Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009752498690:ℝ) (9565078277404:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (552128:ℝ) (9321587:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A104002Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A104002Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (20634734012344:ℝ) (16294214142092:ℝ) (-2365764:ℝ) (-1109542:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A104002Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (29833797927536:ℝ) (27339776528836:ℝ) (-3488440:ℝ) (-2739678:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (6455340811719408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A104002Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A104002Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (20687907405164:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (1879426:ℝ) (-7109658:ℝ) (537488:ℝ) (8974310:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A104002Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (24209423322338:ℝ) (19065493505848:ℝ) (-2774675:ℝ) (-1286299:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A104002Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (20634734012344:ℝ) (16294214142092:ℝ) (-2365764:ℝ) (-1109542:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A104002Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A104002Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (20687907405164:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (1879426:ℝ) (-7109658:ℝ) (537488:ℝ) (8974310:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A104002Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (24209423322338:ℝ) (19065493505848:ℝ) (-2774675:ℝ) (-1286299:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A104002Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (20634734012344:ℝ) (16294214142092:ℝ) (-2365764:ℝ) (-1109542:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A104002Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A104002Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009752498690:ℝ) (9565078277404:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (552128:ℝ) (9321587:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A104002Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009752498690:ℝ) (9565078277404:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (552128:ℝ) (9321587:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A104002Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A104002Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A104002Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (20634734012344:ℝ) (16294214142092:ℝ) (-2365764:ℝ) (-1109542:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A104002Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (29886971320356:ℝ) (9199063915192:ℝ) (11045562386744:ℝ) (-1122676:ℝ) (-1630136:ℝ) (3002102:ℝ) (-5479522:ℝ) (537488:ℝ) (8974310:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A104002Charts.poly_0]
  norm_num at q ⊢
  nlinarith
#print axioms row_0_0
end Late768A104002Raw
end

section
namespace Late768A104002CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2774675:ℝ)*x+(-1286299:ℝ)*y ≤ (4377895314945658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_1 (x y : ℝ) : Prop := (-2365764:ℝ)*x+(-1109542:ℝ)*y ≤ (3738971877445658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_2 (x y : ℝ) : Prop := (-3488440:ℝ)*x+(-2739678:ℝ)*y ≤ (6455340811719408260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_3 (x y : ℝ) : Prop := (-1122676:ℝ)*x+(-1630136:ℝ)*y ≤ (2747728755027533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_4 (x y : ℝ) : Prop := (1879426:ℝ)*x+(-7109658:ℝ)*y ≤ (7466649346462533260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_5 (x y : ℝ) : Prop := (3002102:ℝ)*x+(-5479522:ℝ)*y ≤ (4750280412188783260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_6 (x y : ℝ) : Prop := (537488:ℝ)*x+(8974310:ℝ)*y ≤ (881440155665033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_7 (x y : ℝ) : Prop := (552128:ℝ)*x+(9321587:ℝ)*y ≤ (921588064145033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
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
 | _ => True
def xx (h k i : Nat) (t tx : ℝ) : ℝ := let p := coord h k i; ((1-t^2)*(p.1:ℝ)-2*t*(p.2:ℝ))/(1+t^2)+tx
def yy (h k i : Nat) (t ty : ℝ) : ℝ := let p := coord h k i; (2*t*(p.1:ℝ)+(1-t^2)*(p.2:ℝ))/(1+t^2)+ty
def caps (ids : List Nat) (h k : Nat) (t tx ty : ℝ) : Prop := ∀ c ∈ ids, ∀ i : Fin 10, cap c (xx h k i t tx) (yy h k i t ty)
def ids_0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104002Raw.support_0 0 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104002Raw.support_0 1 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104002Raw.support_0 2 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104002Raw.support_0 3 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A104002Raw.support_0 4 t tx ty := by
  have h0 := hc 1 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A104002Raw.support_0 5 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A104002Raw.support_0 6 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A104002Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A104002Raw.support_0 8 t tx ty := by
  have h0 := hc 1 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A104002Raw.support_0 9 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A104002Raw.support_0 10 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104002Raw.support_0 11 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104002Raw.support_0 12 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A104002Raw.support_0 13 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A104002Raw.support_0 14 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A104002Raw.support_0 15 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A104002Raw.support_0 16 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A104002Raw.support_0 17 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A104002Raw.support_0 18 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A104002Raw.support_0 19 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A104002Raw.support_0 20 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A104002Raw.support_0 21 t tx ty := by
  have h0 := hc 1 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A104002Raw.support_0 22 t tx ty := by
  have h0 := hc 3 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A104002Raw.support_0 23 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A104002Raw.support_0 24 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A104002Raw.support_0 25 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A104002Raw.support_0 26 t tx ty := by
  have h0 := hc 3 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A104002Raw.support_0 27 t tx ty := by
  have h0 := hc 1 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A104002Raw.support_0 28 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 6 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A104002Raw.support_0]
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
end Late768A104002CapRows
end

section
namespace Late768A104002Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A104002CapRows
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
end Late768A104002Position
end

section
namespace Late768A104002Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A104002CapRows Late768A104002Position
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
end Late768A104002Container

end

section
namespace Late768A104002Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A104002Charts.hand_0 j = hand → Late768A104002Charts.quarter_0 j = quarter → Late768A104002Raw.support_0 j t tx ty) : False := by
  apply Late768A104002Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 29 := by
    by_contra hn
    have hout : Late768A104002Charts.hand_0 j = 99 := by
      unfold Late768A104002Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A104002Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A104002Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A104002Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A104002Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A104002Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A104002Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A104002Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A104002Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A104002Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A104002Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A104002Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A104002Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A104002Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A104002Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A104002Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A104002Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A104002Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A104002Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A104002Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A104002Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A104002Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A104002Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A104002Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A104002Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A104002Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A104002Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A104002Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A104002Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A104002Raw.row_0_28 t tx ty (hs 28 hj hk)
end Late768A104002Terminal
end

section
namespace Late768A104002Exclusion
open FifthStrict FifthStrict.CircleChart Late768A104002CapRows Late768A104002Container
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
  apply Late768A104002Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A104002Charts.hand_0 j) (Late768A104002Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 29 := by
    by_contra hn
    have hout : Late768A104002Charts.hand_0 j = 99 := by
      unfold Late768A104002Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A104002Charts.hand_0,Late768A104002Charts.quarter_0] using hrow)
end Late768A104002Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A104002CapRows Late768A104002Container
open scoped ENNReal
namespace FifthLate768A104002
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A104002Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  unfold FifthLate768A104002Caps.budget
  linarith
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FifthLate768A104002Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104002Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104002Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104002Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104002Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104002Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104002Caps.cap_6 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A104002Caps.cap_7 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A104002
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A104002
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A104002Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A104002
end
