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
namespace FifthLate768A01
set_option maxHeartbeats 0
set_option maxRecDepth 65536
-- Source: physical box [768, 30631, 2, 0], SHA256 c8b3b04546b32a5a021261570cb06a7a46f388faa014b15ce107f1457237b285
def rect : Fin 13 → Rect := ![⟨(-1/2), (-1/2), (0), (0)⟩, ⟨(1/2), (1/2), (0), (0)⟩, ⟨(-7521604048841213/36028797018963968), (-7495083249788421/36028797018963968), (-28223790865289107/72057594037927936), (-28099562535973075/72057594037927936)⟩, ⟨(2390572352188829/36028797018963968), (4827647749774801/72057594037927936), (232221054589801/9007199254740992), (1991922277074063/72057594037927936)⟩, ⟨(-31185695818479727/72057594037927936), (-31137980079752723/72057594037927936), (3980419317284629/72057594037927936), (514234133321191/9007199254740992)⟩, ⟨(-28782046075082785/72057594037927936), (-28486513230318673/72057594037927936), (458426685802129/9007199254740992), (3798614666003375/72057594037927936)⟩, ⟨(-6763665367075975/18014398509481984), (-26760042719435465/72057594037927936), (-10144564504431391/36028797018963968), (-10079457355159293/36028797018963968)⟩, ⟨(-769394059166341/18014398509481984), (-695537262372705/18014398509481984), (-5425898867940933/18014398509481984), (-21574182694239977/72057594037927936)⟩, ⟨(363833479681381/18014398509481984), (874923632744665/36028797018963968), (941395523847925/36028797018963968), (2014793733226945/72057594037927936)⟩, ⟨(-34900181299241953/72057594037927936), (-17305507279098789/36028797018963968), (-2984862051248927/72057594037927936), (-2946515075603681/72057594037927936)⟩, ⟨(24470453132859279/72057594037927936), (24761621675912239/72057594037927936), (-6487245522462545/72057594037927936), (-1612737995272199/18014398509481984)⟩, ⟨(14032607114064147/36028797018963968), (28354380969172669/72057594037927936), (17994845155561/4503599627370496), (163132249067111/36028797018963968)⟩, ⟨(-31307422005981523/72057594037927936), (-31016253462928563/72057594037927936), (3792354427974091/72057594037927936), (14955656130265/281474976710656)⟩]
def points : Fin 8 → PQ := ![((-1/2), (0)), ((-1856851/5000000), (-2797611/10000000)), ((-2083593/10000000), (-3897377/10000000)), ((-4271/100000), (-2994019/10000000)), ((3395957/10000000), (-895249/10000000)), ((4999999/10000000), (0)), ((663517/10000000), (257817/10000000)), ((-4321709/10000000), (552029/10000000))]
def triangles : Fin 8 → Fin 4 → Triple := ![![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,6,1⟩, ⟨0,6,2⟩, ⟨0,6,1⟩, ⟨0,6,1⟩], ![⟨0,2,1⟩, ⟨0,2,7⟩, ⟨0,2,1⟩, ⟨0,6,2⟩], ![⟨0,2,1⟩, ⟨0,2,7⟩, ⟨0,2,1⟩, ⟨0,2,7⟩], ![⟨0,10,1⟩, ⟨0,10,1⟩, ⟨0,7,1⟩, ⟨0,2,10⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,1,3⟩], ![⟨0,1,3⟩, ⟨0,1,3⟩, ⟨0,3,4⟩, ⟨0,1,3⟩], ![⟨0,3,4⟩, ⟨0,1,4⟩, ⟨0,1,4⟩, ⟨0,1,4⟩]]
def cert (j : Fin 8) (a b : Bool) := triangles j (if a then (if b then 3 else 2) else (if b then 1 else 0))
theorem cert_valid : ∀ j a b, triCheck (fun i => cornerQ (rect i) a b) (points j) (cert j a b) := by decide +kernel
theorem inner {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
 (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (enclose : ∀ i, insideRect (rect i) (v i)) :
 convexHull ℝ (range (fun j => plane (points j))) ⊆ K := by
  apply convexHull_min _ hc
  rintro _ ⟨j,rfl⟩
  exact inner_of_corners rect _ (cert j) (cert_valid j) hc closed v hv enclose
#print axioms inner
end FifthLate768A01
end

section
open MoserWorm Complex Set FifthStrict.Inner FifthStrict.LastKernels
open MoserWorm.GlobalStrict.Four.LastRectWide
open MoserWorm.GlobalStrict.Four
namespace FifthLate768A01
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sourceBox : Raw := ![(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-13811964224234046,-13770788456212374),(-7458325369301768,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8983794948197473),(-3417015353110497,-3128784976958787),(-1339477174419162,-1319120378695543)]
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
end FifthLate768A01
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def budget : ℝ := U4+1/2^32
theorem budget_pos : 0 ≤ budget := by norm_num [budget,U4,U4Q]
def qcross (u v : PQ) := u.1*v.2-u.2*v.1
theorem cross_plane (u v : PQ) : cross (plane u) (plane v) = (qcross u v : ℝ) := by simp [plane,cross,qcross]

noncomputable def core0 (j : Fin 8) := plane (points j)
theorem core0_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i)) (j : Fin 8) :
    core0 j ∈ convexHull ℝ (range vtx) :=
  inner (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core0_val0 : core0 0 = (⟨(-1/2),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 0 = ((-1/2),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val1 : core0 1 = (⟨(-1856851/5000000),(-2797611/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-1856851/5000000),(-2797611/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-2083593/10000000),(-3897377/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-2083593/10000000),(-3897377/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(-4271/100000),(-2994019/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((-4271/100000),(-2994019/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(3395957/10000000),(-895249/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((3395957/10000000),(-895249/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val6 : core0 6 = (⟨(663517/10000000),(257817/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 6 = ((663517/10000000),(257817/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val7 : core0 7 = (⟨(-4321709/10000000),(552029/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 7 = ((-4321709/10000000),(552029/10000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A01Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A01Cap00_u_eq : (core0 0-core0 1) = plane ((-643149/5000000),(2797611/10000000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A01Cap00_dir : (core0 0-core0 1) ≠ 0 := by
  rw [Late768A01Cap00_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A01Cap00_base_a : cross (core0 0-core0 1) (core0 1) = (2797611/20000000) := by
  rw [Late768A01Cap00_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A01Cap00_base_b : cross (core0 0-core0 1) (core0 0) = (2797611/20000000) := by
  rw [Late768A01Cap00_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A01Cap00_scale (x : ℂ) : (-2797611:ℝ)*(10000000*x.re)+(-1286298:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [Late768A01Cap00_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A01Cap00_chain := [core0 1,core0 2,core0 3,core0 4,core0 5,core0 6,core0 7,core0 0]
private theorem Late768A01Cap00_cond : FanConditions Late768A01Cap00_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A01Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A01Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
private theorem Late768A01Cap00_area_val : shoelace Late768A01Cap00_chain = (47762301528161/200000000000000) := by
  norm_num [shoelace,Late768A01Cap00_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,Finset.sum_range_succ,cross]
private theorem Late768A01Cap00_in_half : ∀ p ∈ Late768A01Cap00_chain, cross (core0 0-core0 1) p ≤ (2797611/20000000) := by
  intro p hp; simp only [Late768A01Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A01Cap00_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-2797611:ℝ)*(10000000*x.re)+(-1286298:ℝ)*(10000000*x.im) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A01Cap00_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A01Cap00_chain at hp
    simp only [Late768A01Cap00_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A01Cap00_chain Late768A01Cap00_cond (convex_convexHull ℝ {x | x ∈ Late768A01Cap00_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A01Cap00_area_val] at flo
  have memA : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap00_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap00_chain])
  have g := CapGeometry.straight_cap Late768A01Cap00_dir Late768A01Cap00_base_a Late768A01Cap00_base_b (CapGeometry.support_of_vertices _ _ Late768A01Cap00_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47762301528161/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A01Cap00_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthLate768A01Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A01Cap01_u_eq : (core0 0-core0 2) = plane ((-2916407/10000000),(3897377/10000000)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A01Cap01_dir : (core0 0-core0 2) ≠ 0 := by
  rw [Late768A01Cap01_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A01Cap01_base_a : cross (core0 0-core0 2) (core0 2) = (3897377/20000000) := by
  rw [Late768A01Cap01_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A01Cap01_base_b : cross (core0 0-core0 2) (core0 0) = (3897377/20000000) := by
  rw [Late768A01Cap01_u_eq,core0_val0]; norm_num [plane,cross]
private theorem Late768A01Cap01_scale (x : ℂ) : (-3897377:ℝ)*(10000000*x.re)+(-2916407:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [Late768A01Cap01_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A01Cap01_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 7,core0 0]
private theorem Late768A01Cap01_cond : FanConditions Late768A01Cap01_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A01Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A01Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
private theorem Late768A01Cap01_area_val : shoelace Late768A01Cap01_chain = (4461651746483/20000000000000) := by
  norm_num [shoelace,Late768A01Cap01_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,Finset.sum_range_succ,cross]
private theorem Late768A01Cap01_in_half : ∀ p ∈ Late768A01Cap01_chain, cross (core0 0-core0 2) p ≤ (3897377/20000000) := by
  intro p hp; simp only [Late768A01Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A01Cap01_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,plane,cross]

theorem cap_1 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-3897377:ℝ)*(10000000*x.re)+(-2916407:ℝ)*(10000000*x.im) ≤ (7111929221520970760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A01Cap01_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A01Cap01_chain at hp
    simp only [Late768A01Cap01_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A01Cap01_chain Late768A01Cap01_cond (convex_convexHull ℝ {x | x ∈ Late768A01Cap01_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A01Cap01_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap01_chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap01_chain])
  have g := CapGeometry.straight_cap Late768A01Cap01_dir Late768A01Cap01_base_a Late768A01Cap01_base_b (CapGeometry.support_of_vertices _ _ Late768A01Cap01_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((4461651746483/20000000000000):ℝ)) flo budget_pos upper
  rw [Late768A01Cap01_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_1
end FifthLate768A01Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A01Cap02_u_eq : (core0 1-core0 2) = plane ((-1630109/10000000),(549883/5000000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A01Cap02_dir : (core0 1-core0 2) ≠ 0 := by
  rw [Late768A01Cap02_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A01Cap02_base_a : cross (core0 1-core0 2) (core0 2) = (8644614063331/100000000000000) := by
  rw [Late768A01Cap02_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A01Cap02_base_b : cross (core0 1-core0 2) (core0 1) = (8644614063331/100000000000000) := by
  rw [Late768A01Cap02_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A01Cap02_scale (x : ℂ) : (-1099766:ℝ)*(10000000*x.re)+(-1630109:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [Late768A01Cap02_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A01Cap02_chain := [core0 2,core0 3,core0 4,core0 5,core0 6,core0 7,core0 0,core0 1]
private theorem Late768A01Cap02_cond : FanConditions Late768A01Cap02_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 8 at h2
    interval_cases i <;> norm_num [Late768A01Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
  · intro i h1 h2
    change i+1 < 8 at h2
    have ub : i < 7 := by omega
    interval_cases i <;> norm_num [Late768A01Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
private theorem Late768A01Cap02_area_val : shoelace Late768A01Cap02_chain = (47762301528161/200000000000000) := by
  norm_num [shoelace,Late768A01Cap02_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,Finset.sum_range_succ,cross]
private theorem Late768A01Cap02_in_half : ∀ p ∈ Late768A01Cap02_chain, cross (core0 1-core0 2) p ≤ (8644614063331/100000000000000) := by
  intro p hp; simp only [Late768A01Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A01Cap02_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,plane,cross]

theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-1099766:ℝ)*(10000000*x.re)+(-1630109:ℝ)*(10000000*x.im) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A01Cap02_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A01Cap02_chain at hp
    simp only [Late768A01Cap02_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A01Cap02_chain Late768A01Cap02_cond (convex_convexHull ℝ {x | x ∈ Late768A01Cap02_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A01Cap02_area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap02_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap02_chain])
  have g := CapGeometry.straight_cap Late768A01Cap02_dir Late768A01Cap02_base_a Late768A01Cap02_base_b (CapGeometry.support_of_vertices _ _ Late768A01Cap02_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47762301528161/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A01Cap02_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthLate768A01Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A01Cap03_u_eq : (core0 1-core0 3) = plane ((-1643301/5000000),(24551/1250000)) := by
  rw [core0_val1,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A01Cap03_dir : (core0 1-core0 3) ≠ 0 := by
  rw [Late768A01Cap03_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A01Cap03_base_a : cross (core0 1-core0 3) (core0 3) = (4962017345119/50000000000000) := by
  rw [Late768A01Cap03_u_eq,core0_val3]; norm_num [plane,cross]
private theorem Late768A01Cap03_base_b : cross (core0 1-core0 3) (core0 1) = (4962017345119/50000000000000) := by
  rw [Late768A01Cap03_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A01Cap03_scale (x : ℂ) : (-196408:ℝ)*(10000000*x.re)+(-3286602:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 3) x := by
  rw [Late768A01Cap03_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A01Cap03_chain := [core0 3,core0 4,core0 5,core0 6,core0 7,core0 0,core0 1]
private theorem Late768A01Cap03_cond : FanConditions Late768A01Cap03_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A01Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A01Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
private theorem Late768A01Cap03_area_val : shoelace Late768A01Cap03_chain = (44467974841501/200000000000000) := by
  norm_num [shoelace,Late768A01Cap03_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,Finset.sum_range_succ,cross]
private theorem Late768A01Cap03_in_half : ∀ p ∈ Late768A01Cap03_chain, cross (core0 1-core0 3) p ≤ (4962017345119/50000000000000) := by
  intro p hp; simp only [Late768A01Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A01Cap03_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,plane,cross]

theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (-196408:ℝ)*(10000000*x.re)+(-3286602:ℝ)*(10000000*x.im) ≤ (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A01Cap03_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A01Cap03_chain at hp
    simp only [Late768A01Cap03_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A01Cap03_chain Late768A01Cap03_cond (convex_convexHull ℝ {x | x ∈ Late768A01Cap03_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A01Cap03_area_val] at flo
  have memA : core0 3 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap03_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap03_chain])
  have g := CapGeometry.straight_cap Late768A01Cap03_dir Late768A01Cap03_base_a Late768A01Cap03_base_b (CapGeometry.support_of_vertices _ _ Late768A01Cap03_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((44467974841501/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A01Cap03_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthLate768A01Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A01Cap04_u_eq : (core0 1-core0 4) = plane ((-7109659/10000000),(-951181/5000000)) := by
  rw [core0_val1,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A01Cap04_dir : (core0 1-core0 4) ≠ 0 := by
  rw [Late768A01Cap04_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A01Cap04_base_a : cross (core0 1-core0 4) (core0 4) = (513010186421/4000000000000) := by
  rw [Late768A01Cap04_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A01Cap04_base_b : cross (core0 1-core0 4) (core0 1) = (513010186421/4000000000000) := by
  rw [Late768A01Cap04_u_eq,core0_val1]; norm_num [plane,cross]
private theorem Late768A01Cap04_scale (x : ℂ) : (1902362:ℝ)*(10000000*x.re)+(-7109659:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 4) x := by
  rw [Late768A01Cap04_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A01Cap04_chain := [core0 4,core0 5,core0 6,core0 7,core0 0,core0 1]
private theorem Late768A01Cap04_cond : FanConditions Late768A01Cap04_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A01Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A01Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
private theorem Late768A01Cap04_area_val : shoelace Late768A01Cap04_chain = (7363854836541/40000000000000) := by
  norm_num [shoelace,Late768A01Cap04_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,Finset.sum_range_succ,cross]
private theorem Late768A01Cap04_in_half : ∀ p ∈ Late768A01Cap04_chain, cross (core0 1-core0 4) p ≤ (513010186421/4000000000000) := by
  intro p hp; simp only [Late768A01Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A01Cap04_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,plane,cross]

theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (1902362:ℝ)*(10000000*x.re)+(-7109659:ℝ)*(10000000*x.im) ≤ (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A01Cap04_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A01Cap04_chain at hp
    simp only [Late768A01Cap04_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A01Cap04_chain Late768A01Cap04_cond (convex_convexHull ℝ {x | x ∈ Late768A01Cap04_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A01Cap04_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap04_chain])
  have memB : core0 1 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap04_chain])
  have g := CapGeometry.straight_cap Late768A01Cap04_dir Late768A01Cap04_base_a Late768A01Cap04_base_b (CapGeometry.support_of_vertices _ _ Late768A01Cap04_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((7363854836541/40000000000000):ℝ)) flo budget_pos upper
  rw [Late768A01Cap04_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthLate768A01Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A01Cap05_u_eq : (core0 2-core0 4) = plane ((-109591/200000),(-187633/625000)) := by
  rw [core0_val2,core0_val4]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A01Cap05_dir : (core0 2-core0 4) ≠ 0 := by
  rw [Late768A01Cap05_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A01Cap05_base_a : cross (core0 2-core0 4) (core0 4) = (7550329627223/50000000000000) := by
  rw [Late768A01Cap05_u_eq,core0_val4]; norm_num [plane,cross]
private theorem Late768A01Cap05_base_b : cross (core0 2-core0 4) (core0 2) = (7550329627223/50000000000000) := by
  rw [Late768A01Cap05_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A01Cap05_scale (x : ℂ) : (3002128:ℝ)*(10000000*x.re)+(-5479550:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 4) x := by
  rw [Late768A01Cap05_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A01Cap05_chain := [core0 4,core0 5,core0 6,core0 7,core0 0,core0 1,core0 2]
private theorem Late768A01Cap05_cond : FanConditions Late768A01Cap05_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A01Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A01Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
private theorem Late768A01Cap05_area_val : shoelace Late768A01Cap05_chain = (47739292839957/200000000000000) := by
  norm_num [shoelace,Late768A01Cap05_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,Finset.sum_range_succ,cross]
private theorem Late768A01Cap05_in_half : ∀ p ∈ Late768A01Cap05_chain, cross (core0 2-core0 4) p ≤ (7550329627223/50000000000000) := by
  intro p hp; simp only [Late768A01Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A01Cap05_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,plane,cross]

theorem cap_5 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3002128:ℝ)*(10000000*x.re)+(-5479550:ℝ)*(10000000*x.im) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A01Cap05_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A01Cap05_chain at hp
    simp only [Late768A01Cap05_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A01Cap05_chain Late768A01Cap05_cond (convex_convexHull ℝ {x | x ∈ Late768A01Cap05_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A01Cap05_area_val] at flo
  have memA : core0 4 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap05_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap05_chain])
  have g := CapGeometry.straight_cap Late768A01Cap05_dir Late768A01Cap05_base_a Late768A01Cap05_base_b (CapGeometry.support_of_vertices _ _ Late768A01Cap05_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47739292839957/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A01Cap05_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_5
end FifthLate768A01Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A01Cap06_u_eq : (core0 2-core0 5) = plane ((-885449/1250000),(-3897377/10000000)) := by
  rw [core0_val2,core0_val5]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A01Cap06_dir : (core0 2-core0 5) ≠ 0 := by
  rw [Late768A01Cap06_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A01Cap06_base_a : cross (core0 2-core0 5) (core0 5) = (19486881102623/100000000000000) := by
  rw [Late768A01Cap06_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A01Cap06_base_b : cross (core0 2-core0 5) (core0 2) = (19486881102623/100000000000000) := by
  rw [Late768A01Cap06_u_eq,core0_val2]; norm_num [plane,cross]
private theorem Late768A01Cap06_scale (x : ℂ) : (3897377:ℝ)*(10000000*x.re)+(-7083592:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 5) x := by
  rw [Late768A01Cap06_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A01Cap06_chain := [core0 5,core0 6,core0 7,core0 0,core0 1,core0 2]
private theorem Late768A01Cap06_cond : FanConditions Late768A01Cap06_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 6 at h2
    interval_cases i <;> norm_num [Late768A01Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
  · intro i h1 h2
    change i+1 < 6 at h2
    have ub : i < 5 := by omega
    interval_cases i <;> norm_num [Late768A01Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
private theorem Late768A01Cap06_area_val : shoelace Late768A01Cap06_chain = (47649270583383/200000000000000) := by
  norm_num [shoelace,Late768A01Cap06_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,Finset.sum_range_succ,cross]
private theorem Late768A01Cap06_in_half : ∀ p ∈ Late768A01Cap06_chain, cross (core0 2-core0 5) p ≤ (19486881102623/100000000000000) := by
  intro p hp; simp only [Late768A01Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A01Cap06_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,plane,cross]

theorem cap_6 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (3897377:ℝ)*(10000000*x.re)+(-7083592:ℝ)*(10000000*x.im) ≤ (6164192654042845760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A01Cap06_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A01Cap06_chain at hp
    simp only [Late768A01Cap06_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A01Cap06_chain Late768A01Cap06_cond (convex_convexHull ℝ {x | x ∈ Late768A01Cap06_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A01Cap06_area_val] at flo
  have memA : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap06_chain])
  have memB : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap06_chain])
  have g := CapGeometry.straight_cap Late768A01Cap06_dir Late768A01Cap06_base_a Late768A01Cap06_base_b (CapGeometry.support_of_vertices _ _ Late768A01Cap06_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47649270583383/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A01Cap06_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_6
end FifthLate768A01Caps
end

section
open FifthStrict FifthStrict.Inner FifthLate768A01 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A01Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem Late768A01Cap07_u_eq : (core0 5-core0 7) = plane ((2330427/2500000),(-552029/10000000)) := by
  rw [core0_val5,core0_val7]; apply Complex.ext <;> norm_num [plane]
private theorem Late768A01Cap07_dir : (core0 5-core0 7) ≠ 0 := by
  rw [Late768A01Cap07_u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem Late768A01Cap07_base_a : cross (core0 5-core0 7) (core0 7) = (2760144447971/100000000000000) := by
  rw [Late768A01Cap07_u_eq,core0_val7]; norm_num [plane,cross]
private theorem Late768A01Cap07_base_b : cross (core0 5-core0 7) (core0 5) = (2760144447971/100000000000000) := by
  rw [Late768A01Cap07_u_eq,core0_val5]; norm_num [plane,cross]
private theorem Late768A01Cap07_scale (x : ℂ) : (552029:ℝ)*(10000000*x.re)+(9321708:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 5-core0 7) x := by
  rw [Late768A01Cap07_u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def Late768A01Cap07_chain := [core0 7,core0 0,core0 1,core0 2,core0 3,core0 4,core0 5]
private theorem Late768A01Cap07_cond : FanConditions Late768A01Cap07_chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 7 at h2
    interval_cases i <;> norm_num [Late768A01Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
  · intro i h1 h2
    change i+1 < 7 at h2
    have ub : i < 6 := by omega
    interval_cases i <;> norm_num [Late768A01Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,cross]
private theorem Late768A01Cap07_area_val : shoelace Late768A01Cap07_chain = (47752870558703/200000000000000) := by
  norm_num [shoelace,Late768A01Cap07_chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,Finset.sum_range_succ,cross]
private theorem Late768A01Cap07_in_half : ∀ p ∈ Late768A01Cap07_chain, cross (core0 5-core0 7) p ≤ (2760144447971/100000000000000) := by
  intro p hp; simp only [Late768A01Cap07_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Late768A01Cap07_u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4, core0_val5, core0_val6, core0_val7,plane,cross]

theorem cap_7 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (552029:ℝ)*(10000000*x.re)+(9321708:ℝ)*(10000000*x.im) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ Late768A01Cap07_chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ Late768A01Cap07_chain at hp
    simp only [Late768A01Cap07_chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume Late768A01Cap07_chain Late768A01Cap07_cond (convex_convexHull ℝ {x | x ∈ Late768A01Cap07_chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [Late768A01Cap07_area_val] at flo
  have memA : core0 7 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap07_chain])
  have memB : core0 5 ∈ K := subset_convexHull ℝ _ (by simp [Late768A01Cap07_chain])
  have g := CapGeometry.straight_cap Late768A01Cap07_dir Late768A01Cap07_base_a Late768A01Cap07_base_b (CapGeometry.support_of_vertices _ _ Late768A01Cap07_in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((47752870558703/200000000000000):ℝ)) flo budget_pos upper
  rw [Late768A01Cap07_scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_7
end FifthLate768A01Caps
end

section
namespace Late768A01OuterData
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
-- source cell 270, route 8951-0-8, SHA256 c8b3b04546b32a5a021261570cb06a7a46f388faa014b15ce107f1457237b285, outer precision 32
def data_0_0 : Row := ⟨-1099766, -1630109, 3897377, -7083592, 552029, 9321708, -1506509, -2531385, 2323265, -1619156, -880095, 1836895, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 6164192654042845760058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_0 : valid data_0_0 = true := by decide +kernel
def data_0_1 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1506509, -2531385, 89255, -2374877, 342930, 1514090, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 16⟩
theorem row_0_1 : valid data_0_1 = true := by decide +kernel
def data_0_2 : Row := ⟨-196408, -3286602, 1902362, -7109659, 552029, 9321708, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 16⟩
theorem row_0_2 : valid data_0_2 = true := by decide +kernel
def data_0_3 : Row := ⟨-196408, -3286602, 1902362, -7109659, 552029, 9321708, -1506509, -2531385, -1506509, -2531385, 2467707, 447488, 4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_3 : valid data_0_3 = true := by decide +kernel
def data_0_4 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -1198025, 1882341, -1506509, -2531385, 2467707, 447488, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_4 : valid data_0_4 = true := by decide +kernel
def data_0_5 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1882341, -1198025, 2531385, -1506509, 1619156, 2323265, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_5 : valid data_0_5 = true := by decide +kernel
def data_0_6 : Row := ⟨-196408, -3286602, 1902362, -7109659, 552029, 9321708, -1882341, -1198025, -1882341, -1198025, 1619156, 2323265, 4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_6 : valid data_0_6 = true := by decide +kernel
def data_0_7 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -447488, 2467707, -1882341, -1198025, 1619156, 2323265, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_7 : valid data_0_7 = true := by decide +kernel
def data_0_8 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -447488, 2467707, -1882341, -1198025, 2527714, -1163425, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_8 : valid data_0_8 = true := by decide +kernel
def data_0_9 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -2467707, -447488, 1198025, -1882341, 1506509, 2531385, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_9 : valid data_0_9 = true := by decide +kernel
def data_0_10 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -2323265, 1619156, -2467707, -447488, 1506509, 2531385, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_10 : valid data_0_10 = true := by decide +kernel
def data_0_11 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1619156, -2323265, 447488, -2467707, -2531385, 1506509, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 128⟩
theorem row_0_11 : valid data_0_11 = true := by decide +kernel
def data_0_12 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 128⟩
theorem row_0_12 : valid data_0_12 = true := by decide +kernel
def data_0_13 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 64⟩
theorem row_0_13 : valid data_0_13 = true := by decide +kernel
def data_0_14 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 32⟩
theorem row_0_14 : valid data_0_14 = true := by decide +kernel
def data_0_15 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 16⟩
theorem row_0_15 : valid data_0_15 = true := by decide +kernel
def data_0_16 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1619156, -2323265, 447488, -2467707, 1882341, 1198025, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 8⟩
theorem row_0_16 : valid data_0_16 = true := by decide +kernel
def data_0_17 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_17 : valid data_0_17 = true := by decide +kernel
def data_0_18 : Row := ⟨-3897377, -2916407, 3002128, -5479550, 552029, 9321708, -2531385, 1506509, -1619156, -2323265, 1882341, 1198025, 7111929221520970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_18 : valid data_0_18 = true := by decide +kernel
def data_0_19 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1198025, -1882341, 342930, -1514090, 89255, 2374877, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 8⟩
theorem row_0_19 : valid data_0_19 = true := by decide +kernel
def data_0_20 : Row := ⟨-196408, -3286602, 1902362, -7109659, 552029, 9321708, -1198025, -1882341, -1198025, -1882341, 2323265, 1619156, 4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 8⟩
theorem row_0_20 : valid data_0_20 = true := by decide +kernel
def data_0_21 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_21 : valid data_0_21 = true := by decide +kernel
def data_0_22 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -1506509, 2531385, -1198025, -1882341, 2323265, 1619156, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
theorem row_0_22 : valid data_0_22 = true := by decide +kernel
def data_0_23 : Row := ⟨-1099766, -1630109, 3897377, -7083592, 552029, 9321708, -2531385, -1506509, 1882341, -1198025, 447488, 2467707, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 6164192654042845760058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_23 : valid data_0_23 = true := by decide +kernel
def data_0_24 : Row := ⟨-196408, -3286602, 1902362, -7109659, 552029, 9321708, -2531385, -1506509, -2531385, -1506509, 447488, 2467707, 4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589, 7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_24 : valid data_0_24 = true := by decide +kernel
def data_0_25 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -1619156, 2323265, -2531385, -1506509, 1514090, 342930, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_25 : valid data_0_25 = true := by decide +kernel
def data_0_26 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -1619156, 2323265, -2531385, -1506509, 1882341, -1198025, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 3, 4⟩
theorem row_0_26 : valid data_0_26 = true := by decide +kernel
def data_0_27 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -2323265, -1619156, 1506509, -2531385, 1198025, 1882341, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 2⟩
theorem row_0_27 : valid data_0_27 = true := by decide +kernel
def data_0_28 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 2, 4⟩
theorem row_0_28 : valid data_0_28 = true := by decide +kernel
def data_0_29 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -2467707, 447488, -2323265, -1619156, 1198025, 1882341, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 6, 8⟩
theorem row_0_29 : valid data_0_29 = true := by decide +kernel
def data_0_30 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -2467707, 447488, -2323265, -1619156, 1506509, -2531385, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 7, 8⟩
theorem row_0_30 : valid data_0_30 = true := by decide +kernel
def data_0_31 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -447488, -2467707, 1619156, -2323265, 2531385, 1506509, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 0, 4⟩
theorem row_0_31 : valid data_0_31 = true := by decide +kernel
def data_0_32 : Row := ⟨-2797611, -1286298, 3002128, -5479550, 552029, 9321708, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 4⟩
theorem row_0_32 : valid data_0_32 = true := by decide +kernel
def data_0_33 : Row := ⟨-1099766, -1630109, 3002128, -5479550, 552029, 9321708, -1882341, 1198025, -447488, -2467707, 2531385, 1506509, 2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589, 4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589, 904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589, 312500000000000000000000000000000000000000000000000000000000000000000000000000000, 1, 2⟩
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
end Late768A01OuterData
end

section
namespace FifthLate768A01AngularRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_0_0 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (25511149766235951525533492575171075657105414354536542211361489447658383006057852667261097602033597878829376:ℝ)+(-149043050286640794576287416875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-386967154581650289160177382424828924342894585645463457788638510552341616993942147332738902397966402121170624:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (25511149766235951525533492575171075657105414354536542211361489447658383006057852667261097602033597878829376:ℝ) (-149043050286640794576287416875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-386967154581650289160177382424828924342894585645463457788638510552341616993942147332738902397966402121170624:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_1 (t : ℝ) (hl : (2:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (3:ℝ)) : 0 < (4234505179141835143543814083103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(48566559172737668458259947500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-283098185704649473404195108416896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (4234505179141835143543814083103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ) (48566559172737668458259947500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-283098185704649473404195108416896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (2:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_2 (t : ℝ) (hl : (3:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (4:ℝ)) : 0 < (-25740569442961537444451547264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(169237334469137916086835222500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168972369293658275189092177264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-25740569442961537444451547264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (169237334469137916086835222500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-168972369293658275189092177264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (3:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_3 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-25740569442961537444451547264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(169237334469137916086835222500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168972369293658275189092177264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-25740569442961537444451547264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (169237334469137916086835222500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-168972369293658275189092177264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_4 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-158710279201460013709259070744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(656257478630415981584127956250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-391331648801117822361799185744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-158710279201460013709259070744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (656257478630415981584127956250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-391331648801117822361799185744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_5 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (22841927385232198066748131583103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(73553984248272291232808947500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-301705607910739836327399425916896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (22841927385232198066748131583103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ) (73553984248272291232808947500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-301705607910739836327399425916896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_6 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-14278756567824105359678903514872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(146740696922780787159126835000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180434182168795707273864821014872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-14278756567824105359678903514872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (146740696922780787159126835000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-180434182168795707273864821014872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_7 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-151164209789309823730648785744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(531174176338790808522261060000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-398877718213268012340409470744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-151164209789309823730648785744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (531174176338790808522261060000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-398877718213268012340409470744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_8 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-343079149006055334962536151994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(655846329009502750476740032500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-206962778996522501108522104494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-343079149006055334962536151994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (655846329009502750476740032500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-206962778996522501108522104494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_9 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (17952702413554088407261220958103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(149393166870605544905950312500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-296816382939061726667912515291896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (17952702413554088407261220958103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ) (149393166870605544905950312500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-296816382939061726667912515291896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_10 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-71371615936354092295773502166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(281105985592234037086373310000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-207492064589153545964877792166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-71371615936354092295773502166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (281105985592234037086373310000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-207492064589153545964877792166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_11 (t : ℝ) (hl : (0:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (1:ℝ)) : 0 < (1121152533363199412861007833103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(-136120448652799453669104290000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-279984833058870837673512302166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (1121152533363199412861007833103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ) (-136120448652799453669104290000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-279984833058870837673512302166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (0:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_12 (t : ℝ) (hl : (1:ℝ) ≤ (128:ℝ)*t) (hu : (128:ℝ)*t ≤ (2:ℝ)) : 0 < (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (1:ℝ) (128:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_13 (t : ℝ) (hl : (1:ℝ) ≤ (64:ℝ)*t) (hu : (64:ℝ)*t ≤ (2:ℝ)) : 0 < (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (1:ℝ) (64:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_14 (t : ℝ) (hl : (1:ℝ) ≤ (32:ℝ)*t) (hu : (32:ℝ)*t ≤ (2:ℝ)) : 0 < (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (1:ℝ) (32:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_15 (t : ℝ) (hl : (1:ℝ) ≤ (16:ℝ)*t) (hu : (16:ℝ)*t ≤ (2:ℝ)) : 0 < (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (1:ℝ) (16:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_16 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_17 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-89578534779462052899305546994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(598581265383043006583709967500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-460463393223115783171752709494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-89578534779462052899305546994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (598581265383043006583709967500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-460463393223115783171752709494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_18 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-159960248502656375593571127176141914134816781596049422774443616848675762529854305722866996730705512801392337:ℝ)+(918533328623036735323927131250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-666512940238822002856232832176141914134816781596049422774443616848675762529854305722866996730705512801392337:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-159960248502656375593571127176141914134816781596049422774443616848675762529854305722866996730705512801392337:ℝ) (918533328623036735323927131250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-666512940238822002856232832176141914134816781596049422774443616848675762529854305722866996730705512801392337:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_19 (t : ℝ) (hl : (0:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (1:ℝ)) : 0 < (6039477113855486874364870958103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(10043718651986091486470131250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-284903157639363125135016165291896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (6039477113855486874364870958103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ) (10043718651986091486470131250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-284903157639363125135016165291896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (0:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_20 (t : ℝ) (hl : (1:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (2:ℝ)) : 0 < (-14693646606711239714134469764872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(147674942093645384894017482500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180019292129908572919409254764872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-14693646606711239714134469764872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (147674942093645384894017482500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-180019292129908572919409254764872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (1:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_21 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-114266271314319701143311844494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(617536456574693314108332806250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-435775656688258134927746411994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-114266271314319701143311844494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (617536456574693314108332806250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-435775656688258134927746411994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_22 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-114266271314319701143311844494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(617536456574693314108332806250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-435775656688258134927746411994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-114266271314319701143311844494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (617536456574693314108332806250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-435775656688258134927746411994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_23 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (34164804633966741164128831012671075657105414354536542211361489447658383006057852667261097602033597878829376:ℝ)+(36299929916297995444799925000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-395620809449381078798772720862328924342894585645463457788638510552341616993942147332738902397966402121170624:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (34164804633966741164128831012671075657105414354536542211361489447658383006057852667261097602033597878829376:ℝ) (36299929916297995444799925000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-395620809449381078798772720862328924342894585645463457788638510552341616993942147332738902397966402121170624:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_24 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-4876733946774149490787793514872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(122256361847307910365657950000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-189836204789845663142755931014872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-4876733946774149490787793514872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (122256361847307910365657950000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-189836204789845663142755931014872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_25 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-230704059413842643606635339494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(624989568243730310162750696250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-319337868588735192464422916994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-230704059413842643606635339494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (624989568243730310162750696250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-319337868588735192464422916994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_26 (t : ℝ) (hl : (3:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (4:ℝ)) : 0 < (-315631757121840926486969725119416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(676366787105556688542643935000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234410170880736909584088531369416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-315631757121840926486969725119416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (676366787105556688542643935000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-234410170880736909584088531369416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (3:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_27 (t : ℝ) (hl : (0:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (1:ℝ)) : 0 < (26794440488240286542548023458103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(104184244991869132292965480000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-305658121013747924803199317791896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (26794440488240286542548023458103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ) (104184244991869132292965480000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-305658121013747924803199317791896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (0:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_28 (t : ℝ) (hl : (2:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (3:ℝ)) : 0 < (-52521228050806304976251304666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(259448267564312508583470145000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-226342452474701333284399989666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-52521228050806304976251304666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (259448267564312508583470145000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-226342452474701333284399989666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (2:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_29 (t : ℝ) (hl : (6:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (7:ℝ)) : 0 < (-52521228050806304976251304666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(259448267564312508583470145000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-226342452474701333284399989666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-52521228050806304976251304666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (259448267564312508583470145000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-226342452474701333284399989666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (6:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_30 (t : ℝ) (hl : (7:ℝ) ≤ (8:ℝ)*t) (hu : (8:ℝ)*t ≤ (8:ℝ)) : 0 < (-192342419290964224190562849666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(295703429211539570471098240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-86521261234543414070088444666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-192342419290964224190562849666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (295703429211539570471098240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-86521261234543414070088444666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (7:ℝ) (8:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_31 (t : ℝ) (hl : (0:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (1:ℝ)) : 0 < (8419874343015966105223472833103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(105821158056420810120474405000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-287283554868523604365874767166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (8419874343015966105223472833103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ) (105821158056420810120474405000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-287283554868523604365874767166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (0:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_32 (t : ℝ) (hl : (1:ℝ) ≤ (4:ℝ)*t) (hu : (4:ℝ)*t ≤ (2:ℝ)) : 0 < (-49774660920478459950027094494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(541282330841274362259875677500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-500267267082099376121031161994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-49774660920478459950027094494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (541282330841274362259875677500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-500267267082099376121031161994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ) (1:ℝ) (4:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
theorem row_0_33 (t : ℝ) (hl : (1:ℝ) ≤ (2:ℝ)*t) (hu : (2:ℝ)*t ≤ (2:ℝ)) : 0 < (-50013580829238903974756622166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(298010825830906799169268203750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-228850099696268734285894672166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 := by
  apply FifthAngular.interval_poly_pos (-50013580829238903974756622166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (298010825830906799169268203750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) (-228850099696268734285894672166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ) (1:ℝ) (2:ℝ) t (by norm_num) hl (by linarith) <;> norm_num
#print axioms row_0_0
end FifthLate768A01AngularRows
end

section
namespace Late768A01Charts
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
 | 0 => (25511149766235951525533492575171075657105414354536542211361489447658383006057852667261097602033597878829376:ℝ)+(-149043050286640794576287416875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-386967154581650289160177382424828924342894585645463457788638510552341616993942147332738902397966402121170624:ℝ)*t^2
 | 1 => (4234505179141835143543814083103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(48566559172737668458259947500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-283098185704649473404195108416896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 2 => (-25740569442961537444451547264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(169237334469137916086835222500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168972369293658275189092177264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2
 | 3 => (-25740569442961537444451547264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(169237334469137916086835222500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168972369293658275189092177264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2
 | 4 => (-158710279201460013709259070744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(656257478630415981584127956250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-391331648801117822361799185744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 5 => (22841927385232198066748131583103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(73553984248272291232808947500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-301705607910739836327399425916896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 6 => (-14278756567824105359678903514872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(146740696922780787159126835000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180434182168795707273864821014872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2
 | 7 => (-151164209789309823730648785744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(531174176338790808522261060000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-398877718213268012340409470744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 8 => (-343079149006055334962536151994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(655846329009502750476740032500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-206962778996522501108522104494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 9 => (17952702413554088407261220958103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(149393166870605544905950312500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-296816382939061726667912515291896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 10 => (-71371615936354092295773502166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(281105985592234037086373310000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-207492064589153545964877792166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 11 => (1121152533363199412861007833103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(-136120448652799453669104290000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-279984833058870837673512302166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 12 => (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 13 => (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 14 => (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 15 => (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 16 => (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 17 => (-89578534779462052899305546994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(598581265383043006583709967500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-460463393223115783171752709494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 18 => (-159960248502656375593571127176141914134816781596049422774443616848675762529854305722866996730705512801392337:ℝ)+(918533328623036735323927131250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-666512940238822002856232832176141914134816781596049422774443616848675762529854305722866996730705512801392337:ℝ)*t^2
 | 19 => (6039477113855486874364870958103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(10043718651986091486470131250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-284903157639363125135016165291896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 20 => (-14693646606711239714134469764872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(147674942093645384894017482500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180019292129908572919409254764872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2
 | 21 => (-114266271314319701143311844494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(617536456574693314108332806250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-435775656688258134927746411994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 22 => (-114266271314319701143311844494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(617536456574693314108332806250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-435775656688258134927746411994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 23 => (34164804633966741164128831012671075657105414354536542211361489447658383006057852667261097602033597878829376:ℝ)+(36299929916297995444799925000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-395620809449381078798772720862328924342894585645463457788638510552341616993942147332738902397966402121170624:ℝ)*t^2
 | 24 => (-4876733946774149490787793514872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(122256361847307910365657950000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-189836204789845663142755931014872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2
 | 25 => (-230704059413842643606635339494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(624989568243730310162750696250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-319337868588735192464422916994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 26 => (-315631757121840926486969725119416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(676366787105556688542643935000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234410170880736909584088531369416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 27 => (26794440488240286542548023458103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(104184244991869132292965480000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-305658121013747924803199317791896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 28 => (-52521228050806304976251304666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(259448267564312508583470145000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-226342452474701333284399989666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 29 => (-52521228050806304976251304666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(259448267564312508583470145000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-226342452474701333284399989666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 30 => (-192342419290964224190562849666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(295703429211539570471098240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-86521261234543414070088444666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 31 => (8419874343015966105223472833103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(105821158056420810120474405000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-287283554868523604365874767166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | 32 => (-49774660920478459950027094494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(541282330841274362259875677500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-500267267082099376121031161994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2
 | 33 => (-50013580829238903974756622166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(298010825830906799169268203750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-228850099696268734285894672166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2
 | _ => 0
theorem chart_0_0_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 0 (by decide) (by decide)
    change (25511149766235951525533492575171075657105414354536542211361489447658383006057852667261097602033597878829376:ℝ)+(-149043050286640794576287416875000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-386967154581650289160177382424828924342894585645463457788638510552341616993942147332738902397966402121170624:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_0 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/16
    ·
      have bad := hs 1 (by decide) (by decide)
      change (4234505179141835143543814083103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(48566559172737668458259947500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-283098185704649473404195108416896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A01AngularRows.row_0_1 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/4
      ·
        have bad := hs 2 (by decide) (by decide)
        change (-25740569442961537444451547264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(169237334469137916086835222500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168972369293658275189092177264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_2 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/2
        ·
          have bad := hs 3 (by decide) (by decide)
          change (-25740569442961537444451547264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(169237334469137916086835222500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-168972369293658275189092177264872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A01AngularRows.row_0_3 t (by linarith) (by linarith)
          linarith
        ·
          have bad := hs 4 (by decide) (by decide)
          change (-158710279201460013709259070744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(656257478630415981584127956250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-391331648801117822361799185744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A01AngularRows.row_0_4 t (by linarith) (by linarith)
          linarith
theorem chart_0_0_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 5 (by decide) (by decide)
    change (22841927385232198066748131583103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(73553984248272291232808947500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-301705607910739836327399425916896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_5 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 6 (by decide) (by decide)
      change (-14278756567824105359678903514872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(146740696922780787159126835000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180434182168795707273864821014872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A01AngularRows.row_0_6 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 7 (by decide) (by decide)
        change (-151164209789309823730648785744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(531174176338790808522261060000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-398877718213268012340409470744416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_7 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 8 (by decide) (by decide)
        change (-343079149006055334962536151994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(655846329009502750476740032500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-206962778996522501108522104494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_8 t (by linarith) (by linarith)
        linarith
theorem chart_0_0_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 9 (by decide) (by decide)
    change (17952702413554088407261220958103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(149393166870605544905950312500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-296816382939061726667912515291896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_9 t (by linarith) (by linarith)
    linarith
  ·
    have bad := hs 10 (by decide) (by decide)
    change (-71371615936354092295773502166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(281105985592234037086373310000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-207492064589153545964877792166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_10 t (by linarith) (by linarith)
    linarith
theorem chart_0_0_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 0 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/128
  ·
    have bad := hs 11 (by decide) (by decide)
    change (1121152533363199412861007833103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(-136120448652799453669104290000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-279984833058870837673512302166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_11 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/64
    ·
      have bad := hs 12 (by decide) (by decide)
      change (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A01AngularRows.row_0_12 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/32
      ·
        have bad := hs 13 (by decide) (by decide)
        change (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_13 t (by linarith) (by linarith)
        linarith
      ·
        by_cases cut3 : t ≤ (1:ℝ)/16
        ·
          have bad := hs 14 (by decide) (by decide)
          change (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
          have good := FifthLate768A01AngularRows.row_0_14 t (by linarith) (by linarith)
          linarith
        ·
          by_cases cut4 : t ≤ (1:ℝ)/8
          ·
            have bad := hs 15 (by decide) (by decide)
            change (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
            have good := FifthLate768A01AngularRows.row_0_15 t (by linarith) (by linarith)
            linarith
          ·
            by_cases cut5 : t ≤ (1:ℝ)/4
            ·
              have bad := hs 16 (by decide) (by decide)
              change (-377254959579830934395784666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(145846425155586391237505140000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-278486425565927807326255509666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
              have good := FifthLate768A01AngularRows.row_0_16 t (by linarith) (by linarith)
              linarith
            ·
              by_cases cut6 : t ≤ (1:ℝ)/2
              ·
                have bad := hs 17 (by decide) (by decide)
                change (-89578534779462052899305546994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(598581265383043006583709967500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-460463393223115783171752709494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A01AngularRows.row_0_17 t (by linarith) (by linarith)
                linarith
              ·
                have bad := hs 18 (by decide) (by decide)
                change (-159960248502656375593571127176141914134816781596049422774443616848675762529854305722866996730705512801392337:ℝ)+(918533328623036735323927131250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-666512940238822002856232832176141914134816781596049422774443616848675762529854305722866996730705512801392337:ℝ)*t^2 ≤ 0 at bad
                have good := FifthLate768A01AngularRows.row_0_18 t (by linarith) (by linarith)
                linarith
theorem chart_0_1_0 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 0 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/8
  ·
    have bad := hs 19 (by decide) (by decide)
    change (6039477113855486874364870958103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(10043718651986091486470131250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-284903157639363125135016165291896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_19 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/4
    ·
      have bad := hs 20 (by decide) (by decide)
      change (-14693646606711239714134469764872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(147674942093645384894017482500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-180019292129908572919409254764872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A01AngularRows.row_0_20 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (1:ℝ)/2
      ·
        have bad := hs 21 (by decide) (by decide)
        change (-114266271314319701143311844494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(617536456574693314108332806250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-435775656688258134927746411994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_21 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 22 (by decide) (by decide)
        change (-114266271314319701143311844494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(617536456574693314108332806250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-435775656688258134927746411994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_22 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_1 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 1 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 23 (by decide) (by decide)
    change (34164804633966741164128831012671075657105414354536542211361489447658383006057852667261097602033597878829376:ℝ)+(36299929916297995444799925000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-395620809449381078798772720862328924342894585645463457788638510552341616993942147332738902397966402121170624:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_23 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 24 (by decide) (by decide)
      change (-4876733946774149490787793514872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)+(122256361847307910365657950000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-189836204789845663142755931014872381726996112693700827920004771427929906210032344189772892836087948354718701:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A01AngularRows.row_0_24 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (3:ℝ)/4
      ·
        have bad := hs 25 (by decide) (by decide)
        change (-230704059413842643606635339494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(624989568243730310162750696250000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-319337868588735192464422916994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_25 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 26 (by decide) (by decide)
        change (-315631757121840926486969725119416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(676366787105556688542643935000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-234410170880736909584088531369416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_26 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 2 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/2
  ·
    have bad := hs 27 (by decide) (by decide)
    change (26794440488240286542548023458103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(104184244991869132292965480000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-305658121013747924803199317791896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_27 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (3:ℝ)/4
    ·
      have bad := hs 28 (by decide) (by decide)
      change (-52521228050806304976251304666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(259448267564312508583470145000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-226342452474701333284399989666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A01AngularRows.row_0_28 t (by linarith) (by linarith)
      linarith
    ·
      by_cases cut2 : t ≤ (7:ℝ)/8
      ·
        have bad := hs 29 (by decide) (by decide)
        change (-52521228050806304976251304666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(259448267564312508583470145000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-226342452474701333284399989666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_29 t (by linarith) (by linarith)
        linarith
      ·
        have bad := hs 30 (by decide) (by decide)
        change (-192342419290964224190562849666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(295703429211539570471098240000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-86521261234543414070088444666896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
        have good := FifthLate768A01AngularRows.row_0_30 t (by linarith) (by linarith)
        linarith
theorem chart_0_1_3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, hand_0 j = 1 → quarter_0 j = 3 → poly_0 j t ≤ 0) : False := by
  by_cases cut0 : t ≤ (1:ℝ)/4
  ·
    have bad := hs 31 (by decide) (by decide)
    change (8419874343015966105223472833103836280824929850019721110790643054978850082261325100800552735253349986472123:ℝ)+(105821158056420810120474405000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-287283554868523604365874767166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
    have good := FifthLate768A01AngularRows.row_0_31 t (by linarith) (by linarith)
    linarith
  ·
    by_cases cut1 : t ≤ (1:ℝ)/2
    ·
      have bad := hs 32 (by decide) (by decide)
      change (-49774660920478459950027094494416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)+(541282330841274362259875677500000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-500267267082099376121031161994416585298110124438381054508030206421858311872415706768838212026814007562791546:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A01AngularRows.row_0_32 t (by linarith) (by linarith)
      linarith
    ·
      have bad := hs 33 (by decide) (by decide)
      change (-50013580829238903974756622166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)+(298010825830906799169268203750000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*t+(-228850099696268734285894672166896163719175070149980278889209356945021149917738674899199447264746650013527877:ℝ)*t^2 ≤ 0 at bad
      have good := FifthLate768A01AngularRows.row_0_33 t (by linarith) (by linarith)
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
end Late768A01Charts
end

section
namespace Late768A01Raw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def support_0 (j : Nat) (t tx ty : ℝ) : Prop :=
 match j with
 | 0 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1506509:ℝ)+(-1630109:ℝ)*(-2531385:ℝ))+2*t*(-(-1099766:ℝ)*(-2531385:ℝ)+(-1630109:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3897377:ℝ)*(2323265:ℝ)+(-7083592:ℝ)*(-1619156:ℝ))+2*t*(-(3897377:ℝ)*(-1619156:ℝ)+(-7083592:ℝ)*(2323265:ℝ))+(1+t^2)*((3897377:ℝ)*tx+(-7083592:ℝ)*ty)) ≤ (6164192654042845760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(-880095:ℝ)+(9321708:ℝ)*(1836895:ℝ))+2*t*(-(552029:ℝ)*(1836895:ℝ)+(9321708:ℝ)*(-880095:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 1 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1506509:ℝ)+(-1630109:ℝ)*(-2531385:ℝ))+2*t*(-(-1099766:ℝ)*(-2531385:ℝ)+(-1630109:ℝ)*(-1506509:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(89255:ℝ)+(-5479550:ℝ)*(-2374877:ℝ))+2*t*(-(3002128:ℝ)*(-2374877:ℝ)+(-5479550:ℝ)*(89255:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(342930:ℝ)+(9321708:ℝ)*(1514090:ℝ))+2*t*(-(552029:ℝ)*(1514090:ℝ)+(9321708:ℝ)*(342930:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 2 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-1506509:ℝ)+(-3286602:ℝ)*(-2531385:ℝ))+2*t*(-(-196408:ℝ)*(-2531385:ℝ)+(-3286602:ℝ)*(-1506509:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3286602:ℝ)*ty)) ≤ (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1902362:ℝ)*(-1506509:ℝ)+(-7109659:ℝ)*(-2531385:ℝ))+2*t*(-(1902362:ℝ)*(-2531385:ℝ)+(-7109659:ℝ)*(-1506509:ℝ))+(1+t^2)*((1902362:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+2*t*(-(552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 3 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-1506509:ℝ)+(-3286602:ℝ)*(-2531385:ℝ))+2*t*(-(-196408:ℝ)*(-2531385:ℝ)+(-3286602:ℝ)*(-1506509:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3286602:ℝ)*ty)) ≤ (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1902362:ℝ)*(-1506509:ℝ)+(-7109659:ℝ)*(-2531385:ℝ))+2*t*(-(1902362:ℝ)*(-2531385:ℝ)+(-7109659:ℝ)*(-1506509:ℝ))+(1+t^2)*((1902362:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+2*t*(-(552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 4 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-1198025:ℝ)+(-1286298:ℝ)*(1882341:ℝ))+2*t*(-(-2797611:ℝ)*(1882341:ℝ)+(-1286298:ℝ)*(-1198025:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-1506509:ℝ)+(-5479550:ℝ)*(-2531385:ℝ))+2*t*(-(3002128:ℝ)*(-2531385:ℝ)+(-5479550:ℝ)*(-1506509:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+2*t*(-(552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 5 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1882341:ℝ)+(-1630109:ℝ)*(-1198025:ℝ))+2*t*(-(-1099766:ℝ)*(-1198025:ℝ)+(-1630109:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(2531385:ℝ)+(-5479550:ℝ)*(-1506509:ℝ))+2*t*(-(3002128:ℝ)*(-1506509:ℝ)+(-5479550:ℝ)*(2531385:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+2*t*(-(552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 6 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-1882341:ℝ)+(-3286602:ℝ)*(-1198025:ℝ))+2*t*(-(-196408:ℝ)*(-1198025:ℝ)+(-3286602:ℝ)*(-1882341:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3286602:ℝ)*ty)) ≤ (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1902362:ℝ)*(-1882341:ℝ)+(-7109659:ℝ)*(-1198025:ℝ))+2*t*(-(1902362:ℝ)*(-1198025:ℝ)+(-7109659:ℝ)*(-1882341:ℝ))+(1+t^2)*((1902362:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+2*t*(-(552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 7 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-447488:ℝ)+(-1286298:ℝ)*(2467707:ℝ))+2*t*(-(-2797611:ℝ)*(2467707:ℝ)+(-1286298:ℝ)*(-447488:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-1882341:ℝ)+(-5479550:ℝ)*(-1198025:ℝ))+2*t*(-(3002128:ℝ)*(-1198025:ℝ)+(-5479550:ℝ)*(-1882341:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+2*t*(-(552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 8 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-447488:ℝ)+(-1286298:ℝ)*(2467707:ℝ))+2*t*(-(-2797611:ℝ)*(2467707:ℝ)+(-1286298:ℝ)*(-447488:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-1882341:ℝ)+(-5479550:ℝ)*(-1198025:ℝ))+2*t*(-(3002128:ℝ)*(-1198025:ℝ)+(-5479550:ℝ)*(-1882341:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2527714:ℝ)+(9321708:ℝ)*(-1163425:ℝ))+2*t*(-(552029:ℝ)*(-1163425:ℝ)+(9321708:ℝ)*(2527714:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 9 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-2467707:ℝ)+(-1630109:ℝ)*(-447488:ℝ))+2*t*(-(-1099766:ℝ)*(-447488:ℝ)+(-1630109:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(1198025:ℝ)+(-5479550:ℝ)*(-1882341:ℝ))+2*t*(-(3002128:ℝ)*(-1882341:ℝ)+(-5479550:ℝ)*(1198025:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+2*t*(-(552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 10 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-2323265:ℝ)+(-1630109:ℝ)*(1619156:ℝ))+2*t*(-(-1099766:ℝ)*(1619156:ℝ)+(-1630109:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(-447488:ℝ))+2*t*(-(3002128:ℝ)*(-447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+2*t*(-(552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 11 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1619156:ℝ)+(-1630109:ℝ)*(-2323265:ℝ))+2*t*(-(-1099766:ℝ)*(-2323265:ℝ)+(-1630109:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+2*t*(-(3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(447488:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(-2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+2*t*(-(552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(-2531385:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 12 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1619156:ℝ)+(-1630109:ℝ)*(-2323265:ℝ))+2*t*(-(-1099766:ℝ)*(-2323265:ℝ)+(-1630109:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+2*t*(-(3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(447488:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 13 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1619156:ℝ)+(-1630109:ℝ)*(-2323265:ℝ))+2*t*(-(-1099766:ℝ)*(-2323265:ℝ)+(-1630109:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+2*t*(-(3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(447488:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 14 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1619156:ℝ)+(-1630109:ℝ)*(-2323265:ℝ))+2*t*(-(-1099766:ℝ)*(-2323265:ℝ)+(-1630109:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+2*t*(-(3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(447488:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 15 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1619156:ℝ)+(-1630109:ℝ)*(-2323265:ℝ))+2*t*(-(-1099766:ℝ)*(-2323265:ℝ)+(-1630109:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+2*t*(-(3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(447488:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 16 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1619156:ℝ)+(-1630109:ℝ)*(-2323265:ℝ))+2*t*(-(-1099766:ℝ)*(-2323265:ℝ)+(-1630109:ℝ)*(-1619156:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+2*t*(-(3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(447488:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 17 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-2531385:ℝ)+(-1286298:ℝ)*(1506509:ℝ))+2*t*(-(-2797611:ℝ)*(1506509:ℝ)+(-1286298:ℝ)*(-2531385:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-1619156:ℝ)+(-5479550:ℝ)*(-2323265:ℝ))+2*t*(-(3002128:ℝ)*(-2323265:ℝ)+(-5479550:ℝ)*(-1619156:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 18 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-3897377:ℝ)*(-2531385:ℝ)+(-2916407:ℝ)*(1506509:ℝ))+2*t*(-(-3897377:ℝ)*(1506509:ℝ)+(-2916407:ℝ)*(-2531385:ℝ))+(1+t^2)*((-3897377:ℝ)*tx+(-2916407:ℝ)*ty)) ≤ (7111929221520970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-1619156:ℝ)+(-5479550:ℝ)*(-2323265:ℝ))+2*t*(-(3002128:ℝ)*(-2323265:ℝ)+(-5479550:ℝ)*(-1619156:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+2*t*(-(552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 19 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1198025:ℝ)+(-1630109:ℝ)*(-1882341:ℝ))+2*t*(-(-1099766:ℝ)*(-1882341:ℝ)+(-1630109:ℝ)*(-1198025:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(342930:ℝ)+(-5479550:ℝ)*(-1514090:ℝ))+2*t*(-(3002128:ℝ)*(-1514090:ℝ)+(-5479550:ℝ)*(342930:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(89255:ℝ)+(9321708:ℝ)*(2374877:ℝ))+2*t*(-(552029:ℝ)*(2374877:ℝ)+(9321708:ℝ)*(89255:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 20 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-1198025:ℝ)+(-3286602:ℝ)*(-1882341:ℝ))+2*t*(-(-196408:ℝ)*(-1882341:ℝ)+(-3286602:ℝ)*(-1198025:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3286602:ℝ)*ty)) ≤ (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1902362:ℝ)*(-1198025:ℝ)+(-7109659:ℝ)*(-1882341:ℝ))+2*t*(-(1902362:ℝ)*(-1882341:ℝ)+(-7109659:ℝ)*(-1198025:ℝ))+(1+t^2)*((1902362:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+2*t*(-(552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 21 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-1506509:ℝ)+(-1286298:ℝ)*(2531385:ℝ))+2*t*(-(-2797611:ℝ)*(2531385:ℝ)+(-1286298:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-1198025:ℝ)+(-5479550:ℝ)*(-1882341:ℝ))+2*t*(-(3002128:ℝ)*(-1882341:ℝ)+(-5479550:ℝ)*(-1198025:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+2*t*(-(552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 22 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-1506509:ℝ)+(-1286298:ℝ)*(2531385:ℝ))+2*t*(-(-2797611:ℝ)*(2531385:ℝ)+(-1286298:ℝ)*(-1506509:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-1198025:ℝ)+(-5479550:ℝ)*(-1882341:ℝ))+2*t*(-(3002128:ℝ)*(-1882341:ℝ)+(-5479550:ℝ)*(-1198025:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2323265:ℝ)+(9321708:ℝ)*(1619156:ℝ))+2*t*(-(552029:ℝ)*(1619156:ℝ)+(9321708:ℝ)*(2323265:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 23 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-2531385:ℝ)+(-1630109:ℝ)*(-1506509:ℝ))+2*t*(-(-1099766:ℝ)*(-1506509:ℝ)+(-1630109:ℝ)*(-2531385:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3897377:ℝ)*(1882341:ℝ)+(-7083592:ℝ)*(-1198025:ℝ))+2*t*(-(3897377:ℝ)*(-1198025:ℝ)+(-7083592:ℝ)*(1882341:ℝ))+(1+t^2)*((3897377:ℝ)*tx+(-7083592:ℝ)*ty)) ≤ (6164192654042845760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+2*t*(-(552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 24 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-196408:ℝ)*(-2531385:ℝ)+(-3286602:ℝ)*(-1506509:ℝ))+2*t*(-(-196408:ℝ)*(-1506509:ℝ)+(-3286602:ℝ)*(-2531385:ℝ))+(1+t^2)*((-196408:ℝ)*tx+(-3286602:ℝ)*ty)) ≤ (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((1902362:ℝ)*(-2531385:ℝ)+(-7109659:ℝ)*(-1506509:ℝ))+2*t*(-(1902362:ℝ)*(-1506509:ℝ)+(-7109659:ℝ)*(-2531385:ℝ))+(1+t^2)*((1902362:ℝ)*tx+(-7109659:ℝ)*ty)) ≤ (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(447488:ℝ)+(9321708:ℝ)*(2467707:ℝ))+2*t*(-(552029:ℝ)*(2467707:ℝ)+(9321708:ℝ)*(447488:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 25 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-1619156:ℝ)+(-1286298:ℝ)*(2323265:ℝ))+2*t*(-(-2797611:ℝ)*(2323265:ℝ)+(-1286298:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-2531385:ℝ)+(-5479550:ℝ)*(-1506509:ℝ))+2*t*(-(3002128:ℝ)*(-1506509:ℝ)+(-5479550:ℝ)*(-2531385:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1514090:ℝ)+(9321708:ℝ)*(342930:ℝ))+2*t*(-(552029:ℝ)*(342930:ℝ)+(9321708:ℝ)*(1514090:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 26 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-1619156:ℝ)+(-1286298:ℝ)*(2323265:ℝ))+2*t*(-(-2797611:ℝ)*(2323265:ℝ)+(-1286298:ℝ)*(-1619156:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-2531385:ℝ)+(-5479550:ℝ)*(-1506509:ℝ))+2*t*(-(3002128:ℝ)*(-1506509:ℝ)+(-5479550:ℝ)*(-2531385:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(-1198025:ℝ))+2*t*(-(552029:ℝ)*(-1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 27 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-2323265:ℝ)+(-1630109:ℝ)*(-1619156:ℝ))+2*t*(-(-1099766:ℝ)*(-1619156:ℝ)+(-1630109:ℝ)*(-2323265:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(1506509:ℝ)+(-5479550:ℝ)*(-2531385:ℝ))+2*t*(-(3002128:ℝ)*(-2531385:ℝ)+(-5479550:ℝ)*(1506509:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+2*t*(-(552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 28 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-2467707:ℝ)+(-1630109:ℝ)*(447488:ℝ))+2*t*(-(-1099766:ℝ)*(447488:ℝ)+(-1630109:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-2323265:ℝ)+(-5479550:ℝ)*(-1619156:ℝ))+2*t*(-(3002128:ℝ)*(-1619156:ℝ)+(-5479550:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+2*t*(-(552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 29 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-2467707:ℝ)+(-1630109:ℝ)*(447488:ℝ))+2*t*(-(-1099766:ℝ)*(447488:ℝ)+(-1630109:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-2323265:ℝ)+(-5479550:ℝ)*(-1619156:ℝ))+2*t*(-(3002128:ℝ)*(-1619156:ℝ)+(-5479550:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1198025:ℝ)+(9321708:ℝ)*(1882341:ℝ))+2*t*(-(552029:ℝ)*(1882341:ℝ)+(9321708:ℝ)*(1198025:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 30 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-2467707:ℝ)+(-1630109:ℝ)*(447488:ℝ))+2*t*(-(-1099766:ℝ)*(447488:ℝ)+(-1630109:ℝ)*(-2467707:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-2323265:ℝ)+(-5479550:ℝ)*(-1619156:ℝ))+2*t*(-(3002128:ℝ)*(-1619156:ℝ)+(-5479550:ℝ)*(-2323265:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(-2531385:ℝ))+2*t*(-(552029:ℝ)*(-2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 31 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-447488:ℝ)+(-1630109:ℝ)*(-2467707:ℝ))+2*t*(-(-1099766:ℝ)*(-2467707:ℝ)+(-1630109:ℝ)*(-447488:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(1619156:ℝ)+(-5479550:ℝ)*(-2323265:ℝ))+2*t*(-(3002128:ℝ)*(-2323265:ℝ)+(-5479550:ℝ)*(1619156:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+2*t*(-(552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 32 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-2797611:ℝ)*(-1882341:ℝ)+(-1286298:ℝ)*(1198025:ℝ))+2*t*(-(-2797611:ℝ)*(1198025:ℝ)+(-1286298:ℝ)*(-1882341:ℝ))+(1+t^2)*((-2797611:ℝ)*tx+(-1286298:ℝ)*ty)) ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+2*t*(-(3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(-447488:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+2*t*(-(552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | 33 => ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((-1099766:ℝ)*(-1882341:ℝ)+(-1630109:ℝ)*(1198025:ℝ))+2*t*(-(-1099766:ℝ)*(1198025:ℝ)+(-1630109:ℝ)*(-1882341:ℝ))+(1+t^2)*((-1099766:ℝ)*tx+(-1630109:ℝ)*ty)) ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((3002128:ℝ)*(-447488:ℝ)+(-5479550:ℝ)*(-2467707:ℝ))+2*t*(-(3002128:ℝ)*(-2467707:ℝ)+(-5479550:ℝ)*(-447488:ℝ))+(1+t^2)*((3002128:ℝ)*tx+(-5479550:ℝ)*ty)) ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2)) ∧ ((312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)*((1-t^2)*((552029:ℝ)*(2531385:ℝ)+(9321708:ℝ)*(1506509:ℝ))+2*t*(-(552029:ℝ)*(1506509:ℝ)+(9321708:ℝ)*(2531385:ℝ))+(1+t^2)*((552029:ℝ)*tx+(9321708:ℝ)*ty)) ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)*(1+t^2))
 | _ => True
theorem row_0_0 (t tx ty : ℝ) (h : support_0 0 t tx ty) : Late768A01Charts.poly_0 0 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (40240558568084:ℝ) (9351830079167:ℝ) (14143442963565:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3897377:ℝ) (-7083592:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2323265:ℝ) (-1619156:ℝ) (-880095:ℝ) (1836895:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6164192654042845760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_1 (t tx ty : ℝ) (h : support_0 1 t tx ty) : Late768A01Charts.poly_0 1 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (-2531385:ℝ) (89255:ℝ) (-2374877:ℝ) (342930:ℝ) (1514090:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_2 (t tx ty : ℝ) (h : support_0 2 t tx ty) : Late768A01Charts.poly_0 2 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21658001022407:ℝ) (16558409406:ℝ) (7648700658796:ℝ) (-196408:ℝ) (-3286602:ℝ) (1902362:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_3 (t tx ty : ℝ) (h : support_0 3 t tx ty) : Late768A01Charts.poly_0 3 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21658001022407:ℝ) (16558409406:ℝ) (7648700658796:ℝ) (-196408:ℝ) (-3286602:ℝ) (1902362:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_4 (t tx ty : ℝ) (h : support_0 4 t tx ty) : Late768A01Charts.poly_0 4 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1198025:ℝ) (1882341:ℝ) (-1506509:ℝ) (-2531385:ℝ) (2467707:ℝ) (447488:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_5 (t tx ty : ℝ) (h : support_0 5 t tx ty) : Late768A01Charts.poly_0 5 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2531385:ℝ) (-1506509:ℝ) (1619156:ℝ) (2323265:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_6 (t tx ty : ℝ) (h : support_0 6 t tx ty) : Late768A01Charts.poly_0 6 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21658001022407:ℝ) (16558409406:ℝ) (7648700658796:ℝ) (-196408:ℝ) (-3286602:ℝ) (1902362:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_7 (t tx ty : ℝ) (h : support_0 7 t tx ty) : Late768A01Charts.poly_0 7 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (1619156:ℝ) (2323265:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_8 (t tx ty : ℝ) (h : support_0 8 t tx ty) : Late768A01Charts.poly_0 8 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-447488:ℝ) (2467707:ℝ) (-1882341:ℝ) (-1198025:ℝ) (2527714:ℝ) (-1163425:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_9 (t tx ty : ℝ) (h : support_0 9 t tx ty) : Late768A01Charts.poly_0 9 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-2467707:ℝ) (-447488:ℝ) (1198025:ℝ) (-1882341:ℝ) (1506509:ℝ) (2531385:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_10 (t tx ty : ℝ) (h : support_0 10 t tx ty) : Late768A01Charts.poly_0 10 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-2323265:ℝ) (1619156:ℝ) (-2467707:ℝ) (-447488:ℝ) (1506509:ℝ) (2531385:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_11 (t tx ty : ℝ) (h : support_0 11 t tx ty) : Late768A01Charts.poly_0 11 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (-2531385:ℝ) (1506509:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_12 (t tx ty : ℝ) (h : support_0 12 t tx ty) : Late768A01Charts.poly_0 12 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_13 (t tx ty : ℝ) (h : support_0 13 t tx ty) : Late768A01Charts.poly_0 13 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_14 (t tx ty : ℝ) (h : support_0 14 t tx ty) : Late768A01Charts.poly_0 14 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_15 (t tx ty : ℝ) (h : support_0 15 t tx ty) : Late768A01Charts.poly_0 15 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_16 (t tx ty : ℝ) (h : support_0 16 t tx ty) : Late768A01Charts.poly_0 16 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (-2323265:ℝ) (447488:ℝ) (-2467707:ℝ) (1882341:ℝ) (1198025:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_17 (t tx ty : ℝ) (h : support_0 17 t tx ty) : Late768A01Charts.poly_0 17 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_18 (t tx ty : ℝ) (h : support_0 18 t tx ty) : Late768A01Charts.poly_0 18 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (34720269120113:ℝ) (30111299254446:ℝ) (-3897377:ℝ) (-2916407:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-2531385:ℝ) (1506509:ℝ) (-1619156:ℝ) (-2323265:ℝ) (1882341:ℝ) (1198025:ℝ) (7111929221520970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_19 (t tx ty : ℝ) (h : support_0 19 t tx ty) : Late768A01Charts.poly_0 19 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1198025:ℝ) (-1882341:ℝ) (342930:ℝ) (-1514090:ℝ) (89255:ℝ) (2374877:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_20 (t tx ty : ℝ) (h : support_0 20 t tx ty) : Late768A01Charts.poly_0 20 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21658001022407:ℝ) (16558409406:ℝ) (7648700658796:ℝ) (-196408:ℝ) (-3286602:ℝ) (1902362:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-1198025:ℝ) (-1882341:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_21 (t tx ty : ℝ) (h : support_0 21 t tx ty) : Late768A01Charts.poly_0 21 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_22 (t tx ty : ℝ) (h : support_0 22 t tx ty) : Late768A01Charts.poly_0 22 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1506509:ℝ) (2531385:ℝ) (-1198025:ℝ) (-1882341:ℝ) (2323265:ℝ) (1619156:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_23 (t tx ty : ℝ) (h : support_0 23 t tx ty) : Late768A01Charts.poly_0 23 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (40240558568084:ℝ) (9351830079167:ℝ) (14143442963565:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3897377:ℝ) (-7083592:ℝ) (552029:ℝ) (9321708:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (447488:ℝ) (2467707:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (6164192654042845760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_24 (t tx ty : ℝ) (h : support_0 24 t tx ty) : Late768A01Charts.poly_0 24 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (21658001022407:ℝ) (16558409406:ℝ) (7648700658796:ℝ) (-196408:ℝ) (-3286602:ℝ) (1902362:ℝ) (-7109659:ℝ) (552029:ℝ) (9321708:ℝ) (-2531385:ℝ) (-1506509:ℝ) (-2531385:ℝ) (-1506509:ℝ) (447488:ℝ) (2467707:ℝ) (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_25 (t tx ty : ℝ) (h : support_0 25 t tx ty) : Late768A01Charts.poly_0 25 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1514090:ℝ) (342930:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_26 (t tx ty : ℝ) (h : support_0 26 t tx ty) : Late768A01Charts.poly_0 26 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1619156:ℝ) (2323265:ℝ) (-2531385:ℝ) (-1506509:ℝ) (1882341:ℝ) (-1198025:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_27 (t tx ty : ℝ) (h : support_0 27 t tx ty) : Late768A01Charts.poly_0 27 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (1198025:ℝ) (1882341:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_28 (t tx ty : ℝ) (h : support_0 28 t tx ty) : Late768A01Charts.poly_0 28 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_29 (t tx ty : ℝ) (h : support_0 29 t tx ty) : Late768A01Charts.poly_0 29 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1198025:ℝ) (1882341:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_30 (t tx ty : ℝ) (h : support_0 30 t tx ty) : Late768A01Charts.poly_0 30 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-2467707:ℝ) (447488:ℝ) (-2323265:ℝ) (-1619156:ℝ) (1506509:ℝ) (-2531385:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_31 (t tx ty : ℝ) (h : support_0 31 t tx ty) : Late768A01Charts.poly_0 31 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-447488:ℝ) (-2467707:ℝ) (1619156:ℝ) (-2323265:ℝ) (2531385:ℝ) (1506509:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_32 (t tx ty : ℝ) (h : support_0 32 t tx ty) : Late768A01Charts.poly_0 32 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (25368439040946:ℝ) (19191280597194:ℝ) (-2797611:ℝ) (-1286298:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
theorem row_0_33 (t tx ty : ℝ) (h : support_0 33 t tx ty) : Late768A01Charts.poly_0 33 t ≤ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have q := FifthAngular.raw_support_to_quadratic (31009831101574:ℝ) (9351830079167:ℝ) (10920018657252:ℝ) (-1099766:ℝ) (-1630109:ℝ) (3002128:ℝ) (-5479550:ℝ) (552029:ℝ) (9321708:ℝ) (-1882341:ℝ) (1198025:ℝ) (-447488:ℝ) (-2467707:ℝ) (2531385:ℝ) (1506509:ℝ) (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ) (312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) t tx ty (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃
  dsimp [Late768A01Charts.poly_0]
  norm_num at q ⊢
  nlinarith
#print axioms row_0_0
end Late768A01Raw
end

section
namespace Late768A01CapRows
noncomputable section
set_option linter.unusedSimpArgs false
open FifthGridMap FifthGridSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cap_0 (x y : ℝ) : Prop := (-2797611:ℝ)*x+(-1286298:ℝ)*y ≤ (4410487326730033260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_1 (x y : ℝ) : Prop := (-3897377:ℝ)*x+(-2916407:ℝ)*y ≤ (7111929221520970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_2 (x y : ℝ) : Prop := (-1099766:ℝ)*x+(-1630109:ℝ)*y ≤ (2740662034020970760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_3 (x y : ℝ) : Prop := (-196408:ℝ)*x+(-3286602:ℝ)*y ≤ (4169958069510658260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_4 (x y : ℝ) : Prop := (1902362:ℝ)*x+(-7109659:ℝ)*y ≤ (7466808266099095760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_5 (x y : ℝ) : Prop := (3002128:ℝ)*x+(-5479550:ℝ)*y ≤ (4765366371308158260058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_6 (x y : ℝ) : Prop := (3897377:ℝ)*x+(-7083592:ℝ)*y ≤ (6164192654042845760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
def cap_7 (x y : ℝ) : Prop := (552029:ℝ)*x+(9321708:ℝ)*y ≤ (904712457176595760058766440164143187018198613018091091953914935688515799479035281710730150589:ℝ)/312500000000000000000000000000000000000000000000000000000000000000000000000000000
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
theorem row_0_0 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A01Raw.support_0 0 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨8,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_1 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A01Raw.support_0 1 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_2 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A01Raw.support_0 2 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_3 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A01Raw.support_0 3 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_4 (t tx ty : ℝ) (hc : caps ids_0 0 0 t tx ty) : Late768A01Raw.support_0 4 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_5 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A01Raw.support_0 5 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_6 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A01Raw.support_0 6 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_7 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A01Raw.support_0 7 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_8 (t tx ty : ℝ) (hc : caps ids_0 0 1 t tx ty) : Late768A01Raw.support_0 8 t tx ty := by
  have h0 := hc 0 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨1,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_9 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A01Raw.support_0 9 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_10 (t tx ty : ℝ) (hc : caps ids_0 0 2 t tx ty) : Late768A01Raw.support_0 10 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_11 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A01Raw.support_0 11 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_12 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A01Raw.support_0 12 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_13 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A01Raw.support_0 13 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_14 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A01Raw.support_0 14 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_15 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A01Raw.support_0 15 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_16 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A01Raw.support_0 16 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_17 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A01Raw.support_0 17 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_18 (t tx ty : ℝ) (hc : caps ids_0 0 3 t tx ty) : Late768A01Raw.support_0 18 t tx ty := by
  have h0 := hc 1 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_1,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_19 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A01Raw.support_0 19 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨2,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_20 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A01Raw.support_0 20 t tx ty := by
  have h0 := hc 3 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_21 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A01Raw.support_0 21 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_22 (t tx ty : ℝ) (hc : caps ids_0 1 0 t tx ty) : Late768A01Raw.support_0 22 t tx ty := by
  have h0 := hc 0 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_23 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A01Raw.support_0 23 t tx ty := by
  have h0 := hc 2 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 6 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_6,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_24 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A01Raw.support_0 24 t tx ty := by
  have h0 := hc 3 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_3,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 4 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_4,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_25 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A01Raw.support_0 25 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨5,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_26 (t tx ty : ℝ) (hc : caps ids_0 1 1 t tx ty) : Late768A01Raw.support_0 26 t tx ty := by
  have h0 := hc 0 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_27 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A01Raw.support_0 27 t tx ty := by
  have h0 := hc 2 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_28 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A01Raw.support_0 28 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_29 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A01Raw.support_0 29 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_30 (t tx ty : ℝ) (hc : caps ids_0 1 2 t tx ty) : Late768A01Raw.support_0 30 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_31 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A01Raw.support_0 31 t tx ty := by
  have h0 := hc 2 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨3,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_32 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A01Raw.support_0 32 t tx ty := by
  have h0 := hc 0 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_0,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
theorem row_0_33 (t tx ty : ℝ) (hc : caps ids_0 1 3 t tx ty) : Late768A01Raw.support_0 33 t tx ty := by
  have h0 := hc 2 (by decide) ⟨9,by decide⟩
  norm_num [cap,cap_2,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h0
  simp only [add_div,sub_div,neg_div] at h0
  have h1 := hc 5 (by decide) ⟨4,by decide⟩
  norm_num [cap,cap_5,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h1
  simp only [add_div,sub_div,neg_div] at h1
  have h2 := hc 7 (by decide) ⟨0,by decide⟩
  norm_num [cap,cap_7,xx,yy,coord,grid,List.replicate,List.foldl,FifthGridMap.turn] at h2
  simp only [add_div,sub_div,neg_div] at h2
  simp only [Late768A01Raw.support_0]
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
end Late768A01CapRows
end

section
namespace Late768A01Position
open FifthGridMap FifthGridSupport FifthStrict.CircleChart Late768A01CapRows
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
end Late768A01Position
end

section
namespace Late768A01Container
open FifthGridMap FifthGridSupport FifthGridRigid FifthStrict FifthStrict.CircleChart Late768A01CapRows Late768A01Position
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
end Late768A01Container

end

section
namespace Late768A01Terminal
theorem terminal (hand quarter : Nat) (t tx ty : ℝ) (hh : hand < 2) (hq : quarter < 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : ∀ j, Late768A01Charts.hand_0 j = hand → Late768A01Charts.quarter_0 j = quarter → Late768A01Raw.support_0 j t tx ty) : False := by
  apply Late768A01Charts.terminal_0 hand quarter t hh hq ht0 ht1
  intro j hj hk
  have bound : j < 34 := by
    by_contra hn
    have hout : Late768A01Charts.hand_0 j = 99 := by
      unfold Late768A01Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact Late768A01Raw.row_0_0 t tx ty (hs 0 hj hk)
  case «1» => exact Late768A01Raw.row_0_1 t tx ty (hs 1 hj hk)
  case «2» => exact Late768A01Raw.row_0_2 t tx ty (hs 2 hj hk)
  case «3» => exact Late768A01Raw.row_0_3 t tx ty (hs 3 hj hk)
  case «4» => exact Late768A01Raw.row_0_4 t tx ty (hs 4 hj hk)
  case «5» => exact Late768A01Raw.row_0_5 t tx ty (hs 5 hj hk)
  case «6» => exact Late768A01Raw.row_0_6 t tx ty (hs 6 hj hk)
  case «7» => exact Late768A01Raw.row_0_7 t tx ty (hs 7 hj hk)
  case «8» => exact Late768A01Raw.row_0_8 t tx ty (hs 8 hj hk)
  case «9» => exact Late768A01Raw.row_0_9 t tx ty (hs 9 hj hk)
  case «10» => exact Late768A01Raw.row_0_10 t tx ty (hs 10 hj hk)
  case «11» => exact Late768A01Raw.row_0_11 t tx ty (hs 11 hj hk)
  case «12» => exact Late768A01Raw.row_0_12 t tx ty (hs 12 hj hk)
  case «13» => exact Late768A01Raw.row_0_13 t tx ty (hs 13 hj hk)
  case «14» => exact Late768A01Raw.row_0_14 t tx ty (hs 14 hj hk)
  case «15» => exact Late768A01Raw.row_0_15 t tx ty (hs 15 hj hk)
  case «16» => exact Late768A01Raw.row_0_16 t tx ty (hs 16 hj hk)
  case «17» => exact Late768A01Raw.row_0_17 t tx ty (hs 17 hj hk)
  case «18» => exact Late768A01Raw.row_0_18 t tx ty (hs 18 hj hk)
  case «19» => exact Late768A01Raw.row_0_19 t tx ty (hs 19 hj hk)
  case «20» => exact Late768A01Raw.row_0_20 t tx ty (hs 20 hj hk)
  case «21» => exact Late768A01Raw.row_0_21 t tx ty (hs 21 hj hk)
  case «22» => exact Late768A01Raw.row_0_22 t tx ty (hs 22 hj hk)
  case «23» => exact Late768A01Raw.row_0_23 t tx ty (hs 23 hj hk)
  case «24» => exact Late768A01Raw.row_0_24 t tx ty (hs 24 hj hk)
  case «25» => exact Late768A01Raw.row_0_25 t tx ty (hs 25 hj hk)
  case «26» => exact Late768A01Raw.row_0_26 t tx ty (hs 26 hj hk)
  case «27» => exact Late768A01Raw.row_0_27 t tx ty (hs 27 hj hk)
  case «28» => exact Late768A01Raw.row_0_28 t tx ty (hs 28 hj hk)
  case «29» => exact Late768A01Raw.row_0_29 t tx ty (hs 29 hj hk)
  case «30» => exact Late768A01Raw.row_0_30 t tx ty (hs 30 hj hk)
  case «31» => exact Late768A01Raw.row_0_31 t tx ty (hs 31 hj hk)
  case «32» => exact Late768A01Raw.row_0_32 t tx ty (hs 32 hj hk)
  case «33» => exact Late768A01Raw.row_0_33 t tx ty (hs 33 hj hk)
end Late768A01Terminal
end

section
namespace Late768A01Exclusion
open FifthStrict FifthStrict.CircleChart Late768A01CapRows Late768A01Container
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
  apply Late768A01Terminal.terminal h k t (10000000*B.re) (10000000*B.im) h.isLt k.isLt t0 t1
  intro j hj hk
  have hrow : caps ids_0 (Late768A01Charts.hand_0 j) (Late768A01Charts.quarter_0 j) t (10000000*B.re) (10000000*B.im) := by simpa [hj,hk] using caph
  have jb : j < 34 := by
    by_contra hn
    have hout : Late768A01Charts.hand_0 j = 99 := by
      unfold Late768A01Charts.hand_0
      split <;> omega
    omega
  interval_cases j
  case «0» => exact row_0_0 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «1» => exact row_0_1 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «2» => exact row_0_2 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «3» => exact row_0_3 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «4» => exact row_0_4 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «5» => exact row_0_5 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «6» => exact row_0_6 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «7» => exact row_0_7 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «8» => exact row_0_8 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «9» => exact row_0_9 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «10» => exact row_0_10 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «11» => exact row_0_11 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «12» => exact row_0_12 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «13» => exact row_0_13 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «14» => exact row_0_14 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «15» => exact row_0_15 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «16» => exact row_0_16 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «17» => exact row_0_17 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «18» => exact row_0_18 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «19» => exact row_0_19 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «20» => exact row_0_20 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «21» => exact row_0_21 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «22» => exact row_0_22 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «23» => exact row_0_23 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «24» => exact row_0_24 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «25» => exact row_0_25 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «26» => exact row_0_26 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «27» => exact row_0_27 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «28» => exact row_0_28 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «29» => exact row_0_29 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «30» => exact row_0_30 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «31» => exact row_0_31 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «32» => exact row_0_32 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
  case «33» => exact row_0_33 t (10000000*B.re) (10000000*B.im) (by simpa [Late768A01Charts.hand_0,Late768A01Charts.quarter_0] using hrow)
end Late768A01Exclusion
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict Late768A01CapRows Late768A01Container
open scoped ENNReal
namespace FifthLate768A01
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem budget_volume (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ U4) : volume (normHull5 p w) ≤ ENNReal.ofReal FifthLate768A01Caps.budget := by
  rw [← normArea_volume]
  apply ENNReal.ofReal_le_ofReal
  unfold FifthLate768A01Caps.budget
  linarith
theorem actual_caps (p : Placement) (w : ℂ ≃ᵢ ℂ) (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) (h : normArea5 p w ≤ U4) : containerCaps ids_0 (normHull5 p w) := by
  intro c hc x hx
  simp [ids_0] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FifthLate768A01Caps.cap_0 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A01Caps.cap_1 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A01Caps.cap_2 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A01Caps.cap_3 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A01Caps.cap_4 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A01Caps.cap_5 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A01Caps.cap_6 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
  · exact FifthLate768A01Caps.cap_7 (labeledVertex p) (actual_inside p box) (native4_subset5 p w) (normHull5_convex p w) (budget_volume p w h) x hx
end FifthLate768A01
end

section
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four FifthStrict
namespace FifthLate768A01
 theorem strict_five (p : Placement) (w : ℂ ≃ᵢ ℂ)
 (box : MoserWorm.GlobalStrict.Four.LastRectWide.InRaw sourceBox p) : U4 < normArea5 p w := by
  by_contra! cheap
  apply Late768A01Exclusion.no_pose (normHull5 p w) w (normHull5_convex p w)
  · intro z hz
    exact worm_subset5 p w ⟨z,hz,rfl⟩
  · exact actual_caps p w box cheap
#print axioms strict_five
theorem strict_native_box (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : WormCoverage.inBox WormCoverage.nativeReal (nativeCoord p) 0
      (MoserWorm.GlobalStrict.Four.Ordinary.book sourceBox)) : U4 < normArea5 p w :=
  strict_five p w (MoserWorm.GlobalStrict.Four.Ordinary.fromBook sourceBox p hit)
#print axioms strict_native_box
end FifthLate768A01
end
