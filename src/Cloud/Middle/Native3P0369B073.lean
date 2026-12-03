import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B073
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨18407061289487616,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25470896055380992,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2208255957449984,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨4906419815424768,[6, 12, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3195839157517312,[2, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7937490542791936,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7576946487612160,[11, 6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2354684732263168,[0, 2, 10, 1, 3, 6]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 0 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨18407061289487616,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25470896055380992,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2208255957449984,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨4906419815424768,[6, 12, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3195839157517312,[2, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7937490542791936,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7576946487612160,[11, 6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2354684732263168,[0, 2, 10, 1, 3, 6]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) .done (.branch (0,2) (.branch (1,3) (.branch (1,1) (.branch (0,1) .done .done) .done) .done) .done))))) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,3153,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR01LLL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨22737849116272384,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨17800759728882688,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨20757112188581376,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2517665310583040,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8244207693608448,[7, 8, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR01RLL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨22737849116272384,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨17800759728882688,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨20757112188581376,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2517665310583040,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8244207693608448,[7, 8, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR01RLR : native3View.lookup (369,3156,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3156,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 0 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR01RRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨22737849116272384,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨17800759728882688,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨20757112188581376,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2517665310583040,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8244207693608448,[7, 8, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR01RRR : native3View.lookup (369,3156,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3156,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,3156,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR02LL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨22737849116272384,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨17800759728882688,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨20757112188581376,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2517665310583040,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8244207693608448,[7, 8, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR02LLR : native3View.lookup (369,3156,2,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3156,2,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR02LRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨22737849116272384,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨17800759728882688,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨20757112188581376,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2517665310583040,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8244207693608448,[7, 8, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR02LRR : native3View.lookup (369,3156,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3156,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,3156,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨35733349676984832,[8, 10, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨36324244360943104,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (369,3187,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3187,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR03RRL : native3View.lookup (369,3187,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3187,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (369,3187,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3187,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 0 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,3187,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨35733349676984832,[8, 10, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨36324244360943104,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR04RRL : native3View.lookup (369,3187,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3187,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,3187,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨49480116486354944,[11, 6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7622590598743808,[2, 10, 11, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6190285482055680,[0, 8, 10, 1, 3, 6]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8764601470773504,[0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,3) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨49480116486354944,[11, 6, 12, 0, 8, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7622590598743808,[2, 10, 11, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6190285482055680,[0, 8, 10, 1, 3, 6]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8764601470773504,[0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,3190,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 6]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,3190,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (369,3275,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3275,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (369,3275,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3275,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 0 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (369,3275,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3275,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,3275,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (369,3275,3,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3275,3,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,3275,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09LL : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09LLL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (369,3275,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3275,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (369,3275,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3275,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 0 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,3275,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,3275,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨57908567504992256,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨14149026532935680,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,3288,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨57908567504992256,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨14149026532935680,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (369,3288,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3288,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (369,3288,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3288,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (369,3288,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3288,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,3288,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨57908567504992256,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨14149026532935680,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 3, 1, 11, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (369,3288,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3288,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,3288,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2959990855089260,-2690900777353873)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]

def boxR14LLL : Box := [(66026219018932111,68384298269608258),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]

theorem exactR14LLL : native3View.lookup (369,3307,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3307,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(68384298269608258,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]

theorem exactR14LLR : native3View.lookup (369,3307,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3307,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

def boxR14RLL : Box := [(66026219018932111,68384298269608258),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

theorem exactR14RLL : native3View.lookup (369,3307,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3307,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(68384298269608258,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,3307,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2959990855089260,-2690900777353873)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨37546309902063104,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨24325547226647808,[1, 6, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨4913050056798208,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨5272686852418816,[6, 0, 9, 2, 10, 3]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)))) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

theorem exactR15RLL : native3View.lookup (369,3307,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3307,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(68384298269608258,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 3, 6]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2959990855089260,-2690900777353873)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,3307,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B073
