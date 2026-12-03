import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B169
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR00LLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (625,6894,11,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6894,11,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR00LLR : native3View.lookup (625,6894,12,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6894,12,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (625,6894,13,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6894,13,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨24375977622895360,[7, 1, 3, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17999653223017216,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16767437041987840,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12914526150027520,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (0,0) .done .done))) .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,6894,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨42292417814126592,[0, 2, 3, 4, 5]⟩,.terminal⟩,⟨⟨12061208119649792,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨17703968104151552,[4, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,6902,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨42292417814126592,[0, 2, 3, 4, 5]⟩,.terminal⟩,⟨⟨12061208119649792,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨17703968104151552,[4, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (2,0) (.branch (2,1) .done .done) .done) .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨42292417814126592,[0, 2, 3, 4, 5]⟩,.terminal⟩,⟨⟨12061208119649792,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨17703968104151552,[4, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,6902,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (625,6902,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (625,6902,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (625,6902,4,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,4,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (625,6902,5,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,5,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,6902,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (625,6902,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (625,6902,7,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,7,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,6902,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨42292417814126592,[0, 2, 3, 4, 5]⟩,.terminal⟩,⟨⟨12061208119649792,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨17703968104151552,[4, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (625,6902,8,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,8,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨42292417814126592,[0, 2, 3, 4, 5]⟩,.terminal⟩,⟨⟨12061208119649792,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨17703968104151552,[4, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (625,6902,9,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,9,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,6902,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨42292417814126592,[0, 2, 3, 4, 5]⟩,.terminal⟩,⟨⟨12061208119649792,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨17703968104151552,[4, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (625,6902,10,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,10,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨42292417814126592,[0, 2, 3, 4, 5]⟩,.terminal⟩,⟨⟨12061208119649792,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨17703968104151552,[4, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (625,6902,11,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6902,11,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,6902,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,0) (.branch (1,1) .done .done) .done)) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (625,6912,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6912,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (625,6912,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6912,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,6912,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RLL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (625,6912,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6912,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,6912,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,6912,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (625,6912,3,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6912,3,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) .done))) .done)

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,6912,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,6955,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,6955,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (625,6955,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6955,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (625,6955,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6955,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (625,6955,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6955,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,3) .done (.branch (0,1) .done .done)) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,6955,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (625,6955,3,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6955,3,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR14LRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14LRL : native3View.lookup (625,6955,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6955,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (625,6955,5,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6955,5,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR14RRL : native3View.lookup (625,6955,6,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6955,6,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (0,3) (.branch (1,1) (.branch (2,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done) .done)) .done)

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,6955,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,6957,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B169
