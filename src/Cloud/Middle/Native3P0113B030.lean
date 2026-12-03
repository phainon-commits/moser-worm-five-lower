import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨28496459980565760,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13250272038907648,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨4265461030353152,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨21006408544668928,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3229455741257728,[7, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1809536702174720,[1, 7, 12, 0, 8, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,830,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (113,830,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,830,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (113,830,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,830,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨28496459980565760,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13250272038907648,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨4265461030353152,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨21006408544668928,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3229455741257728,[7, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1809536702174720,[1, 7, 12, 0, 8, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨28496459980565760,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13250272038907648,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨4265461030353152,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨21006408544668928,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3229455741257728,[7, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1809536702174720,[1, 7, 12, 0, 8, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,830,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨30257304234958080,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3486521962683904,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13736988274267904,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22362838469192192,[7, 12, 0, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2213941096825856,[7, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨30257304234958080,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3486521962683904,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13736988274267904,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22362838469192192,[7, 12, 0, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2213941096825856,[7, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨30257304234958080,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3486521962683904,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13736988274267904,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22362838469192192,[7, 12, 0, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2213941096825856,[7, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨30257304234958080,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3486521962683904,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13736988274267904,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22362838469192192,[7, 12, 0, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2213941096825856,[7, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,832,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨30257304234958080,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3486521962683904,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13736988274267904,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22362838469192192,[7, 12, 0, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2213941096825856,[7, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨30257304234958080,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3486521962683904,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13736988274267904,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22362838469192192,[7, 12, 0, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2213941096825856,[7, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,832,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨32730247803124224,[11, 7, 12, 0, 9, 5, 10, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10239046722007040,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15380912716392448,[10, 1, 7, 12, 0, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6895887735803136,[12, 0, 8, 2, 3, 1, 7]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6811499060601088,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨32730247803124224,[11, 7, 12, 0, 9, 5, 10, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10239046722007040,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15380912716392448,[10, 1, 7, 12, 0, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6895887735803136,[12, 0, 8, 2, 3, 1, 7]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6811499060601088,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,835,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨30258682326041344,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20575809336602624,[10, 1, 7, 12, 0, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12147773075378688,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5954944899001344,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3120384400903936,[7, 0, 2, 5, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) .done .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨30258682326041344,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20575809336602624,[10, 1, 7, 12, 0, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12147773075378688,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5954944899001344,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3120384400903936,[7, 0, 2, 5, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,837,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨30258682326041344,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20575809336602624,[10, 1, 7, 12, 0, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12147773075378688,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5954944899001344,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3120384400903936,[7, 0, 2, 5, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) .done .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨30258682326041344,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20575809336602624,[10, 1, 7, 12, 0, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12147773075378688,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5954944899001344,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3120384400903936,[7, 0, 2, 5, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,837,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨31812135203851008,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨14189859177466112,[0, 5, 3, 11, 7]⟩,.terminal⟩,⟨⟨3891887440840704,[0, 5, 10, 3, 1, 7]⟩,.terminal⟩,⟨⟨22163712215770112,[7, 0, 9, 5, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,842,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨31812135203851008,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨14189859177466112,[0, 5, 3, 11, 7]⟩,.terminal⟩,⟨⟨3891887440840704,[0, 5, 10, 3, 1, 7]⟩,.terminal⟩,⟨⟨22163712215770112,[7, 0, 9, 5, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,842,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨31812135203851008,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨14189859177466112,[0, 5, 3, 11, 7]⟩,.terminal⟩,⟨⟨3891887440840704,[0, 5, 10, 3, 1, 7]⟩,.terminal⟩,⟨⟨22163712215770112,[7, 0, 9, 5, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,842,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨31812135203851008,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨14189859177466112,[0, 5, 3, 11, 7]⟩,.terminal⟩,⟨⟨3891887440840704,[0, 5, 10, 3, 1, 7]⟩,.terminal⟩,⟨⟨22163712215770112,[7, 0, 9, 5, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(16998104958570488,17678029156913308),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,842,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (113,844,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,844,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨31778474849960192,[5, 3, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨24862397179657216,[7, 0, 9, 5, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11892155634305792,[0, 5, 3, 11, 7]⟩,.terminal⟩,⟨⟨3524566374004736,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,844,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR12LLL : native3View.lookup (113,844,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,844,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 1, 7, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨31778474849960192,[5, 3, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨24862397179657216,[7, 0, 9, 5, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11892155634305792,[0, 5, 3, 11, 7]⟩,.terminal⟩,⟨⟨3524566374004736,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,844,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨10783282873099008,[1, 7, 12, 0, 9, 5, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15557293803026944,[0, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨2629985537975296,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17524641592999680,[7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25562390230827008,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨10783282873099008,[1, 7, 12, 0, 9, 5, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15557293803026944,[0, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨2629985537975296,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17524641592999680,[7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25562390230827008,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,848,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 11, 3, 1, 7, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨10783282873099008,[1, 7, 12, 0, 9, 5, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15557293803026944,[0, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨2629985537975296,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17524641592999680,[7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25562390230827008,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 3, 1, 7, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨10783282873099008,[1, 7, 12, 0, 9, 5, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15557293803026944,[0, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨2629985537975296,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17524641592999680,[7, 12, 0, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25562390230827008,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,848,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR15LLL : native3View.lookup (113,850,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,850,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (113,850,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,850,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (113,850,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,850,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨35353142750839808,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5069314389864448,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14105228619869696,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15236866443017728,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2293041834336256,[7, 12, 0, 2, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,850,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B030
