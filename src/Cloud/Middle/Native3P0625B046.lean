import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 8, 3, 1, 11, 5, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 1, 3, 11, 5, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) (.branch (1,3) .done (.branch (2,0) .done .done)) .done) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,2599,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR01RLL : native3View.lookup (625,2599,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2599,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨50275186101884416,[0, 6, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21782407936043520,[0, 6, 7, 8, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,2599,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨42360105982878976,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29697488055048960,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨42360105982878976,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29697488055048960,[0, 2, 1, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨42360105982878976,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29697488055048960,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨42360105982878976,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29697488055048960,[0, 2, 1, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,2604,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨42360105982878976,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29697488055048960,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (625,2604,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2604,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨42360105982878976,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29697488055048960,[0, 2, 1, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,2604,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨23181801970357248,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43606745127963392,[0, 2, 7, 1, 3, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5269046939607296,[7, 1, 3, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (625,2608,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2608,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (625,2608,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2608,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,2608,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨23181801970357248,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43606745127963392,[0, 2, 7, 1, 3, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5269046939607296,[7, 1, 3, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (625,2608,6,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2608,6,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (625,2608,7,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2608,7,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,2608,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨27116929097154304,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17258476837285120,[0, 2, 8, 1, 5]⟩,.terminal⟩,⟨⟨1967230096869376,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20513482912457984,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨5201475094161152,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (625,2612,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2612,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (625,2612,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2612,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨27116929097154304,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17258476837285120,[0, 2, 8, 1, 5]⟩,.terminal⟩,⟨⟨1967230096869376,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20513482912457984,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨5201475094161152,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (625,2612,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2612,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (625,2612,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2612,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,2612,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨27116929097154304,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17258476837285120,[0, 2, 8, 1, 5]⟩,.terminal⟩,⟨⟨1967230096869376,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20513482912457984,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨5201475094161152,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (625,2612,4,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2612,4,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (625,2612,5,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2612,5,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (625,2612,6,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2612,6,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨27116929097154304,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17258476837285120,[0, 2, 8, 1, 5]⟩,.terminal⟩,⟨⟨1967230096869376,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20513482912457984,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨5201475094161152,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,2612,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (625,2616,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2616,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done))

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,2616,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (625,2616,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2616,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,2616,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (625,2616,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2616,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (625,2616,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2616,3,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,2616,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨8685234818565376,[5, 0, 9, 6, 2, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34591112716475904,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14094521496434432,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5535646505939200,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨5056104706149120,[12, 0, 6, 2, 7, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4094973794363904,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (1,3) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))) .done)) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (625,2616,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2616,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,2616,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨42878788146856960,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15309184717869568,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13869621173201408,[5, 0, 6, 2, 8, 3]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,2617,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨42878788146856960,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15309184717869568,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13869621173201408,[5, 0, 6, 2, 8, 3]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,2617,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (625,2617,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2617,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (625,2617,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2617,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (625,2617,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2617,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (625,2617,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2617,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨42878788146856960,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15309184717869568,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13869621173201408,[5, 0, 6, 2, 8, 3]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,2617,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨42878788146856960,[0, 2, 7, 8, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15309184717869568,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13869621173201408,[5, 0, 6, 2, 8, 3]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,2617,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B046
