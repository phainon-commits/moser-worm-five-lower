import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B052
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,3323,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR01LLL : native3View.lookup (625,3325,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3325,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 8, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 1, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR01RLL : native3View.lookup (625,3325,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3325,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,3325,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 8, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 1, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done)))

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (625,3325,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3325,2,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR02RLL : native3View.lookup (625,3325,3,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3325,3,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 3, 1, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (625,3325,4,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3325,4,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,3325,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 8, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,3325,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨61075129611847936,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨10982464426080000,[4, 0, 2, 7, 8, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (625,3329,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3329,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (625,3329,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3329,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨61075129611847936,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨10982464426080000,[4, 0, 2, 7, 8, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (625,3329,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3329,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (625,3329,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3329,3,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (625,3329,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (0,0) (.branch (2,0) .done .done) .done) .done)))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05LRL : native3View.lookup (625,3333,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3333,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (625,3333,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3333,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,3333,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (625,3333,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3333,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (625,3333,3,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3333,3,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,3333,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (625,3361,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3361,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(20397725950284586,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (625,3361,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3361,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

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

theorem source_R07 : hybridView.lookup (625,3361,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (625,3361,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3361,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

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

theorem source_R08 : hybridView.lookup (625,3361,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨34678161164250624,[1, 5, 0, 6, 2, 7]⟩,.terminal⟩,⟨⟨8114476492060928,[6, 7, 8, 1, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29264956381616384,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (625,3366,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3366,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨34678161164250624,[1, 5, 0, 6, 2, 7]⟩,.terminal⟩,⟨⟨8114476492060928,[6, 7, 8, 1, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29264956381616384,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (625,3366,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3366,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨34678161164250624,[1, 5, 0, 6, 2, 7]⟩,.terminal⟩,⟨⟨8114476492060928,[6, 7, 8, 1, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29264956381616384,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (625,3366,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3366,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨34678161164250624,[1, 5, 0, 6, 2, 7]⟩,.terminal⟩,⟨⟨8114476492060928,[6, 7, 8, 1, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29264956381616384,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (625,3366,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3366,3,0),boxR09RRR,exactR09RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,3366,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨34678161164250624,[1, 5, 0, 6, 2, 7]⟩,.terminal⟩,⟨⟨8114476492060928,[6, 7, 8, 1, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29264956381616384,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (625,3366,4,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3366,4,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨34678161164250624,[1, 5, 0, 6, 2, 7]⟩,.terminal⟩,⟨⟨8114476492060928,[6, 7, 8, 1, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29264956381616384,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (625,3366,5,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3366,5,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨34678161164250624,[1, 5, 0, 6, 2, 7]⟩,.terminal⟩,⟨⟨8114476492060928,[6, 7, 8, 1, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29264956381616384,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (625,3366,6,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3366,6,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨34678161164250624,[1, 5, 0, 6, 2, 7]⟩,.terminal⟩,⟨⟨8114476492060928,[6, 7, 8, 1, 3, 5, 4, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29264956381616384,[5, 0, 6, 2, 7, 8, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (625,3366,7,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3366,7,0),boxR10RRR,exactR10RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,3366,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR11LLL : native3View.lookup (625,3368,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3368,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,3368,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR12LRL : native3View.lookup (625,3368,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3368,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-14530864197710906,-13992684042240132),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (625,3368,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3368,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-14530864197710906,-13992684042240132),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,3368,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨43867221544303104,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7372851997026048,[0, 6, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17479452015099648,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3338068481499136,[4, 0, 6, 2, 7, 8, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR13LRL : native3View.lookup (625,3385,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR13LRR : native3View.lookup (625,3385,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨43867221544303104,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7372851997026048,[0, 6, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17479452015099648,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3338068481499136,[4, 0, 6, 2, 7, 8, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RRL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR13RRL : native3View.lookup (625,3385,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR13RRR : native3View.lookup (625,3385,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,3385,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14LLL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR14LLL : native3View.lookup (625,3385,4,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,4,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR14LLR : native3View.lookup (625,3385,5,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,5,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR14LRL : native3View.lookup (625,3385,6,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,6,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR14LRR : native3View.lookup (625,3385,7,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,7,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR14RRL : native3View.lookup (625,3385,8,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,8,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR14RRR : native3View.lookup (625,3385,9,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,9,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,3385,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨43867221544303104,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7372851997026048,[0, 6, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17479452015099648,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3338068481499136,[4, 0, 6, 2, 7, 8, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR15RLL : native3View.lookup (625,3385,10,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,10,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR15RLR : native3View.lookup (625,3385,11,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,3385,11,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,3385,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B052
