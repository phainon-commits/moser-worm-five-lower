import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0737B016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(198078657056796327,212227132560853208),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(198078657056796327,212227132560853208),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 9, 1, 3, 4, 5, 10, 0]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(198078657056796327,212227132560853208),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR00RL : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(198078657056796327,212227132560853208),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 3, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 3 6 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(198078657056796327,212227132560853208),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 9, 1, 3, 8, 4, 5, 10]⟩,(.cut 3 9 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (737,2406,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR01RLL : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 1, 3, 8, 4, 5, 10]⟩,(.cut 4 10 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR01RLR : native3View.lookup (737,2406,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2406,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RRL : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 8, 4, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (737,2406,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2406,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (737,2406,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨42832830163094016,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨13755647352289280,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15469116522544640,[5, 0, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 3, 5, 10]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (737,2433,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨42832830163094016,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨13755647352289280,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15469116522544640,[5, 0, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RRL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 5, 10]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03RRR : native3View.lookup (737,2433,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2433,0,0),boxR03RRR,exactR03RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (737,2433,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 3, 5, 4, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 3, 8, 5, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done .done)))) .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨4360359622122240,[0, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨43940487393558016,[0, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23756747022247680,[1, 3, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04RLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR04RLL : native3View.lookup (737,2503,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2503,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 8, 5, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done)))) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨4360359622122240,[0, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨43940487393558016,[0, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23756747022247680,[1, 3, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (737,2503,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 12, 9, 1, 3, 4, 10, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 4 true (.side 7 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR05LLR : native3View.lookup (737,2512,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 12, 9, 1, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 12, 9, 1, 3, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 9, 1, 3, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (737,2512,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR06LLL : native3View.lookup (737,2512,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR06LLR : native3View.lookup (737,2512,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR06RLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 3, 4, 10]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done))

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR06RLR : native3View.lookup (737,2512,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 3, 4, 10, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,0) .done (.branch (1,3) (.branch (2,3) (.branch (2,1) .done (.branch (0,0) .done .done)) .done) .done)) .done)))

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (737,2512,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 1, 3, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR07LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 9, 1, 3, 5, 10, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR07LRR : native3View.lookup (737,2512,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 9, 1, 3, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (737,2512,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 5, 10, 11]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR08LRL : native3View.lookup (737,2512,5,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,5,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR08LRR : native3View.lookup (737,2512,6,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,6,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08RLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR08RLL : native3View.lookup (737,2512,7,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,7,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR08RLR : native3View.lookup (737,2512,8,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,8,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR08RRL : native3View.lookup (737,2512,9,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,9,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR08RRR : native3View.lookup (737,2512,10,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,10,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (737,2512,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR09LRL : native3View.lookup (737,2512,11,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,11,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR09LRR : native3View.lookup (737,2512,12,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,12,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 3, 5, 4, 10, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 5, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR09RRR : native3View.lookup (737,2512,13,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2512,13,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (737,2512,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 7, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10LRL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10LRR : native3View.lookup (737,2523,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2523,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (737,2523,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11LL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 7, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11LRL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (737,2524,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2524,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (737,2524,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12RL : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR12RLL : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (737,2533,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (737,2538,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RL : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 3, 4, 5, 10]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (737,2538,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(311266461089251372,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 12, 9, 1, 3, 4, 10, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 4 true (.side 7 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (0,1) .done .done))))

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR15LLR : native3View.lookup (737,2543,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2543,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 12, 9, 1, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,1) .done .done) .done)))

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 12, 9, 1, 3, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 9, 1, 3, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (737,2543,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0737B016
