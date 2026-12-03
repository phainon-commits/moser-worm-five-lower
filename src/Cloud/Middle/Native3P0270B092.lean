import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B092
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨64520924990791936,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7536669047136000,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00LRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨64520924990791936,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7536669047136000,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,1) .done .done))) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,8464,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨47211297276685312,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24498640539025408,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨347656222217216,[0, 5, 1, 4, 7]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (270,8468,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8468,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (270,8468,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8468,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (270,8468,6,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8468,6,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,8468,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨47211297276685312,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24498640539025408,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨347656222217216,[0, 5, 1, 4, 7]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02RLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR02RLL : native3View.lookup (270,8468,7,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8468,7,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02RRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR02RRL : native3View.lookup (270,8468,8,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8468,8,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8468,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨64784978669284864,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6355959211982336,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨916656156660736,[0, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (270,8469,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8469,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8469,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨64784978669284864,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6355959211982336,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨916656156660736,[0, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (270,8469,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8469,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨64784978669284864,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6355959211982336,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨916656156660736,[0, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (270,8469,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8469,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (270,8469,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨64784978669284864,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6355959211982336,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨916656156660736,[0, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR05LRL : native3View.lookup (270,8469,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8469,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨64784978669284864,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6355959211982336,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨916656156660736,[0, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05RRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR05RRL : native3View.lookup (270,8469,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8469,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,8469,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (270,8471,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRL : native3View.lookup (270,8471,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (270,8471,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,2,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,8471,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (270,8471,3,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,3,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (270,8471,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,8471,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (270,8471,5,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,5,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08LRL : native3View.lookup (270,8471,6,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,6,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,8471,7,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,7,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,8471,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (270,8471,8,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,8,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,8471,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR10LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR10LLL : native3View.lookup (270,8471,9,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,9,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR10LLR : native3View.lookup (270,8471,10,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,10,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 9]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR10RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done)) .done) .done))

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8471,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR11LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR11RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR11RLR : native3View.lookup (270,8471,11,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,11,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR11RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 9]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8471,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR12LLL : native3View.lookup (270,8471,12,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8471,12,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8471,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRL : native3View.lookup (270,8472,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done)))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (270,8472,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (270,8472,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (270,8472,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (270,8472,6,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,6,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (270,8472,7,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,7,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (270,8472,8,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,8,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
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

theorem source_R14 : hybridView.lookup (270,8472,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR15LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR15LLL : native3View.lookup (270,8472,9,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,9,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR15LLR : native3View.lookup (270,8472,10,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,10,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR15RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR15RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR15RLL : native3View.lookup (270,8472,11,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,11,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR15RLR : native3View.lookup (270,8472,12,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8472,12,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8472,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B092
