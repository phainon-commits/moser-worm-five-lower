import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B071
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR00LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR00LRR : native3View.lookup (270,8191,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8191,0,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR00RRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,8191,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4, 7, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4, 7, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4, 7, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,8191,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR02LLL : native3View.lookup (270,8191,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8191,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR02LRL : native3View.lookup (270,8191,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8191,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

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

def boxR02R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR02RLL : native3View.lookup (270,8191,3,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8191,3,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (270,8191,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR03LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR03LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR03LRL : native3View.lookup (270,8192,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8192,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR03LRR : native3View.lookup (270,8192,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8192,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR03RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR03RRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R03 : hybridView.lookup (270,8192,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR04LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR04RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8192,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR05LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR05LLL : native3View.lookup (270,8192,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8192,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR05LLR : native3View.lookup (270,8192,3,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8192,3,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R05 : hybridView.lookup (270,8192,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR06LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR06LLR : native3View.lookup (270,8192,4,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8192,4,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR06LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR06LRL : native3View.lookup (270,8192,5,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8192,5,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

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

def boxR06R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06RLL : native3View.lookup (270,8192,6,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8192,6,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06RLR : native3View.lookup (270,8192,7,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8192,7,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (270,8192,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR07LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR07LLR : native3View.lookup (270,8193,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8193,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR07RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (270,8193,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR08LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR08LLL : native3View.lookup (270,8193,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8193,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR08RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (270,8193,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR09LLR : native3View.lookup (270,8194,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR09LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR09LRR : native3View.lookup (270,8194,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR09RLR : native3View.lookup (270,8194,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR09RRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR09RRR : native3View.lookup (270,8194,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,8194,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR10LLR : native3View.lookup (270,8194,4,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,4,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR10LRR : native3View.lookup (270,8194,5,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,5,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR10RLR : native3View.lookup (270,8194,6,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,6,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10RRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR10RRR : native3View.lookup (270,8194,7,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,7,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8194,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11LLL : native3View.lookup (270,8194,8,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,8,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR11LLR : native3View.lookup (270,8194,9,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,9,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR11LRL : native3View.lookup (270,8194,10,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,10,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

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

def boxR11R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11RLL : native3View.lookup (270,8194,11,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,11,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8194,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12LLL : native3View.lookup (270,8194,12,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,12,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR12LRL : native3View.lookup (270,8194,13,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,13,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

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

def boxR12R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12RLL : native3View.lookup (270,8194,14,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,14,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,8194,15,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8194,15,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8194,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR13LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR13LLR : native3View.lookup (270,8195,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8195,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR13RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR13RLR : native3View.lookup (270,8195,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8195,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,8195,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR14LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR14LLR : native3View.lookup (270,8195,2,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8195,2,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR14RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR14RLR : native3View.lookup (270,8195,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8195,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8195,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR15LLL : native3View.lookup (270,8195,4,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8195,4,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR15RLL : native3View.lookup (270,8195,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8195,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8195,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B071
