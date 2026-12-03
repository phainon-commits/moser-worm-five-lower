import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B293
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨22490947763113728,[7, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14747046852653056,[7, 10, 1, 8, 12, 4, 0, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7901053838904320,[10, 1, 8, 4, 6, 2, 7]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨9505241271591168,[6, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7319365443552768,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10093938868112896,[7, 1, 11, 5, 4, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,28059,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨7060206567579136,[6, 2, 7, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1333779328856576,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18877301667627520,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44786306473864704,[6, 2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (768,28075,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28075,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨7060206567579136,[6, 2, 7, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1333779328856576,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18877301667627520,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44786306473864704,[6, 2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (768,28075,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28075,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨7060206567579136,[6, 2, 7, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1333779328856576,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18877301667627520,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44786306473864704,[6, 2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,28075,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR02LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,12379916066049770),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR02LLL : native3View.lookup (768,28079,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28079,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(12379916066049770,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨36648429317576192,[9, 6, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35409164720351744,[9, 6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨36648429317576192,[9, 6, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35409164720351744,[9, 6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨36648429317576192,[9, 6, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35409164720351744,[9, 6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,28079,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR03LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,12379916066049770),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR03LLL : native3View.lookup (768,28079,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28079,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(12379916066049770,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨36648429317576192,[9, 6, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35409164720351744,[9, 6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨36648429317576192,[9, 6, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35409164720351744,[9, 6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨36648429317576192,[9, 6, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35409164720351744,[9, 6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,28079,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨25929907156612352,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19864496446577664,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18949488122401792,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨838135598168064,[6, 2, 7, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3757595804297984,[4, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2717970909870080,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨25929907156612352,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19864496446577664,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18949488122401792,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨838135598168064,[6, 2, 7, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3757595804297984,[4, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2717970909870080,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR04RRR : native3View.lookup (768,28091,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28091,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,28091,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨41804102508532480,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26395150219447552,[7, 1, 11, 8, 12, 4, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3858341309947904,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-10225422953944712,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨41804102508532480,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26395150219447552,[7, 1, 11, 8, 12, 4, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3858341309947904,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (768,28101,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28101,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨41804102508532480,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26395150219447552,[7, 1, 11, 8, 12, 4, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3858341309947904,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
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

theorem source_R05 : hybridView.lookup (768,28101,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨48215551413190912,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11813818554495232,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12028224070241792,[9, 6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR06LRL : native3View.lookup (768,28129,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28129,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨48215551413190912,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11813818554495232,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12028224070241792,[9, 6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR06RRL : native3View.lookup (768,28129,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28129,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,28129,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨38674255075747840,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28747253560094208,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4636085402085888,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨38674255075747840,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28747253560094208,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4636085402085888,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (768,28132,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28132,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨38674255075747840,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28747253560094208,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4636085402085888,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (768,28132,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28132,1,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (768,28132,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨3928519627776768,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨66222813643093760,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1906260767057408,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR08RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,12379916066049770),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨3928519627776768,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨66222813643093760,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1906260767057408,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(12379916066049770,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,28134,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨32705721404665600,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨33919183431642368,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,.terminal⟩,⟨⟨5432689201619968,[6, 2, 7, 10, 1, 11, 12, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098)]

def boxR09RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (768,28141,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28141,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (768,28141,2,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28141,2,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,28141,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR10LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR10LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,28149,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR11LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR11LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (768,28149,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR11LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (768,28149,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (768,28149,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,28149,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR12LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR12LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

theorem exactR12LLR : native3View.lookup (768,28149,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR12LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

theorem exactR12LRR : native3View.lookup (768,28149,4,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,4,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR12RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

theorem exactR12RLR : native3View.lookup (768,28149,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def boxR12RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

theorem exactR12RRR : native3View.lookup (768,28149,6,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,6,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,28149,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR13LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (768,28149,7,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,7,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR13RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,28149,8,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,8,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨65652089223929088,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨295924701688320,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6109580112310528,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(8842797190035550,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,28149,9,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28149,9,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,28149,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨6890229581018880,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21577917725791744,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18256310681725184,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2232817399123712,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3599219360138752,[4, 0, 6, 2, 7, 1]⟩,(.rotate 5 .terminal)⟩,⟨⟨19501099290129664,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR14RRL : native3View.lookup (768,28157,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28157,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨6890229581018880,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21577917725791744,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18256310681725184,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2232817399123712,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3599219360138752,[4, 0, 6, 2, 7, 1]⟩,(.rotate 5 .terminal)⟩,⟨⟨19501099290129664,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (768,28157,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨6890229581018880,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21577917725791744,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18256310681725184,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2232817399123712,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3599219360138752,[4, 0, 6, 2, 7, 1]⟩,(.rotate 5 .terminal)⟩,⟨⟨19501099290129664,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR15RRL : native3View.lookup (768,28157,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28157,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨6890229581018880,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21577917725791744,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18256310681725184,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2232817399123712,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3599219360138752,[4, 0, 6, 2, 7, 1]⟩,(.rotate 5 .terminal)⟩,⟨⟨19501099290129664,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,28157,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B293
