import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0366B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(2992556924426729,5439393586742556),(7534522176590839,8610882487532388),(0,2067341740435378),(9500081844871703,11558247050706351),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (366,10575,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,2690900777353871)]

def boxR01LL : Box := [(11790396253380733,12969435878718806),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,2690900777353871)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit

def boxR01LR : Box := [(12969435878718806,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,2690900777353871)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(11790396253380733,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(2690900777353871,3229080932824645)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (366,10626,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR02L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,9687242798473936),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR02LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,9687242798473936),(0,10878787173485113),(8610882487532388,9687242798473936),(-10878787173485114,0),(0,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR02LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR02LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done))

theorem geometryR02LRLL : EfficientHigh.check ruleR02LRLL boxR02LRLL = true := by decide +kernel

theorem areaR02LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLL boxR02LRLL).symm.trans geometryR02LRLL) hit

def boxR02LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR02LRLR : EfficientHigh.check ruleR02LRLR boxR02LRLR = true := by decide +kernel

theorem areaR02LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLR boxR02LRLR).symm.trans geometryR02LRLR) hit

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRL 7 hit with left | right
  · exact areaR02LRLL p w left
  · exact areaR02LRLR p w right

def boxR02LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(9687242798473936,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (366,11004,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR03LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(8610882487532388,9687242798473936),(-10878787173485114,0),(0,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit

def boxR03LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR03LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR03LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LRLLL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LRLLLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LRLLLL : EfficientHigh.check ruleR03LRLLLL boxR03LRLLLL = true := by decide +kernel

theorem areaR03LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLLLL boxR03LRLLLL).symm.trans geometryR03LRLLLL) hit

def boxR03LRLLLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)

theorem geometryR03LRLLLR : EfficientHigh.check ruleR03LRLLLR boxR03LRLLLR = true := by decide +kernel

theorem areaR03LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLLLR boxR03LRLLLR).symm.trans geometryR03LRLLLR) hit

theorem areaR03LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLLL 0 hit with left | right
  · exact areaR03LRLLLL p w left
  · exact areaR03LRLLLR p w right

def boxR03LRLLR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LRLLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLLR : EfficientHigh.check ruleR03LRLLR boxR03LRLLR = true := by decide +kernel

theorem areaR03LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLLR boxR03LRLLR).symm.trans geometryR03LRLLR) hit

theorem areaR03LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLL 1 hit with left | right
  · exact areaR03LRLLL p w left
  · exact areaR03LRLLR p w right

def boxR03LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLRLL : EfficientHigh.check ruleR03LRLRLL boxR03LRLRLL = true := by decide +kernel

theorem areaR03LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRLL boxR03LRLRLL).symm.trans geometryR03LRLRLL) hit

def boxR03LRLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRLRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLRLR : EfficientHigh.check ruleR03LRLRLR boxR03LRLRLR = true := by decide +kernel

theorem areaR03LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRLR boxR03LRLRLR).symm.trans geometryR03LRLRLR) hit

theorem areaR03LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLRL 0 hit with left | right
  · exact areaR03LRLRLL p w left
  · exact areaR03LRLRLR p w right

def boxR03LRLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLRR : EfficientHigh.check ruleR03LRLRR boxR03LRLRR = true := by decide +kernel

theorem areaR03LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLRR boxR03LRLRR).symm.trans geometryR03LRLRR) hit

theorem areaR03LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLR 1 hit with left | right
  · exact areaR03LRLRL p w left
  · exact areaR03LRLRR p w right

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRL 7 hit with left | right
  · exact areaR03LRLL p w left
  · exact areaR03LRLR p w right

def boxR03LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (366,11004,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR04LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(8610882487532388,9687242798473936),(-10878787173485114,0),(0,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR04LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR04LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04LRLLL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done))

theorem geometryR04LRLLL : EfficientHigh.check ruleR04LRLLL boxR04LRLLL = true := by decide +kernel

theorem areaR04LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLL boxR04LRLLL).symm.trans geometryR04LRLLL) hit

def boxR04LRLLR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04LRLLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLLR : EfficientHigh.check ruleR04LRLLR boxR04LRLLR = true := by decide +kernel

theorem areaR04LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLR boxR04LRLLR).symm.trans geometryR04LRLLR) hit

theorem areaR04LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLL 1 hit with left | right
  · exact areaR04LRLLL p w left
  · exact areaR04LRLLR p w right

def boxR04LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLRLL : EfficientHigh.check ruleR04LRLRLL boxR04LRLRLL = true := by decide +kernel

theorem areaR04LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLRLL boxR04LRLRLL).symm.trans geometryR04LRLRLL) hit

def boxR04LRLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLRLR : EfficientHigh.check ruleR04LRLRLR boxR04LRLRLR = true := by decide +kernel

theorem areaR04LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLRLR boxR04LRLRLR).symm.trans geometryR04LRLRLR) hit

theorem areaR04LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLRL 0 hit with left | right
  · exact areaR04LRLRLL p w left
  · exact areaR04LRLRLR p w right

def boxR04LRLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLRR : EfficientHigh.check ruleR04LRLRR boxR04LRLRR = true := by decide +kernel

theorem areaR04LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLRR boxR04LRLRR).symm.trans geometryR04LRLRR) hit

theorem areaR04LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLR 1 hit with left | right
  · exact areaR04LRLRL p w left
  · exact areaR04LRLRR p w right

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRL 7 hit with left | right
  · exact areaR04LRLL p w left
  · exact areaR04LRLR p w right

def boxR04LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (366,11004,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR05L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR05LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(-10878787173485114,0),(0,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR05LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR05LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR05LRLL : EfficientHigh.check ruleR05LRLL boxR05LRLL = true := by decide +kernel

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLL boxR05LRLL).symm.trans geometryR05LRLL) hit

def boxR05LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LRLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LRLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LRLRLL : EfficientHigh.check ruleR05LRLRLL boxR05LRLRLL = true := by decide +kernel

theorem areaR05LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLL boxR05LRLRLL).symm.trans geometryR05LRLRLL) hit

def boxR05LRLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LRLRLR : EfficientHigh.check ruleR05LRLRLR boxR05LRLRLR = true := by decide +kernel

theorem areaR05LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLR boxR05LRLRLR).symm.trans geometryR05LRLRLR) hit

theorem areaR05LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRL 0 hit with left | right
  · exact areaR05LRLRLL p w left
  · exact areaR05LRLRLR p w right

def boxR05LRLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05LRLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LRLRR : EfficientHigh.check ruleR05LRLRR boxR05LRLRR = true := by decide +kernel

theorem areaR05LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRR boxR05LRLRR).symm.trans geometryR05LRLRR) hit

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLR 1 hit with left | right
  · exact areaR05LRLRL p w left
  · exact areaR05LRLRR p w right

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 7 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (366,11004,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR06L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR06LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(-10878787173485114,0),(0,8610882487532388)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR06LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR06LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR06LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LRLL : EfficientHigh.check ruleR06LRLL boxR06LRLL = true := by decide +kernel

theorem areaR06LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLL boxR06LRLL).symm.trans geometryR06LRLL) hit

def boxR06LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def boxR06LRLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def boxR06LRLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRLL : EfficientHigh.check ruleR06LRLRLL boxR06LRLRLL = true := by decide +kernel

theorem areaR06LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRLL boxR06LRLRLL).symm.trans geometryR06LRLRLL) hit

def boxR06LRLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRLR : EfficientHigh.check ruleR06LRLRLR boxR06LRLRLR = true := by decide +kernel

theorem areaR06LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRLR boxR06LRLRLR).symm.trans geometryR06LRLRLR) hit

theorem areaR06LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLRL 0 hit with left | right
  · exact areaR06LRLRLL p w left
  · exact areaR06LRLRLR p w right

def boxR06LRLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LRLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRR : EfficientHigh.check ruleR06LRLRR boxR06LRLRR = true := by decide +kernel

theorem areaR06LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRR boxR06LRLRR).symm.trans geometryR06LRLRR) hit

theorem areaR06LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLR 1 hit with left | right
  · exact areaR06LRLRL p w left
  · exact areaR06LRLRR p w right

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRL 7 hit with left | right
  · exact areaR06LRLL p w left
  · exact areaR06LRLR p w right

def boxR06LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (366,11004,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,14700195940820335)]

def boxR07L : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,14700195940820335)]

def boxR07LL : Box := [(0,4716158501352293),(152096111668611465,153864671106618575),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,14700195940820335)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨17641586667015680,[8, 3, 5, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4381486391187200,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨50034520979725056,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(0,4716158501352293),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,14700195940820335)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 5, 11, 6, 4, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,14700195940820335)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨17641586667015680,[8, 3, 5, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4381486391187200,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨50034520979725056,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (366,11006,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(152096111668611465,153864671106618575),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR08RLRL : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRL : EfficientHigh.check ruleR08RLRL boxR08RLRL = true := by decide +kernel

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRL boxR08RLRL).symm.trans geometryR08RLRL) hit

def boxR08RLRR : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLRRL : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLRRLL : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RLRRLL : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRLL : EfficientHigh.check ruleR08RLRRLL boxR08RLRRLL = true := by decide +kernel

theorem areaR08RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLL boxR08RLRRLL).symm.trans geometryR08RLRRLL) hit

def boxR08RLRRLR : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLRRLRL : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLRRLRLL : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(0,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 4, 6, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RLRRLRLL : EfficientHigh.check ruleR08RLRRLRLL boxR08RLRRLRLL = true := by decide +kernel

theorem areaR08RLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRLL boxR08RLRRLRLL).symm.trans geometryR08RLRRLRLL) hit

def boxR08RLRRLRLR : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLRRLRLRL : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLRRLRLRLL : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,16998104958570488),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RLRRLRLRLL : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRLRLRLL : EfficientHigh.check ruleR08RLRRLRLRLL boxR08RLRRLRLRLL = true := by decide +kernel

theorem areaR08RLRRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRLRLL boxR08RLRRLRLRLL).symm.trans geometryR08RLRRLRLRLL) hit

def boxR08RLRRLRLRLR : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16998104958570488,17678029156913308),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLRRLRLRLRL : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16998104958570488,17678029156913308),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RLRRLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLRRLRLRLRL : EfficientHigh.check ruleR08RLRRLRLRLRL boxR08RLRRLRLRLRL = true := by decide +kernel

theorem areaR08RLRRLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRLRLRL boxR08RLRRLRLRLRL).symm.trans geometryR08RLRRLRLRLRL) hit

def boxR08RLRRLRLRLRR : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16998104958570488,17678029156913308),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLRRLRLRLRRL : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16998104958570488,17678029156913308),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RLRRLRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRLRLRLRRL : EfficientHigh.check ruleR08RLRRLRLRLRRL boxR08RLRRLRLRLRRL = true := by decide +kernel

theorem areaR08RLRRLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRLRLRRL boxR08RLRRLRLRLRRL).symm.trans geometryR08RLRRLRLRLRRL) hit

def boxR08RLRRLRLRLRRR : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(16998104958570488,17678029156913308),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RLRRLRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RLRRLRLRLRRR : EfficientHigh.check ruleR08RLRRLRLRLRRR boxR08RLRRLRLRLRRR = true := by decide +kernel

theorem areaR08RLRRLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRLRLRRR boxR08RLRRLRLRLRRR).symm.trans geometryR08RLRRLRLRLRRR) hit

theorem areaR08RLRRLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLRLRLRR 8 hit with left | right
  · exact areaR08RLRRLRLRLRRL p w left
  · exact areaR08RLRRLRLRLRRR p w right

theorem areaR08RLRRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLRLRLR 6 hit with left | right
  · exact areaR08RLRRLRLRLRL p w left
  · exact areaR08RLRRLRLRLRR p w right

theorem areaR08RLRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLRLRL 3 hit with left | right
  · exact areaR08RLRRLRLRLL p w left
  · exact areaR08RLRRLRLRLR p w right

def boxR08RLRRLRLRR : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RLRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RLRRLRLRR : EfficientHigh.check ruleR08RLRRLRLRR boxR08RLRRLRLRR = true := by decide +kernel

theorem areaR08RLRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRLRR boxR08RLRRLRLRR).symm.trans geometryR08RLRRLRLRR) hit

theorem areaR08RLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLRLR 3 hit with left | right
  · exact areaR08RLRRLRLRL p w left
  · exact areaR08RLRRLRLRR p w right

theorem areaR08RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLRL 5 hit with left | right
  · exact areaR08RLRRLRLL p w left
  · exact areaR08RLRRLRLR p w right

def boxR08RLRRLRR : Box := [(4716158501352293,7074237752028440),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RLRRLRR : EfficientHigh.check ruleR08RLRRLRR boxR08RLRRLRR = true := by decide +kernel

theorem areaR08RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRR boxR08RLRRLRR).symm.trans geometryR08RLRRLRR) hit

theorem areaR08RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLR 3 hit with left | right
  · exact areaR08RLRRLRL p w left
  · exact areaR08RLRRLRR p w right

theorem areaR08RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRL 3 hit with left | right
  · exact areaR08RLRRLL p w left
  · exact areaR08RLRRLR p w right

def boxR08RLRRR : Box := [(7074237752028440,9432317002704587),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RLRRR : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRR : EfficientHigh.check ruleR08RLRRR boxR08RLRRR = true := by decide +kernel

theorem areaR08RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRR boxR08RLRRR).symm.trans geometryR08RLRRR) hit

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRR 0 hit with left | right
  · exact areaR08RLRRL p w left
  · exact areaR08RLRRR p w right

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 7 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (366,11008,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(152096111668611465,153864671106618575),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)]

def boxR09RLRL : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,15126057762736369)]

def ruleR09RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09RLRL : EfficientHigh.check ruleR09RLRL boxR09RLRL = true := by decide +kernel

theorem areaR09RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRL boxR09RLRL).symm.trans geometryR09RLRL) hit

def boxR09RLRR : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,15126057762736369)]

def ruleR09RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR09RLRR : EfficientHigh.check ruleR09RLRR boxR09RLRR = true := by decide +kernel

theorem areaR09RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRR boxR09RLRR).symm.trans geometryR09RLRR) hit

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLR 7 hit with left | right
  · exact areaR09RLRL p w left
  · exact areaR09RLRR p w right

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (366,11008,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(148558992792597245,152096111668611465),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(152096111668611465,153864671106618575),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR10RLRL : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR10RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done .done) .done)

theorem geometryR10RLRL : EfficientHigh.check ruleR10RLRL boxR10RLRL = true := by decide +kernel

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRL boxR10RLRL).symm.trans geometryR10RLRL) hit

def boxR10RLRR : Box := [(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR10RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] (.branch (0,0) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done .done)) .done))

theorem geometryR10RLRR : EfficientHigh.check ruleR10RLRR boxR10RLRR = true := by decide +kernel

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRR boxR10RLRR).symm.trans geometryR10RLRR) hit

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 7 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨50972784563137792,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21084809474790144,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (366,11008,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit

def boxR11LLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (366,11010,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)]

def boxR12L : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)]

def boxR12LL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)]

def boxR12LLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit

def boxR12LLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (366,11010,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR13L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR13RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR13RLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(10763603109415485,11839963420357033),(-10878787173485114,0),(0,8610882487532388)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR13RLRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13RLRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13RLRLLL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13RLRLLLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13RLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RLRLLLL : EfficientHigh.check ruleR13RLRLLLL boxR13RLRLLLL = true := by decide +kernel

theorem areaR13RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLLLL boxR13RLRLLLL).symm.trans geometryR13RLRLLLL) hit

def boxR13RLRLLLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13RLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR13RLRLLLR : EfficientHigh.check ruleR13RLRLLLR boxR13RLRLLLR = true := by decide +kernel

theorem areaR13RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLLLR boxR13RLRLLLR).symm.trans geometryR13RLRLLLR) hit

theorem areaR13RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLLL 0 hit with left | right
  · exact areaR13RLRLLLL p w left
  · exact areaR13RLRLLLR p w right

def boxR13RLRLLR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13RLRLLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLRLLR : EfficientHigh.check ruleR13RLRLLR boxR13RLRLLR = true := by decide +kernel

theorem areaR13RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLLR boxR13RLRLLR).symm.trans geometryR13RLRLLR) hit

theorem areaR13RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLL 1 hit with left | right
  · exact areaR13RLRLLL p w left
  · exact areaR13RLRLLR p w right

def boxR13RLRLR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13RLRLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLRLR : EfficientHigh.check ruleR13RLRLR boxR13RLRLR = true := by decide +kernel

theorem areaR13RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLR boxR13RLRLR).symm.trans geometryR13RLRLR) hit

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRL 1 hit with left | right
  · exact areaR13RLRLL p w left
  · exact areaR13RLRLR p w right

def boxR13RLRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR13RLRRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR13RLRRLL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR13RLRRLLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13RLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLRRLLL : EfficientHigh.check ruleR13RLRRLLL boxR13RLRRLLL = true := by decide +kernel

theorem areaR13RLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLLL boxR13RLRRLLL).symm.trans geometryR13RLRRLLL) hit

def boxR13RLRRLLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13RLRRLLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLRRLLR : EfficientHigh.check ruleR13RLRRLLR boxR13RLRRLLR = true := by decide +kernel

theorem areaR13RLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLLR boxR13RLRRLLR).symm.trans geometryR13RLRRLLR) hit

theorem areaR13RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRLL 0 hit with left | right
  · exact areaR13RLRRLLL p w left
  · exact areaR13RLRRLLR p w right

def boxR13RLRRLR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13RLRRLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLRRLR : EfficientHigh.check ruleR13RLRRLR boxR13RLRRLR = true := by decide +kernel

theorem areaR13RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLR boxR13RLRRLR).symm.trans geometryR13RLRRLR) hit

theorem areaR13RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRL 1 hit with left | right
  · exact areaR13RLRRLL p w left
  · exact areaR13RLRRLR p w right

def boxR13RLRRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13RLRRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLRRR : EfficientHigh.check ruleR13RLRRR boxR13RLRRR = true := by decide +kernel

theorem areaR13RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRR boxR13RLRRR).symm.trans geometryR13RLRRR) hit

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRR 1 hit with left | right
  · exact areaR13RLRRL p w left
  · exact areaR13RLRRR p w right

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLR 7 hit with left | right
  · exact areaR13RLRL p w left
  · exact areaR13RLRR p w right

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(11839963420357033,12916323731298582),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (366,11010,3,0) = some boxR13 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0366B005
