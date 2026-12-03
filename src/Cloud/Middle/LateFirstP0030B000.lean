import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0030B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(14148475504056880,17685594380071100),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR00L : Box := [(0,18864634005409174),(14148475504056880,17685594380071100),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR00LL : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR00LLL : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR00LLLL : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00LLLLL : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-10878787173485114,-8159090380113836),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00LLLLLL : Box := [(0,9432317002704587),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-10878787173485114,-8159090380113836),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def ruleR00LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLLLLL : EfficientHigh.check ruleR00LLLLLL boxR00LLLLLL = true := by decide +kernel

theorem areaR00LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLLLL boxR00LLLLLL).symm.trans geometryR00LLLLLL) hit

def boxR00LLLLLR : Box := [(9432317002704587,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-10878787173485114,-8159090380113836),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def ruleR00LLLLLR : FullHigh.Rule := .corner [⟨⟨49363214352843520,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨14445982590905088,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨8248397094179328,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR00LLLLLR : EfficientHigh.check ruleR00LLLLLR boxR00LLLLLR = true := by decide +kernel

theorem areaR00LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLLLR boxR00LLLLLR).symm.trans geometryR00LLLLLR) hit

theorem areaR00LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLLL 0 hit with left | right
  · exact areaR00LLLLLL p w left
  · exact areaR00LLLLLR p w right

def boxR00LLLLR : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-8159090380113836,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def ruleR00LLLLR : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR00LLLLR : EfficientHigh.check ruleR00LLLLR boxR00LLLLR = true := by decide +kernel

theorem areaR00LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLLR boxR00LLLLR).symm.trans geometryR00LLLLR) hit

theorem areaR00LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLL 5 hit with left | right
  · exact areaR00LLLLL p w left
  · exact areaR00LLLLR p w right

def boxR00LLLR : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-10878787173485114,-5439393586742557),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR00LLLRL : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-10878787173485114,-8159090380113836),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR00LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR00LLLRL : EfficientHigh.check ruleR00LLLRL boxR00LLLRL = true := by decide +kernel

theorem areaR00LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLRL boxR00LLLRL).symm.trans geometryR00LLLRL) hit

def boxR00LLLRR : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,1076360310941548),(-8159090380113836,-5439393586742557),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR00LLLRR : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR00LLLRR : EfficientHigh.check ruleR00LLLRR boxR00LLLRR = true := by decide +kernel

theorem areaR00LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLRR boxR00LLLRR).symm.trans geometryR00LLLRR) hit

theorem areaR00LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLR 5 hit with left | right
  · exact areaR00LLLRL p w left
  · exact areaR00LLLRR p w right

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLL 7 hit with left | right
  · exact areaR00LLLL p w left
  · exact areaR00LLLR p w right

def boxR00LLR : Box := [(0,18864634005409174),(14148475504056880,15917034942063990),(0,14148475504056880),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,18864634005409174),(15917034942063990,17685594380071100),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,18864634005409174),(14148475504056880,17685594380071100),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (30,112,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR01L : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨53977964490465536,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1085762669889280,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14433956423977984,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨2559910453595136,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (30,112,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,7434871568067969),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02L : Box := [(0,18864634005409174),(14148475504056880,21222713256085320),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,7434871568067969),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02LL : Box := [(0,18864634005409174),(14148475504056880,21222713256085320),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,3717435784033984),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02LLL : Box := [(0,18864634005409174),(14148475504056880,17685594380071100),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,3717435784033984),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02LLLL : Box := [(0,18864634005409174),(14148475504056880,17685594380071100),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,3717435784033984),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := by decide +kernel

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit

def boxR02LLLR : Box := [(0,18864634005409174),(14148475504056880,17685594380071100),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,3717435784033984),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := by decide +kernel

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 5 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(0,18864634005409174),(17685594380071100,21222713256085320),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,3717435784033984),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,18864634005409174),(14148475504056880,21222713256085320),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(3717435784033984,7434871568067969),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,18864634005409174),(21222713256085320,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,7434871568067969),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨54359669146410240,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨1476812903565056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨14276315045788416,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨1944796942164224,[0, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (30,112,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,7948260308309994),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨54757266827160576,[0, 5, 1, 7, 8]⟩,.terminal⟩,⟨⟨12611569942512640,[0, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨2861202207610368,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨1827555060644352,[5, 1, 11, 4, 8, 0]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (30,112,3,0) = some boxR03 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0030B000
