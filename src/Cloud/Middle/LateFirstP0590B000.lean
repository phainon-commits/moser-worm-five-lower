import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0590B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00RL : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00RRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00RRLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RRLLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RRLLL : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLL : EfficientHigh.check ruleR00RRLLL boxR00RRLLL = true := by decide +kernel

theorem areaR00RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLL boxR00RRLLL).symm.trans geometryR00RRLLL) hit

def boxR00RRLLR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RRLLRL : Box := [(9432317002704587,11790396253380733),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RRLLRL : FullHigh.Rule := .corner [⟨⟨12194658789836544,[1, 5, 6, 12, 9, 2, 3]⟩,.terminal⟩,⟨⟨57797075529089536,[7, 3, 1, 4, 6, 0]⟩,.terminal⟩,⟨⟨2065859719001856,[1, 5, 12, 9, 2, 3]⟩,.terminal⟩] .done

theorem geometryR00RRLLRL : EfficientHigh.check ruleR00RRLLRL boxR00RRLLRL = true := by decide +kernel

theorem areaR00RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRL boxR00RRLLRL).symm.trans geometryR00RRLLRL) hit

def boxR00RRLLRR : Box := [(11790396253380733,14148475504056880),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RRLLRR : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRR : EfficientHigh.check ruleR00RRLLRR boxR00RRLLRR = true := by decide +kernel

theorem areaR00RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRR boxR00RRLLRR).symm.trans geometryR00RRLLRR) hit

theorem areaR00RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLR 0 hit with left | right
  · exact areaR00RRLLRL p w left
  · exact areaR00RRLLRR p w right

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLL 5 hit with left | right
  · exact areaR00RRLLL p w left
  · exact areaR00RRLLR p w right

def boxR00RRLR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 8 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (590,40,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR01LL : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR01LLL : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,2690900777353871),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2690900777353871,3229080932824645),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(17685594380071100,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (590,52,11,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8447569715252948),(-2719696793371279,0),(0,3917317424999703)]

def boxR02L : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8447569715252948),(-2719696793371279,0),(0,3917317424999703)]

def boxR02LL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6376505479509571),(-2719696793371279,0),(0,3917317424999703)]

def boxR02LLL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6376505479509571),(-2719696793371279,0),(0,1958658712499851)]

def boxR02LLLL : Box := [(16506554754733027,17096074567402063),(261746796825052290,265283915701066510),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6376505479509571),(-2719696793371279,0),(0,1958658712499851)]

def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := by decide +kernel

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit

def boxR02LLLR : Box := [(16506554754733027,17096074567402063),(265283915701066510,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6376505479509571),(-2719696793371279,0),(0,1958658712499851)]

def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := by decide +kernel

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 1 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6376505479509571),(-2719696793371279,0),(1958658712499851,3917317424999703)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(6376505479509571,8447569715252948),(-2719696793371279,0),(0,3917317424999703)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(17096074567402063,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8447569715252948),(-2719696793371279,0),(0,3917317424999703)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (590,70,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,3799708622890699)]

def boxR03L : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,3799708622890699)]

def boxR03LL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3498171010560032),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,3799708622890699)]

def boxR03LLL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3498171010560032),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,1899854311445349)]

def boxR03LLLL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3498171010560032),(-2719696793371279,0),(4305441243766194,6105971007301693),(-2719696793371279,0),(0,1899854311445349)]

def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := by decide +kernel

theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit

def boxR03LLLR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3498171010560032),(-2719696793371279,0),(6105971007301693,7906500770837193),(-2719696793371279,0),(0,1899854311445349)]

def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := by decide +kernel

theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 6 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right

def boxR03LLR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3498171010560032),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(1899854311445349,3799708622890699)]

def boxR03LLRL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3498171010560032),(-2719696793371279,0),(4305441243766194,6105971007301693),(-2719696793371279,0),(1899854311445349,3799708622890699)]

def ruleR03LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLRL : EfficientHigh.check ruleR03LLRL boxR03LLRL = true := by decide +kernel

theorem areaR03LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRL boxR03LLRL).symm.trans geometryR03LLRL) hit

def boxR03LLRR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3498171010560032),(-2719696793371279,0),(6105971007301693,7906500770837193),(-2719696793371279,0),(1899854311445349,3799708622890699)]

def ruleR03LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLRR : EfficientHigh.check ruleR03LLRR boxR03LLRR = true := by decide +kernel

theorem areaR03LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRR boxR03LLRR).symm.trans geometryR03LLRR) hit

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLR 6 hit with left | right
  · exact areaR03LLRL p w left
  · exact areaR03LLRR p w right

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,3799708622890699)]

def boxR03LRL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,1899854311445349)]

def boxR03LRLL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6105971007301693),(-2719696793371279,0),(0,1899854311445349)]

def ruleR03LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRLL : EfficientHigh.check ruleR03LRLL boxR03LRLL = true := by decide +kernel

theorem areaR03LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLL boxR03LRLL).symm.trans geometryR03LRLL) hit

def boxR03LRLR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3498171010560032,3767261088295419),(-2719696793371279,0),(6105971007301693,7906500770837193),(-2719696793371279,0),(0,1899854311445349)]

def ruleR03LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRLR : EfficientHigh.check ruleR03LRLR boxR03LRLR = true := by decide +kernel

theorem areaR03LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLR boxR03LRLR).symm.trans geometryR03LRLR) hit

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRL 6 hit with left | right
  · exact areaR03LRLL p w left
  · exact areaR03LRLR p w right

def boxR03LRR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(1899854311445349,3799708622890699)]

def boxR03LRRL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6105971007301693),(-2719696793371279,0),(1899854311445349,3799708622890699)]

def ruleR03LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRL : EfficientHigh.check ruleR03LRRL boxR03LRRL = true := by decide +kernel

theorem areaR03LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRL boxR03LRRL).symm.trans geometryR03LRRL) hit

def boxR03LRRR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3498171010560032,3767261088295419),(-2719696793371279,0),(6105971007301693,7906500770837193),(-2719696793371279,0),(1899854311445349,3799708622890699)]

def ruleR03LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRR : EfficientHigh.check ruleR03LRRR boxR03LRRR = true := by decide +kernel

theorem areaR03LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRR boxR03LRRR).symm.trans geometryR03LRRR) hit

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRR 6 hit with left | right
  · exact areaR03LRRL p w left
  · exact areaR03LRRR p w right

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(17096074567402063,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,3799708622890699)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (590,70,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,5849517309544768),(-5439393586742557,-2719696793371279),(0,2177704430887928)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (590,70,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRL : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit

def boxR05LRR : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRL : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LRRLL : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRLL : EfficientHigh.check ruleR05LRRLL boxR05LRRLL = true := by decide +kernel

theorem areaR05LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLL boxR05LRRLL).symm.trans geometryR05LRRLL) hit

def boxR05LRRLR : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 6]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05LRRLR : EfficientHigh.check ruleR05LRRLR boxR05LRRLR = true := by decide +kernel

theorem areaR05LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLR boxR05LRRLR).symm.trans geometryR05LRRLR) hit

theorem areaR05LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRL 6 hit with left | right
  · exact areaR05LRRLL p w left
  · exact areaR05LRRLR p w right

def boxR05LRRR : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR05LRRR : EfficientHigh.check ruleR05LRRR boxR05LRRR = true := by decide +kernel

theorem areaR05LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRR boxR05LRRR).symm.trans geometryR05LRRR) hit

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRR 7 hit with left | right
  · exact areaR05LRRL p w left
  · exact areaR05LRRR p w right

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(17685594380071100,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (590,70,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LLL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3498171010560032),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LLLL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3498171010560032),(-2719696793371279,0),(4305441243766194,6099088065919191),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLLL : EfficientHigh.check ruleR06LLLL boxR06LLLL = true := by decide +kernel

theorem areaR06LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLL boxR06LLLL).symm.trans geometryR06LLLL) hit

def boxR06LLLR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3498171010560032),(-2719696793371279,0),(6099088065919191,7892734888072188),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLLR : EfficientHigh.check ruleR06LLLR boxR06LLLR = true := by decide +kernel

theorem areaR06LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLR boxR06LLLR).symm.trans geometryR06LLLR) hit

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLL 6 hit with left | right
  · exact areaR06LLLL p w left
  · exact areaR06LLLR p w right

def boxR06LLR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LLRL : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6099088065919191),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLRL : EfficientHigh.check ruleR06LLRL boxR06LLRL = true := by decide +kernel

theorem areaR06LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRL boxR06LLRL).symm.trans geometryR06LLRL) hit

def boxR06LLRR : Box := [(16506554754733027,17096074567402063),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3498171010560032,3767261088295419),(-2719696793371279,0),(6099088065919191,7892734888072188),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLRR : EfficientHigh.check ruleR06LLRR boxR06LLRR = true := by decide +kernel

theorem areaR06LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRR boxR06LLRR).symm.trans geometryR06LLRR) hit

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLR 6 hit with left | right
  · exact areaR06LLRL p w left
  · exact areaR06LLRR p w right

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(17096074567402063,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (590,73,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(17685594380071100,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (590,73,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4761502403343524,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨20590497063657984,[5, 6, 0, 7, 8, 1]⟩,.terminal⟩,⟨⟨40175677276658432,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨490869126251776,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10800550571359744,[12, 9, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (590,112,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(5546483421273903,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨31191743319500032,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨40865850718427904,[12, 9, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (590,122,3,0) = some boxR09 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0590B000
